/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.BarnesG
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# The Multiple Gamma Functions of Barnes and Choi–Srivastava

This module constructs the Barnes/Choi–Srivastava multiple gamma functions $\Gamma_n(z)$ and
their reciprocals $\Gamma_n(z)^{-1}$ for all orders $n \in \mathbb{N}$ as meromorphic (resp.
entire) functions on $\mathbb{C}$ and smooth positive functions on $(0, \infty)$.

## Main declarations

* `Complex.multGammaFactor`, `Complex.invMultGammaWeierstrass`, `Complex.multGammaWeierstrass`:
  the order-$n$ Weierstrass canonical factors and infinite product $W_n(z)$ together with
  holomorphy, zero characterization, conjugation symmetry, and series expansions of
  `logDeriv (invMultGammaWeierstrass n)` and its $n$-th derivative on $\{\mathrm{Re}(z) > -1\}$.
* `Complex.multGammaPoly`, `Complex.invMultGamma`, `Complex.multGamma`: recursive construction
  of the normalizing polynomials $Q_n \in \mathbb{R}[X]$ via Bernoulli difference antiderivatives,
  the entire reciprocal multiple gamma function $\Gamma_n(z)^{-1}$, the functional equation
  $\Gamma_{n+1}(z + 1) = \Gamma_{n+1}(z) / \Gamma_n(z)$, and identification at $n = 1$
  ($\Gamma$) and $n = 2$ ($G^{-1}$).
* `Real.multGamma`, `Real.multGamma_pos`, `Real.multGamma_succ_add_one`,
  `Real.contDiffOn_multGamma_Ioi`, `Real.hasSum_iteratedDeriv_log_multGamma`: real restriction on
  $(0, \infty)$, positivity, recurrence, real analyticity, and higher-order log-derivative series.

## References

* Joshua W. E. Farrell, *Wallis-type products with polynomial exponents and the Dirichlet beta
  function at negative integers*, arXiv:2608.29741 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ComplexConjugate ContDiff Nat

namespace Complex

/-! ### Order-n Weierstrass factors and canonical product -/

/-- The $k$-th Weierstrass canonical factor ($k \ge 0$, indexing $m = k + 1$) of order $n \ge 1$
for the reciprocal multiple gamma product, and identically $1$ for $n = 0$. -/
noncomputable def multGammaFactor (n k : ℕ) (z : ℂ) : ℂ :=
  if n = 0 then 1
  else
    (1 + z / ((k : ℂ) + 1)) ^ Nat.choose (n - 1 + k) (n - 1) *
      Complex.exp (-(Nat.choose (n - 1 + k) (n - 1) : ℂ) *
        ∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (j - 1) * (z / ((k : ℂ) + 1)) ^ j / (j : ℂ))

/-- Definitional unfolding of `Complex.multGammaFactor`. -/
theorem multGammaFactor_def (n k : ℕ) (z : ℂ) :
    multGammaFactor n k z = if n = 0 then 1 else
      (1 + z / ((k : ℂ) + 1)) ^ Nat.choose (n - 1 + k) (n - 1) * Complex.exp
        (-(Nat.choose (n - 1 + k) (n - 1) : ℂ) * ∑ j ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ (j - 1) * (z / ((k : ℂ) + 1)) ^ j / (j : ℂ)) := by rfl

/-- At order `0`, `Complex.multGammaFactor 0 k z = 1`. -/
@[simp, grind =] theorem multGammaFactor_zero (k : ℕ) (z : ℂ) :
    multGammaFactor 0 k z = 1 := by simp [multGammaFactor_def]

/-- Unfolding of `Complex.multGammaFactor` for `1 ≤ n`. -/
theorem multGammaFactor_of_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (z : ℂ) :
    multGammaFactor n k z = (1 + z / ((k : ℂ) + 1)) ^ Nat.choose (n - 1 + k) (n - 1) *
      Complex.exp (-(Nat.choose (n - 1 + k) (n - 1) : ℂ) * ∑ j ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (j - 1) * (z / ((k : ℂ) + 1)) ^ j / (j : ℂ)) := by
  simp [multGammaFactor_def, show n ≠ 0 by omega]

/-- At `z = 0`, every Weierstrass factor equals `1`. -/
@[simp, grind =] theorem multGammaFactor_eval_zero (n k : ℕ) : multGammaFactor n k 0 = 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [multGammaFactor_of_pos (Nat.pos_of_ne_zero hn), Finset.sum_eq_zero fun j hj ↦ by
      simp [show j ≠ 0 by have := (Finset.mem_Icc.mp hj).1; omega]]; simp

/-- At order `1`, `Complex.multGammaFactor` is the classical gamma Weierstrass factor. -/
theorem multGammaFactor_one (k : ℕ) (z : ℂ) :
    multGammaFactor 1 k z = (1 + z / ((k : ℂ) + 1)) * Complex.exp (-z / ((k : ℂ) + 1)) := by
  rw [multGammaFactor_of_pos (le_refl 1)]; simp [neg_div]

private lemma nat_add_one_ne_zero (k : ℕ) : ((k : ℂ) + 1) ≠ 0 :=
  (show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl) ▸
    Complex.ofReal_ne_zero.mpr (by positivity)

private lemma norm_nat_add_one (k : ℕ) : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
  rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- At order `2`, `Complex.multGammaFactor` agrees with `AutomorphicForm.barnesFactor`. -/
theorem multGammaFactor_two (k : ℕ) (z : ℂ) :
    multGammaFactor 2 k z = AutomorphicForm.barnesFactor k z := by
  rw [multGammaFactor_of_pos (by omega), AutomorphicForm.barnesFactor_def,
    show Nat.choose (2 - 1 + k) (2 - 1) = k + 1 by simp [add_comm 1 k],
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  congr 2; push_cast; field_simp [nat_add_one_ne_zero k]; ring

/-- Conjugation symmetry of `Complex.multGammaFactor`. -/
theorem multGammaFactor_conj (n k : ℕ) (z : ℂ) :
    multGammaFactor n k (conj z) = conj (multGammaFactor n k z) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [multGammaFactor_of_pos (Nat.succ_pos m), multGammaFactor_of_pos (Nat.succ_pos m)]
    simp only [map_mul, map_pow, map_add, map_one, map_div₀, map_natCast, map_neg,
      ← Complex.exp_conj, map_sum]

/-- Each `Complex.multGammaFactor n k` is an entire function. -/
theorem differentiable_multGammaFactor (n k : ℕ) : Differentiable ℂ (multGammaFactor n k) := by
  by_cases hn : n = 0
  · subst hn; simp [funext (multGammaFactor_zero k)]
  · rw [funext (multGammaFactor_of_pos (Nat.pos_of_ne_zero hn) k)]
    exact (((differentiable_const 1).add (differentiable_id.div_const _)).pow _).mul
      (Complex.differentiable_exp.comp ((differentiable_const _).mul (Differentiable.fun_sum
        fun j _ ↦ ((differentiable_const _).mul
          ((differentiable_id.div_const _).pow j)).div_const _)))

/-- Zero characterization of `Complex.multGammaFactor` for `1 ≤ n`. -/
theorem multGammaFactor_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (z : ℂ) :
    multGammaFactor n k z = 0 ↔ z = -((k : ℂ) + 1) := by
  rw [multGammaFactor_of_pos hn, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _),
    pow_eq_zero_iff (Nat.choose_pos (Nat.le_add_right _ _)).ne', add_eq_zero_iff_eq_neg, eq_comm,
    neg_eq_iff_eq_neg, div_eq_iff (nat_add_one_ne_zero k), neg_one_mul]

private lemma summable_const_div_add_one_sq (C : ℝ) :
    Summable (fun k : ℕ ↦ C / ((k : ℝ) + 1) ^ 2) := by
  simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul] using ((summable_nat_add_iff
    1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left C

private lemma half_le_norm_add_nat_add_one {z : ℂ} {k : ℕ} (hk : 2 * ⌈‖z‖⌉₊ + 1 ≤ k) :
    ((k : ℝ) + 1) / 2 ≤ ‖z + ((k : ℂ) + 1)‖ := by
  have hk_ge : (2 : ℝ) * ⌈‖z‖⌉₊ + 1 ≤ k := by exact_mod_cast hk
  have hz_le : ‖z‖ ≤ ⌈‖z‖⌉₊ := Nat.le_ceil ‖z‖
  have h1 := norm_sub_norm_le ((k : ℂ) + 1) (-z)
  rw [sub_neg_eq_add, norm_nat_add_one, norm_neg, add_comm ((k : ℂ) + 1) z] at h1; linarith

private lemma choose_add_le_pow (m k : ℕ) : Nat.choose (m + k) m ≤ (k + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (m + 1) * Nat.choose (m + 1 + k) (m + 1) =
        (m + 1 + k) * Nat.choose (m + k) m := by
      rw [show m + 1 + k = (m + k) + 1 by omega]; linarith [Nat.add_one_mul_choose_eq (m + k) m]
    have hbound : m + 1 + k ≤ (m + 1) * (k + 1) := by nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos m)
    rw [hmul, pow_succ', Nat.succ_eq_add_one]; exact (Nat.mul_le_mul hbound ih).trans_eq (by ring)

private lemma icc_one_eq_image_succ (n : ℕ) :
    Finset.Icc 1 n = (Finset.range n).image Nat.succ := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨a, _, h⟩ ↦ by omega⟩

private lemma iteratedDeriv_sum_mul_sub_pow_eq_zero {r d : ℕ} (hd : d ≤ r) (c : ℕ → ℂ)
    (a w : ℂ) : iteratedDeriv r (fun z : ℂ ↦ ∑ i ∈ Finset.range d, c i * (z - a) ^ i) w = 0 := by
  rw [iteratedDeriv_fun_sum fun i _ ↦
    (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow i)).contDiffAt]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [iteratedDeriv_const_mul_field, congr_fun (iteratedDeriv_comp_sub_const r
        (fun u : ℂ ↦ u ^ i) a) w, iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr ((Finset.mem_range.mp hi).trans_le hd)]; simp

private lemma iteratedDeriv_aeval_sub_eq_zero {P : Polynomial ℝ} {r : ℕ}
    (hdeg : P.natDegree < r) (s a w : ℂ) :
    iteratedDeriv r (fun u : ℂ ↦ s * (Polynomial.aeval (u - a) P : ℂ)) w = 0 := by
  have hsum : (fun u : ℂ ↦ s * (Polynomial.aeval (u - a) P : ℂ)) =
      fun u ↦ ∑ i ∈ Finset.range (P.natDegree + 1), (s * (P.coeff i : ℂ)) * (u - a) ^ i := by
    ext u; conv_lhs => rw [Polynomial.as_sum_range' P (P.natDegree + 1) (Nat.lt_succ_self _)]
    simp [map_sum, Polynomial.aeval_monomial, Complex.coe_algebraMap, Finset.mul_sum, mul_assoc]
  rw [hsum]; exact iteratedDeriv_sum_mul_sub_pow_eq_zero (by omega) _ a w

private lemma norm_log_one_add_sub_sum_le (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - ∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (j - 1) * w ^ j / (j : ℂ)‖ ≤
      2 * ‖w‖ ^ (n + 1) := by
  have hsum : ∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (j - 1) * w ^ j / (j : ℂ) =
      Complex.logTaylor (n + 1) w := by
    rw [Complex.logTaylor, Finset.sum_range_succ', pow_one, pow_zero, mul_one, Nat.cast_zero,
      div_zero, add_zero, icc_one_eq_image_succ,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Nat.succ_eq_add_one, show i + 1 + 1 = i + 2 by omega, pow_add]
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc ‖Complex.log (1 + w) -
          ∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (j - 1) * w ^ j / (j : ℂ)‖
      ≤ ‖w‖ ^ (n + 1) * (1 - ‖w‖)⁻¹ / ((n : ℝ) + 1) :=
        hsum ▸ Complex.norm_log_sub_logTaylor_le n (hw.trans_lt (by norm_num))
    _ ≤ ‖w‖ ^ (n + 1) * 2 / 1 := by gcongr; linarith
    _ = 2 * ‖w‖ ^ (n + 1) := by ring

private lemma multGammaFactor_locally_summable (n : ℕ) :
    ∀ R : ℝ, 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ᶠ k in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖multGammaFactor n k z - 1‖ ≤ u k := by
  intro R hR
  by_cases hn : n = 0
  · subst hn; exact ⟨fun _ ↦ 0, summable_zero, Eventually.of_forall fun _ _ _ ↦ by simp⟩
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    refine ⟨_, summable_const_div_add_one_sq (4 * R ^ (n + 1)), Filter.eventually_atTop.mpr
      ⟨⌈max (2 * R) (2 * R ^ (n + 1))⌉₊, fun k hk z hz ↦ ?_⟩⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    have hm_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk_ge : max (2 * R) (2 * R ^ (n + 1)) ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    have hm1 : 2 * R ≤ (k : ℝ) + 1 := by linarith [le_max_left (2 * R) (2 * R ^ (n + 1))]
    have hm2 : 2 * R ^ (n + 1) ≤ (k : ℝ) + 1 := by
      linarith [le_max_right (2 * R) (2 * R ^ (n + 1))]
    set w : ℂ := z / ((k : ℂ) + 1); set c : ℕ := Nat.choose (n - 1 + k) (n - 1)
    have hw_le : ‖w‖ ≤ 1 / 2 := by
      dsimp only [w]; rw [norm_div, norm_nat_add_one, div_le_iff₀ hm_pos]; linarith
    have h1w_ne : 1 + w ≠ 0 := fun h0 ↦ by
      have h := norm_sub_norm_le (1 : ℂ) (-w)
      simp only [sub_neg_eq_add, norm_one, norm_neg, h0, norm_zero] at h; linarith
    set E : ℂ := (c : ℂ) * (Complex.log (1 + w) -
      ∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (j - 1) * w ^ j / (j : ℂ))
    have hc_le : (c : ℝ) ≤ ((k : ℝ) + 1) ^ (n - 1) := by
      exact_mod_cast choose_add_le_pow (n - 1) k
    have hwn1 : ‖w‖ ^ (n + 1) ≤ R ^ (n + 1) / ((k : ℝ) + 1) ^ (n + 1) := by
      dsimp only [w]; rw [norm_div, norm_nat_add_one, div_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity)
    have hE_le : ‖E‖ ≤ 2 * R ^ (n + 1) / ((k : ℝ) + 1) ^ 2 := by
      dsimp only [E]; rw [norm_mul, Complex.norm_natCast]
      calc (c : ℝ) * ‖Complex.log (1 + w) -
              ∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (j - 1) * w ^ j / (j : ℂ)‖
          ≤ ((k : ℝ) + 1) ^ (n - 1) * (2 * (R ^ (n + 1) / ((k : ℝ) + 1) ^ (n + 1))) := by
              gcongr; exact (norm_log_one_add_sub_sum_le n hw_le).trans (by gcongr)
        _ = 2 * R ^ (n + 1) / ((k : ℝ) + 1) ^ 2 := by
              rw [show n + 1 = (n - 1) + 2 by omega, pow_add]; field_simp [hm_pos.ne']; ring
    have hexp_eq : multGammaFactor n k z = Complex.exp E := by
      rw [multGammaFactor_of_pos hn1, show (1 + w) ^ c =
        Complex.exp ((c : ℂ) * Complex.log (1 + w)) by
          rw [exp_natCast_mul, Complex.exp_log h1w_ne], ← Complex.exp_add]
      congr 1; dsimp only [E]; ring
    rw [hexp_eq]; exact (Complex.norm_exp_sub_one_le (hE_le.trans
      ((div_le_one (by positivity)).mpr (hm2.trans (le_self_pow₀ (by linarith) (by norm_num)))))
      ).trans ((mul_le_mul_of_nonneg_left hE_le (by norm_num)).trans_eq (by ring))

/-- The canonical Weierstrass infinite product `∏' k, multGammaFactor n k z`. -/
noncomputable def invMultGammaWeierstrass (n : ℕ) (z : ℂ) : ℂ := ∏' k : ℕ, multGammaFactor n k z

/-- Definitional unfolding of `Complex.invMultGammaWeierstrass`. -/
theorem invMultGammaWeierstrass_def (n : ℕ) (z : ℂ) :
    invMultGammaWeierstrass n z = ∏' k : ℕ, multGammaFactor n k z := by rfl

/-- Reciprocal of the Weierstrass infinite product `(invMultGammaWeierstrass n z)⁻¹`. -/
noncomputable def multGammaWeierstrass (n : ℕ) (z : ℂ) : ℂ := (invMultGammaWeierstrass n z)⁻¹

/-- Definitional unfolding of `Complex.multGammaWeierstrass`. -/
theorem multGammaWeierstrass_def (n : ℕ) (z : ℂ) :
    multGammaWeierstrass n z = (invMultGammaWeierstrass n z)⁻¹ := by rfl

/-- `Complex.invMultGammaWeierstrass n` is an entire function. -/
theorem differentiable_invMultGammaWeierstrass (n : ℕ) :
    Differentiable ℂ (invMultGammaWeierstrass n) := by
  rw [funext (invMultGammaWeierstrass_def n)]
  exact AutomorphicForm.differentiable_tprod_of_locally_summable
    (differentiable_multGammaFactor n) (multGammaFactor_locally_summable n)

/-- Zero set of `Complex.invMultGammaWeierstrass n` for `1 ≤ n`. -/
theorem invMultGammaWeierstrass_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    invMultGammaWeierstrass n z = 0 ↔ ∃ m : ℕ, z = -(m + 1 : ℂ) := by
  rw [invMultGammaWeierstrass_def,
    AutomorphicForm.tprod_eq_zero_iff_of_locally_summable (multGammaFactor_locally_summable n)]
  simp only [multGammaFactor_eq_zero_iff hn]

/-- Conjugation symmetry of `Complex.invMultGammaWeierstrass`. -/
theorem invMultGammaWeierstrass_conj (n : ℕ) (z : ℂ) :
    invMultGammaWeierstrass n (conj z) = conj (invMultGammaWeierstrass n z) :=
  AutomorphicForm.tprod_conj_of_locally_summable
    (multGammaFactor_locally_summable n) (multGammaFactor_conj n) z

/-- At `z = 0`, `Complex.invMultGammaWeierstrass n 0 = 1`. -/
@[simp, grind =] theorem invMultGammaWeierstrass_zero (n : ℕ) :
    invMultGammaWeierstrass n 0 = 1 := by simp [invMultGammaWeierstrass_def]

/-- At order `0`, `Complex.invMultGammaWeierstrass 0 z = 1`. -/
@[simp, grind =] theorem invMultGammaWeierstrass_zero_order (z : ℂ) :
    invMultGammaWeierstrass 0 z = 1 := by simp [invMultGammaWeierstrass_def]

private lemma geom_sum_neg_div_mul (n : ℕ) {z m : ℂ} (hm : m ≠ 0) :
    (z + m) * ∑ i ∈ Finset.range n, (-z / m) ^ i = m - m * (-z / m) ^ n := by
  have hg := congr_arg (· * m) (geom_sum_mul (-z / m) n)
  have h1 : (-z / m - 1) * m = -(z + m) := by field_simp [hm]; ring
  calc (z + m) * ∑ i ∈ Finset.range n, (-z / m) ^ i
      = -((∑ i ∈ Finset.range n, (-z / m) ^ i) * ((-z / m - 1) * m)) := by rw [h1]; ring
    _ = m - m * (-z / m) ^ n := by rw [← mul_assoc, hg]; ring

private lemma logDeriv_multGammaFactor_eq_sub {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {z : ℂ}
    (hz : z + ((k : ℂ) + 1) ≠ 0) : logDeriv (multGammaFactor n k) z =
      (Nat.choose (n - 1 + k) (n - 1) : ℂ) / (z + ((k : ℂ) + 1)) -
        ((Nat.choose (n - 1 + k) (n - 1) : ℂ) / ((k : ℂ) + 1)) *
          ∑ i ∈ Finset.range n, (-z / ((k : ℂ) + 1)) ^ i := by
  set c : ℕ := Nat.choose (n - 1 + k) (n - 1); set m : ℂ := (k : ℂ) + 1
  have hm : m ≠ 0 := nat_add_one_ne_zero k
  have h1zm : 1 + z / m ≠ 0 := fun h0 ↦ hz <| by
    have hmul := congr_arg (· * m) h0; field_simp [hm] at hmul; linear_combination hmul
  let S : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (j - 1) * (w / m) ^ j / (j : ℂ)
  have hdS : DifferentiableAt ℂ S z := DifferentiableAt.fun_sum fun j _ ↦
    ((differentiableAt_const _).mul ((differentiableAt_fun_id.div_const m).pow j)).div_const _
  rw [show multGammaFactor n k = fun w ↦ (1 + w / m) ^ c * Complex.exp (-(c : ℂ) * S w) from
      funext (multGammaFactor_of_pos hn k),
    logDeriv_fun_mul (f := fun w ↦ (1 + w / m) ^ c) (g := fun w ↦ Complex.exp (-(c : ℂ) * S w))
      z (pow_ne_zero c h1zm) (Complex.exp_ne_zero _)
      (((differentiableAt_const (1 : ℂ)).add (differentiableAt_fun_id.div_const m)).pow c)
      (Complex.differentiableAt_exp.comp z (hdS.const_mul (-(c : ℂ))))]
  have hld_p : logDeriv (fun w ↦ (1 + w / m) ^ c) z = (c : ℂ) / (z + m) := by
    have hc_pos : 0 < c := Nat.choose_pos (Nat.le_add_right _ _)
    rw [logDeriv_apply, (by simpa using (((hasDerivAt_id' z).div_const m).const_add 1).fun_pow c
      : HasDerivAt (fun w ↦ (1 + w / m) ^ c) _ z).deriv, show (1 + z / m) ^ c =
      (1 + z / m) ^ (c - 1) * (1 + z / m) by conv_lhs => rw [← Nat.sub_add_cancel hc_pos,
        pow_succ], show 1 + z / m = (z + m) / m by field_simp [hm]; ring]
    field_simp [pow_ne_zero (c - 1) h1zm, hm, hz]
  have hld_e : logDeriv (fun w ↦ Complex.exp (-(c : ℂ) * S w)) z =
      -((c : ℂ) / m) * ∑ i ∈ Finset.range n, (-z / m) ^ i := by
    have hterm (j : ℕ) (hj : j ∈ Finset.Icc 1 n) :
        HasDerivAt (fun w : ℂ ↦ (-1 : ℂ) ^ (j - 1) * (w / m) ^ j / (j : ℂ))
          ((-1 : ℂ) ^ (j - 1) * (z / m) ^ (j - 1) / m) z := by
      have hj1 := (Finset.mem_Icc.mp hj).1
      refine (((((hasDerivAt_id' z).div_const m).fun_pow j).const_mul
        ((-1 : ℂ) ^ (j - 1))).div_const (j : ℂ)).congr_deriv ?_
      field_simp [Nat.cast_ne_zero.mpr (by omega : j ≠ 0), hm]
    rw [logDeriv_apply, ((HasDerivAt.fun_sum hterm).const_mul (-(c : ℂ))).cexp.deriv,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), icc_one_eq_image_succ n, Finset.sum_image
      (fun _ _ _ _ h ↦ Nat.succ.inj h), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Nat.succ_sub_one, show -z / m = (-1 : ℂ) * (z / m) by ring, mul_pow]; ring
  rw [hld_p, hld_e]; ring

private lemma logDeriv_multGammaFactor {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {z : ℂ}
    (hz : z + ((k : ℂ) + 1) ≠ 0) :
    logDeriv (multGammaFactor n k) z = (-1 : ℂ) ^ n * (Nat.choose (n - 1 + k) (n - 1) : ℂ) *
      z ^ n / (((k : ℂ) + 1) ^ n * (z + ((k : ℂ) + 1))) := by
  set c : ℕ := Nat.choose (n - 1 + k) (n - 1); set m : ℂ := (k : ℂ) + 1
  have hm : m ≠ 0 := nat_add_one_ne_zero k
  rw [logDeriv_multGammaFactor_eq_sub hn k hz, eq_div_iff (mul_ne_zero (pow_ne_zero n hm) hz)]
  calc ((c : ℂ) / (z + m) - (c : ℂ) / m * ∑ i ∈ Finset.range n, (-z / m) ^ i) *
        (m ^ n * (z + m))
      = (c : ℂ) / m * m ^ n * (m - (z + m) * ∑ i ∈ Finset.range n, (-z / m) ^ i) := by
          field_simp [hm, hz]
    _ = (-1 : ℂ) ^ n * (c : ℂ) * z ^ n := by
          rw [geom_sum_neg_div_mul n hm, sub_sub_cancel, show -z / m = (-1 : ℂ) * z / m by ring,
            div_pow, mul_pow]; field_simp [hm]

private lemma norm_logDeriv_multGammaFactor_le {n k : ℕ} (hn : 1 ≤ n) {w : ℂ}
    {M a : ℝ} (ha : 0 < a) (hM : ‖w‖ ≤ M) (hlow : a * ((k : ℝ) + 1) ≤ ‖w + ((k : ℂ) + 1)‖) :
    ‖logDeriv (multGammaFactor n k) w‖ ≤ (M ^ n / a) / ((k : ℝ) + 1) ^ 2 := by
  have hm_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hM0 : 0 ≤ M := (norm_nonneg w).trans hM
  have hne : w + ((k : ℂ) + 1) ≠ 0 := norm_pos_iff.mp ((mul_pos ha hm_pos).trans_le hlow)
  have hc_le : (Nat.choose (n - 1 + k) (n - 1) : ℝ) ≤ ((k : ℝ) + 1) ^ (n - 1) := by
    exact_mod_cast choose_add_le_pow (n - 1) k
  rw [logDeriv_multGammaFactor hn k hne, norm_div, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, Complex.norm_natCast, norm_pow, norm_mul, norm_pow,
    norm_nat_add_one]
  calc (Nat.choose (n - 1 + k) (n - 1) : ℝ) * ‖w‖ ^ n / (((k : ℝ) + 1) ^ n * ‖w + (k + 1)‖)
      ≤ ((k : ℝ) + 1) ^ (n - 1) * M ^ n / (((k : ℝ) + 1) ^ n * (a * ((k : ℝ) + 1))) := by gcongr
    _ = (M ^ n / a) / ((k : ℝ) + 1) ^ 2 := by
        rw [div_eq_mul_one_div (M ^ n / a), show ((k : ℝ) + 1) ^ n =
          ((k : ℝ) + 1) ^ (n - 1) * ((k : ℝ) + 1) by rw [← pow_succ, Nat.sub_add_cancel hn]]
        field_simp [hm_pos.ne', ha.ne']

private lemma summable_logDeriv_multGammaFactor {n : ℕ} (hn : 1 ≤ n) {z : ℂ} :
    Summable (fun k : ℕ ↦ logDeriv (multGammaFactor n k) z) := by
  refine (summable_const_div_add_one_sq (‖z‖ ^ n / (1 / 2))).of_norm_bounded_eventually_nat ?_
  refine Filter.eventually_atTop.mpr
    ⟨2 * ⌈‖z‖⌉₊ + 1, fun k hk ↦ norm_logDeriv_multGammaFactor_le hn (by norm_num) le_rfl ?_⟩
  simpa [div_eq_mul_inv, mul_comm] using half_le_norm_add_nat_add_one hk

/-- Logarithmic derivative of `Complex.invMultGammaWeierstrass n` away from `-(m + 1)`. -/
theorem logDeriv_invMultGammaWeierstrass {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ∀ m : ℕ, z ≠ -(m + 1 : ℂ)) :
    logDeriv (invMultGammaWeierstrass n) z =
      ∑' k : ℕ, (-1 : ℂ) ^ n * (Nat.choose (n - 1 + k) (n - 1) : ℂ) * z ^ n /
        (((k : ℂ) + 1) ^ n * (z + ((k : ℂ) + 1))) := by
  rw [show invMultGammaWeierstrass n = fun w ↦ ∏' k : ℕ, multGammaFactor n k w from
      funext (invMultGammaWeierstrass_def n),
    AutomorphicForm.logDeriv_tprod_of_locally_summable (differentiable_multGammaFactor n)
      (multGammaFactor_locally_summable n)
      (fun k hk ↦ hz k ((multGammaFactor_eq_zero_iff hn k z).mp hk))
      (summable_logDeriv_multGammaFactor hn)]
  exact tsum_congr fun k ↦
    logDeriv_multGammaFactor hn k (fun hk ↦ hz k (eq_neg_of_add_eq_zero_left hk))

private lemma isOpen_compl_neg_succ : IsOpen {z : ℂ | ∀ m : ℕ, z + ((m : ℂ) + 1) ≠ 0} := by
  rw [show {z : ℂ | ∀ m : ℕ, z + ((m : ℂ) + 1) ≠ 0} = (fun z : ℂ ↦ z + 1) ⁻¹'
      {w : ℂ | ∀ m : ℕ, w + (m : ℂ) ≠ 0} by
    ext z; exact forall_congr' fun m ↦ by rw [add_assoc, add_comm (1 : ℂ)]]
  exact Complex.isOpen_forall_add_natCast_ne_zero.preimage (continuous_id.add continuous_const)

private lemma iteratedDeriv_div_add_const (c m : ℂ) (s : ℕ) {z : ℂ} (hz : z + m ≠ 0) :
    iteratedDeriv s (fun w ↦ c / (w + m)) z =
      (-1 : ℂ) ^ s * (s.factorial : ℂ) * c / (z + m) ^ (s + 1) := by
  induction s generalizing z with
  | zero => simp
  | succ s ih =>
    have hev : iteratedDeriv s (fun w ↦ c / (w + m)) =ᶠ[𝓝 z]
        fun u ↦ (-1 : ℂ) ^ s * (s.factorial : ℂ) * c / (u + m) ^ (s + 1) :=
      Filter.eventually_of_mem ((isOpen_ne.preimage (continuous_add_const m)).mem_nhds hz)
        fun _ hu ↦ ih hu
    have hd1 : HasDerivAt (fun u : ℂ ↦ (u + m) ^ (s + 1))
        (((s + 1 : ℕ) : ℂ) * (z + m) ^ s) z := by
      simpa [Pi.pow_def] using ((hasDerivAt_id' z).add_const m).pow (s + 1)
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((hasDerivAt_const z _).fun_div hd1 (pow_ne_zero (s + 1) hz)).deriv, Nat.factorial_succ,
      pow_succ (-1 : ℂ) s]; push_cast
    rw [show ((z + m) ^ (s + 1)) ^ 2 = (z + m) ^ s * (z + m) ^ (s + 2) by ring]
    field_simp [pow_ne_zero (s + 1) hz, pow_ne_zero (s + 2) hz]; ring

private lemma poly_sum_eq (c m : ℂ) (d : ℕ) :
    (fun w ↦ (c / m) * ∑ i ∈ Finset.range d, (-w / m) ^ i) =
      fun w ↦ ∑ i ∈ Finset.range d, ((c / m) * ((-1 : ℂ) / m) ^ i) * (w - 0) ^ i := by
  ext w; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_zero, show -w / m = (-1 / m) * w by ring, mul_pow]; ring

private lemma iteratedDeriv_logDeriv_multGammaFactor_decomp {n r k : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : z + ((k : ℂ) + 1) ≠ 0) :
    iteratedDeriv r (logDeriv (multGammaFactor n k)) z = (-1 : ℂ) ^ r * (r.factorial : ℂ) *
      (Nat.choose (n - 1 + k) (n - 1) : ℂ) / (z + ((k : ℂ) + 1)) ^ (r + 1) -
        iteratedDeriv r (fun w ↦ ((Nat.choose (n - 1 + k) (n - 1) : ℂ) / ((k : ℂ) + 1)) *
          ∑ i ∈ Finset.range n, (-w / ((k : ℂ) + 1)) ^ i) z := by
  set c : ℕ := Nat.choose (n - 1 + k) (n - 1); set m : ℂ := (k : ℂ) + 1
  have hev : logDeriv (multGammaFactor n k) =ᶠ[𝓝 z] fun w ↦ (c : ℂ) / (w + m) -
      ((c : ℂ) / m) * ∑ i ∈ Finset.range n, (-w / m) ^ i :=
    Filter.eventually_of_mem ((isOpen_ne.preimage (continuous_add_const m)).mem_nhds hz)
      fun _ hw ↦ logDeriv_multGammaFactor_eq_sub hn k hw
  have hf : ContDiffAt ℂ r (fun w : ℂ ↦ (c : ℂ) / (w + m)) z :=
    (analyticAt_const.div (analyticAt_id.add analyticAt_const) hz).contDiffAt
  have hg : ContDiffAt ℂ r (fun w ↦ ((c : ℂ) / m) * ∑ i ∈ Finset.range n, (-w / m) ^ i) z :=
    (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ ↦
      (analyticAt_id.neg.div analyticAt_const (nat_add_one_ne_zero k)).pow i)).contDiffAt
  rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_sub hf hg, iteratedDeriv_div_add_const _ m r hz]

private lemma iteratedDeriv_logDeriv_multGammaFactor {n r k : ℕ} (hn : 1 ≤ n) (hr : n ≤ r)
    {z : ℂ} (hz : z + ((k : ℂ) + 1) ≠ 0) : iteratedDeriv r (logDeriv (multGammaFactor n k)) z =
      (-1 : ℂ) ^ r * (r.factorial : ℂ) * (Nat.choose (n - 1 + k) (n - 1) : ℂ) /
        (z + ((k : ℂ) + 1)) ^ (r + 1) := by
  rw [iteratedDeriv_logDeriv_multGammaFactor_decomp hn hz, poly_sum_eq,
    iteratedDeriv_sum_mul_sub_pow_eq_zero hr _ 0 z, sub_zero]

private lemma iteratedDeriv_logDeriv_multGammaFactor_pred (n k : ℕ) {z : ℂ}
    (hz : z + ((k : ℂ) + 1) ≠ 0) :
    iteratedDeriv n (logDeriv (multGammaFactor (n + 1) k)) z =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) * (Nat.choose (n + k) n : ℂ) /
          (z + ((k : ℂ) + 1)) ^ (n + 1) - (-1 : ℂ) ^ n * (n.factorial : ℂ) *
            (Nat.choose (n + k) n : ℂ) / ((k : ℂ) + 1) ^ (n + 1) := by
  rw [iteratedDeriv_logDeriv_multGammaFactor_decomp (n := n + 1) (by omega) hz]
  simp only [Nat.add_sub_cancel]; congr 1
  rw [poly_sum_eq, iteratedDeriv_fun_sum fun i _ ↦ (analyticAt_const.mul
      ((analyticAt_id.sub analyticAt_const).pow i)).contDiffAt, Finset.sum_range_succ]
  have hlt : ∑ i ∈ Finset.range n,
      iteratedDeriv n (fun w ↦ ((Nat.choose (n + k) n : ℂ) / ((k : ℂ) + 1) *
        (-1 / ((k : ℂ) + 1)) ^ i) * (w - 0) ^ i) z = 0 := by
    rw [← iteratedDeriv_fun_sum fun i _ ↦
      (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow i)).contDiffAt]
    exact iteratedDeriv_sum_mul_sub_pow_eq_zero (le_refl n) _ 0 z
  simp_rw [sub_zero] at hlt ⊢
  rw [hlt, zero_add, iteratedDeriv_const_mul_field, iteratedDeriv_pow, Nat.sub_self, pow_zero,
    mul_one, Nat.descFactorial_self, div_pow]
  field_simp [nat_add_one_ne_zero k]; rw [pow_succ]; ring

private lemma tendsto_iteratedDeriv_partialSum_logDeriv {n r : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ∀ m : ℕ, z ≠ -(m + 1 : ℂ)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, iteratedDeriv r (logDeriv (multGammaFactor n k)) z)
      atTop (𝓝 (iteratedDeriv r (logDeriv (invMultGammaWeierstrass n)) z)) := by
  obtain ⟨δ, hδ, a, ha, hbound⟩ := Complex.exists_ball_linear_lower_bound (z₀ := z + 1)
    fun m hm ↦ hz m (by linear_combination hm)
  let U : Set ℂ := Metric.ball z δ
  have hU_nonpole {w : ℂ} (hw : w ∈ U) (k : ℕ) : w + ((k : ℂ) + 1) ≠ 0 :=
    norm_pos_iff.mp ((by positivity : 0 < a * ((k : ℝ) + 1)).trans_le <| by
      simpa [add_assoc, add_comm (1 : ℂ)] using
        hbound (w + 1) (by simpa [U, Metric.mem_ball, dist_eq_norm] using hw) k)
  let S : ℕ → ℂ → ℂ := fun N w ↦ ∑ k ∈ Finset.range N, logDeriv (multGammaFactor n k) w
  have hld_diff (k : ℕ) {w : ℂ} (hw : w ∈ U) :
      DifferentiableAt ℂ (logDeriv (multGammaFactor n k)) w :=
    (((((differentiableAt_const _).mul (differentiableAt_fun_id.pow n)).div
      ((differentiableAt_const _).mul (differentiableAt_fun_id.add (differentiableAt_const _)))
      (mul_ne_zero (pow_ne_zero n (nat_add_one_ne_zero k)) (hU_nonpole hw k))) :
        DifferentiableAt ℂ (fun u : ℂ ↦ (-1 : ℂ) ^ n * (Nat.choose (n - 1 + k) (n - 1) : ℂ) *
          u ^ n / (((k : ℂ) + 1) ^ n * (u + ((k : ℂ) + 1)))) w).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_compl_neg_succ.mem_nhds (hU_nonpole hw))
        fun _ hu ↦ logDeriv_multGammaFactor hn k (hu k)))
  have htend0 : TendstoLocallyUniformlyOn S (logDeriv (invMultGammaWeierstrass n)) atTop U := by
    set C : ℝ := (‖z‖ + δ) ^ n / a
    have hle (k : ℕ) (w : ℂ) (hw : w ∈ U) :
        ‖logDeriv (multGammaFactor n k) w‖ ≤ C / ((k : ℝ) + 1) ^ 2 := by
      have hw_ball : ‖w - z‖ < δ := by simpa [U, Metric.mem_ball, dist_eq_norm] using hw
      have hw_norm : ‖w‖ ≤ ‖z‖ + δ := by
        linarith [norm_add_le (w - z) z, show ‖w - z + z‖ = ‖w‖ by simp]
      exact norm_logDeriv_multGammaFactor_le hn ha hw_norm (by
        simpa [add_assoc, add_comm (1 : ℂ)] using
          hbound (w + 1) (by simpa [U, Metric.mem_ball, dist_eq_norm] using hw) k)
    refine ((tendstoUniformlyOn_tsum_nat (u := fun k ↦ C / ((k : ℝ) + 1) ^ 2)
      (summable_const_div_add_one_sq C) hle).congr_right fun w hw ↦ ?_).tendstoLocallyUniformlyOn
    rw [logDeriv_invMultGammaWeierstrass hn fun m hm ↦ hU_nonpole hw m (by linear_combination hm)]
    exact tsum_congr fun k ↦ logDeriv_multGammaFactor hn k (hU_nonpole hw k)
  have htend (s : ℕ) : TendstoLocallyUniformlyOn (fun N ↦ iteratedDeriv s (S N))
      (iteratedDeriv s (logDeriv (invMultGammaWeierstrass n))) atTop U ∧
      ∀ N : ℕ, DifferentiableOn ℂ (iteratedDeriv s (S N)) U := by
    induction s with
    | zero => simpa only [iteratedDeriv_zero] using ⟨htend0, fun N ↦
        DifferentiableOn.fun_sum fun k _ _ hw ↦ (hld_diff k hw).differentiableWithinAt⟩
    | succ s ih =>
      refine ⟨by simpa only [Function.comp_def, ← iteratedDeriv_succ] using
          ih.1.deriv (Eventually.of_forall ih.2) Metric.isOpen_ball, fun N ↦ ?_⟩
      rw [iteratedDeriv_succ]
      exact ((ih.2 N).analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn
  have hS_eval (N : ℕ) : iteratedDeriv r (S N) z =
      ∑ k ∈ Finset.range N, iteratedDeriv r (logDeriv (multGammaFactor n k)) z :=
    iteratedDeriv_fun_sum fun k _ ↦ ((DifferentiableOn.analyticOnNhd
      (fun w hw ↦ (hld_diff k hw).differentiableWithinAt) Metric.isOpen_ball) z
      (Metric.mem_ball_self hδ)).contDiffAt
  simpa only [hS_eval] using (htend r).1.tendsto_at (Metric.mem_ball_self hδ)

/-- Higher-order partial-fraction series for
`iteratedDeriv r (logDeriv (invMultGammaWeierstrass n))` when `n ≤ r` and `z ∉ {-1, -2, ...}`. -/
theorem hasSum_iteratedDeriv_logDeriv_invMultGammaWeierstrass {n r : ℕ} (hn : 1 ≤ n)
    (hr : n ≤ r) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m + 1 : ℂ)) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ r * (r.factorial : ℂ) *
        (Nat.choose (n - 1 + k) (n - 1) : ℂ) / (z + ((k : ℂ) + 1)) ^ (r + 1))
      (iteratedDeriv r (logDeriv (invMultGammaWeierstrass n)) z) := by
  have hlim := tendsto_iteratedDeriv_partialSum_logDeriv (r := r) hn hz
  simp_rw [Finset.sum_congr rfl fun k _ ↦ iteratedDeriv_logDeriv_multGammaFactor hn hr
    (fun h ↦ hz k (eq_neg_of_add_eq_zero_left h))] at hlim
  refine (hasSum_iff_tendsto_nat_of_summable_norm ?_).mpr hlim
  refine (summable_const_div_add_one_sq
    ((r.factorial : ℝ) * 2 ^ (r + 1))).of_norm_bounded_eventually_nat ?_
  refine Filter.eventually_atTop.mpr ⟨2 * ⌈‖z‖⌉₊ + 1, fun k hk ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlow := half_le_norm_add_nat_add_one hk
  have hc_le : (Nat.choose (n - 1 + k) (n - 1) : ℝ) ≤ ((k : ℝ) + 1) ^ (r - 1) :=
    (by exact_mod_cast choose_add_le_pow (n - 1) k :
      (Nat.choose (n - 1 + k) (n - 1) : ℝ) ≤ ((k : ℝ) + 1) ^ (n - 1)).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_div, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
  calc (r.factorial : ℝ) * (Nat.choose (n - 1 + k) (n - 1) : ℝ) / ‖z + ((k : ℂ) + 1)‖ ^ (r + 1)
      ≤ (r.factorial : ℝ) * ((k : ℝ) + 1) ^ (r - 1) / (((k : ℝ) + 1) / 2) ^ (r + 1) := by gcongr
    _ = ((r.factorial : ℝ) * 2 ^ (r + 1)) / ((k : ℝ) + 1) ^ 2 := by
        rw [div_pow, show r + 1 = (r - 1) + 2 by omega, pow_add]; field_simp [hm_pos.ne']

private lemma ne_neg_succ_of_neg_one_lt_re {w : ℂ} (hw : -1 < w.re) (m : ℕ) :
    w ≠ -(m + 1 : ℂ) := fun hm ↦ by
  have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma ne_neg_nat_of_re_pos {w : ℂ} (hw : 0 < w.re) (m : ℕ) : w ≠ -(m : ℂ) := fun hm ↦ by
  have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]

/-- On the open half-plane `{-1 < z.re}`, the `n`-th derivative of
`logDeriv (invMultGammaWeierstrass n)` equals
`(-1)^n * n! * ∑' k, Nat.choose (n - 1 + k) (n - 1) / (z + k + 1)^(n + 1)`. -/
theorem iteratedDeriv_logDeriv_invMultGammaWeierstrass {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : -1 < z.re) :
    iteratedDeriv n (logDeriv (invMultGammaWeierstrass n)) z =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) *
        ∑' k : ℕ, (Nat.choose (n - 1 + k) (n - 1) : ℂ) / (z + ((k : ℂ) + 1)) ^ (n + 1) := by
  have hs := hasSum_iteratedDeriv_logDeriv_invMultGammaWeierstrass hn (le_refl n)
    (ne_neg_succ_of_neg_one_lt_re hz)
  rw [← hs.tsum_eq, ← tsum_mul_left]; exact tsum_congr fun k ↦ by ring

/-! ### Normalizing polynomials and the complex multiple gamma functions -/

private lemma analyticAt_logDeriv_invMultGammaWeierstrass {m : ℕ} (hm : 1 ≤ m) {z : ℂ}
    (hz : ∀ k : ℕ, z ≠ -(k + 1 : ℂ)) :
    AnalyticAt ℂ (logDeriv (invMultGammaWeierstrass m)) z := by
  have han :=
    (differentiable_invMultGammaWeierstrass m).differentiableOn.analyticOnNhd isOpen_univ
  have hne : invMultGammaWeierstrass m z ≠ 0 :=
    (invMultGammaWeierstrass_eq_zero_iff hm z).not.mpr (by simpa using hz)
  rw [show logDeriv (invMultGammaWeierstrass m) =
      fun w ↦ deriv (invMultGammaWeierstrass m) w / invMultGammaWeierstrass m w from
    funext (logDeriv_apply _)]
  exact (han.deriv z (Set.mem_univ z)).div (han z (Set.mem_univ z)) hne

private lemma aeval_realPoly_conj (P : Polynomial ℝ) (w : ℂ) :
    (Polynomial.aeval (conj w) P : ℂ) = conj (Polynomial.aeval w P : ℂ) :=
  Polynomial.aeval_algHom_apply Complex.conjAe w P

private lemma aeval_ofReal (P : Polynomial ℝ) (x : ℝ) :
    (Polynomial.aeval (x : ℂ) P : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  simpa [Complex.coe_algebraMap] using Polynomial.aeval_algebraMap_apply ℂ x P

private lemma differentiableOn_iteratedDeriv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (m : ℕ) : DifferentiableOn ℂ (iteratedDeriv m f) U := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact (ih.analyticOnNhd hU).deriv.differentiableOn

private lemma iteratedDeriv_ofReal_eq_self {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U)
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ U → ((f (x : ℂ)).re : ℂ) = f (x : ℂ))
    (k : ℕ) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    ((iteratedDeriv k f (x : ℂ)).re : ℂ) = iteratedDeriv k f (x : ℂ) := by
  induction k generalizing x with
  | zero => simpa using hreal x hx
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hf_at : DifferentiableAt ℂ (iteratedDeriv k f) (x : ℂ) :=
      (differentiableOn_iteratedDeriv hU hf k).differentiableAt (hU.mem_nhds hx)
    have hev : (fun u : ℝ ↦ iteratedDeriv k f (u : ℂ)) =ᶠ[𝓝 x]
        fun u : ℝ ↦ ((iteratedDeriv k f (u : ℂ)).re : ℂ) :=
      Filter.eventually_of_mem ((Complex.continuous_ofReal.isOpen_preimage U hU).mem_nhds hx)
        fun _ hu ↦ (ih hu).symm
    exact (hf_at.hasDerivAt.comp_ofReal.unique
      (hf_at.hasDerivAt.real_of_complex.ofReal_comp.congr_of_eventuallyEq hev)).symm

private lemma eq_taylor_of_iteratedDeriv_eq_zero {G : ℂ → ℂ} (k : ℕ)
    (hG : DifferentiableOn ℂ G {w : ℂ | -1 < w.re})
    (hreal : ∀ x : ℝ, -1 < x → ((G (x : ℂ)).re : ℂ) = G (x : ℂ))
    (hvan : ∀ w : ℂ, -1 < w.re → iteratedDeriv k G w = 0) :
    ∀ w : ℂ, -1 < w.re → G w = (Polynomial.aeval w (∑ j ∈ Finset.range k,
      Polynomial.C ((iteratedDeriv j G 0).re / (j.factorial : ℝ)) * Polynomial.X ^ j) : ℂ) := by
  let U : Set ℂ := {w : ℂ | -1 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUp : IsPreconnected U := (convex_halfSpace_re_gt (-1 : ℝ)).isPreconnected
  have h0U : (0 : ℂ) ∈ U := by simp [U]
  induction k generalizing G with
  | zero => intro w hw; simpa using hvan w hw
  | succ k ih =>
    have hconst : ∀ w ∈ U, iteratedDeriv k G w = iteratedDeriv k G 0 := fun w hw ↦
      hU.is_const_of_deriv_eq_zero hUp (differentiableOn_iteratedDeriv hU hG k)
        (fun u hu ↦ by simpa [← iteratedDeriv_succ] using hvan u hu) hw h0U
    have hreal₀ : ((iteratedDeriv k G 0).re : ℂ) = iteratedDeriv k G 0 := by
      simpa using iteratedDeriv_ofReal_eq_self hU hG
        (fun x hx ↦ hreal x (by simpa [U] using hx)) k (x := 0) h0U
    set c : ℝ := (iteratedDeriv k G 0).re / (k.factorial : ℝ)
    let G₁ : ℂ → ℂ := fun w ↦ G w - (c : ℂ) * w ^ k
    have hG₁ : DifferentiableOn ℂ G₁ U :=
      hG.sub ((differentiableOn_const _).mul (differentiableOn_id.pow k))
    have hreal₁ : ∀ x : ℝ, -1 < x → ((G₁ (x : ℂ)).re : ℂ) = G₁ (x : ℂ) := fun x hx ↦ by
      dsimp only [G₁]; rw [← hreal x hx, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, Complex.ofReal_re]
    have hcdP (r : ℕ) (w : ℂ) : ContDiffAt ℂ r (fun u : ℂ ↦ (c : ℂ) * u ^ k) w :=
      (analyticAt_const.mul (analyticAt_id.pow k)).contDiffAt
    have hvan₁ : ∀ w : ℂ, -1 < w.re → iteratedDeriv k G₁ w = 0 := fun w hw ↦ by
      change iteratedDeriv k (fun u ↦ G u - (c : ℂ) * u ^ k) w = 0
      rw [iteratedDeriv_fun_sub (hG.analyticOnNhd hU w hw).contDiffAt (hcdP k w),
        iteratedDeriv_const_mul_field, iteratedDeriv_pow, Nat.sub_self, pow_zero, mul_one,
        Nat.descFactorial_self, hconst w hw, ← hreal₀]
      simp only [c]; push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne']; ring
    have heval0 : ∀ j ∈ Finset.range k, iteratedDeriv j G₁ 0 = iteratedDeriv j G 0 :=
      fun j hj ↦ by
        change iteratedDeriv j (fun u ↦ G u - (c : ℂ) * u ^ k) 0 = iteratedDeriv j G 0
        rw [iteratedDeriv_fun_sub (hG.analyticOnNhd hU 0 h0U).contDiffAt (hcdP j 0),
          iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_range.mp hj).ne,
          Nat.cast_zero, mul_zero, sub_zero]
    intro w hw; have hsub := ih hG₁ hreal₁ hvan₁ w hw
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [heval0 j hj]] at hsub
    rw [Finset.sum_range_succ, map_add, map_mul, Polynomial.aeval_C, Complex.coe_algebraMap,
      map_pow, Polynomial.aeval_X]; dsimp only [G₁] at hsub; linear_combination hsub

private lemma invMultGammaWeierstrass_ofReal_pos (n : ℕ) {x : ℝ} (hx : -1 < x) :
    0 < (invMultGammaWeierstrass n (x : ℂ)).re ∧
      ((invMultGammaWeierstrass n (x : ℂ)).re : ℂ) = invMultGammaWeierstrass n (x : ℂ) := by
  have hreal : ((invMultGammaWeierstrass n (x : ℂ)).re : ℂ) = invMultGammaWeierstrass n (x : ℂ) :=
    Complex.conj_eq_iff_re.mp (by rw [← invMultGammaWeierstrass_conj, Complex.conj_ofReal])
  refine ⟨?_, hreal⟩
  by_cases hn : n = 0
  · subst hn; simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hre_ne : (invMultGammaWeierstrass n (x : ℂ)).re ≠ 0 := fun h ↦
      ((invMultGammaWeierstrass_eq_zero_iff hn1 (x : ℂ)).not.mpr
        (by push Not; exact ne_neg_succ_of_neg_one_lt_re (by simpa using hx)))
        (by rw [← hreal, h, Complex.ofReal_zero])
    have htend : Tendsto (fun N ↦ (∏ k ∈ Finset.range N, multGammaFactor n k (x : ℂ)).re)
        atTop (𝓝 (invMultGammaWeierstrass n (x : ℂ)).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (invMultGammaWeierstrass_def n _ ▸
        (AutomorphicForm.multipliable_of_locally_summable
          (multGammaFactor_locally_summable n) _).hasProd.tendsto_prod_nat)
    let f : ℕ → ℝ := fun k ↦ (1 + x / ((k : ℝ) + 1)) ^ Nat.choose (n - 1 + k) (n - 1) *
      Real.exp (-(Nat.choose (n - 1 + k) (n - 1) : ℝ) *
        ∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j - 1) * (x / ((k : ℝ) + 1)) ^ j / (j : ℝ))
    have hfac (k : ℕ) : multGammaFactor n k (x : ℂ) = (f k : ℂ) ∧ 0 < f k := by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1x : 0 < 1 + x / ((k : ℝ) + 1) := by
        rw [one_add_div hk.ne']; exact div_pos (by linarith) hk
      exact ⟨by rw [multGammaFactor_of_pos hn1]; dsimp only [f]; push_cast; rfl,
        mul_pos (pow_pos h1x _) (Real.exp_pos _)⟩
    refine lt_of_le_of_ne (ge_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)) hre_ne.symm
    have hp : ∏ k ∈ Finset.range N, multGammaFactor n k (x : ℂ) =
        ((∏ k ∈ Finset.range N, f k : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun k _ ↦ (hfac k).1
    rw [hp, Complex.ofReal_re]; exact Finset.prod_nonneg fun k _ ↦ (hfac k).2.le

private noncomputable def polyIntegral (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff k / ((k : ℝ) + 1)) *
    Polynomial.X ^ (k + 1)

private lemma polyIntegral_natDegree_le (P : Polynomial ℝ) :
    (polyIntegral P).natDegree ≤ P.natDegree + 1 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hk; omega)

private lemma polyIntegral_derivative (P : Polynomial ℝ) : (polyIntegral P).derivative = P := by
  rw [polyIntegral, Polynomial.derivative_sum]
  conv_rhs => rw [Polynomial.as_sum_range' P (P.natDegree + 1) (Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_C_mul_X_pow, Polynomial.C_mul_X_pow_eq_monomial]
  congr 1; push_cast; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]

private noncomputable def bernoulliAntidiffMono (k : ℕ) : Polynomial ℝ :=
  Polynomial.C ((k : ℝ) + 1)⁻¹ * ((Polynomial.bernoulli (k + 1)).map (algebraMap ℚ ℝ) -
    Polynomial.C ((_root_.bernoulli (k + 1) : ℚ) : ℝ))

private lemma bernoulliAntidiffMono_natDegree_le (k : ℕ) :
    (bernoulliAntidiffMono k).natDegree ≤ k + 1 :=
  (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans
    (max_le (Polynomial.natDegree_map_le.trans (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun _ hi ↦ by simp [Polynomial.coeff_bernoulli, hi.not_ge])) (by simp)))

private lemma bernoulliAntidiffMono_eval_zero (k : ℕ) : (bernoulliAntidiffMono k).eval 0 = 0 := by
  simp [bernoulliAntidiffMono, Polynomial.eval_map, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.bernoulli_eval_zero]

private lemma bernoulliAntidiffMono_fwdDiff (k : ℕ) :
    (bernoulliAntidiffMono k).comp (Polynomial.X + 1) - bernoulliAntidiffMono k =
      Polynomial.X ^ k := by
  have hcomp : ((Polynomial.bernoulli (k + 1)).map (algebraMap ℚ ℝ)).comp (Polynomial.X + 1) =
      (Polynomial.bernoulli (k + 1)).map (algebraMap ℚ ℝ) +
        Polynomial.C ((k : ℝ) + 1) * Polynomial.X ^ k := by
    have hmap := congr_arg (Polynomial.map (algebraMap ℚ ℝ))
      (Polynomial.bernoulli_comp_one_add_X (k + 1))
    simp only [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
      nsmul_eq_mul, Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_pow] at hmap
    rw [add_comm (1 : Polynomial ℝ)] at hmap
    simpa only [← Polynomial.C_eq_natCast, ← Polynomial.C_1, ← Polynomial.C_add,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using hmap
  simp only [bernoulliAntidiffMono, Polynomial.mul_comp, Polynomial.sub_comp,
    Polynomial.C_comp, hcomp]
  rw [← mul_sub, sub_sub_sub_cancel_right, add_sub_cancel_left, ← mul_assoc, ← Polynomial.C_mul,
    inv_mul_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0), Polynomial.C_1, one_mul]

private noncomputable def fwdAntidiff (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff k) * bernoulliAntidiffMono k

private lemma fwdAntidiff_natDegree_le (P : Polynomial ℝ) :
    (fwdAntidiff P).natDegree ≤ P.natDegree + 1 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (Polynomial.natDegree_C_mul_le _ _).trans
      ((bernoulliAntidiffMono_natDegree_le k).trans (by have := Finset.mem_range.mp hk; omega))

private lemma fwdAntidiff_eval_zero (P : Polynomial ℝ) : (fwdAntidiff P).eval 0 = 0 := by
  rw [fwdAntidiff, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [bernoulliAntidiffMono_eval_zero]

private lemma fwdAntidiff_fwdDiff (P : Polynomial ℝ) :
    (fwdAntidiff P).comp (Polynomial.X + 1) - fwdAntidiff P = P := by
  simp only [fwdAntidiff, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
    ← Finset.sum_sub_distrib, ← mul_sub, bernoulliAntidiffMono_fwdDiff]
  conv_rhs => rw [Polynomial.as_sum_range' P (P.natDegree + 1) (Nat.lt_succ_self _)]
  simp only [Polynomial.C_mul_X_pow_eq_monomial]

private noncomputable def shiftLogDerivDiff (n : ℕ) (Q : Polynomial ℝ) (w : ℂ) : ℂ :=
  logDeriv (invMultGammaWeierstrass (n + 1)) (w + 1) -
    logDeriv (invMultGammaWeierstrass (n + 1)) w +
    logDeriv (invMultGammaWeierstrass n) w - (Polynomial.aeval w Q.derivative : ℂ)

private noncomputable def nextMultGammaPolyTaylor (n : ℕ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range n, Polynomial.C
    ((iteratedDeriv k (shiftLogDerivDiff n Q) 0).re / (k.factorial : ℝ)) * Polynomial.X ^ k

private noncomputable def nextMultGammaPolyBase (n : ℕ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  fwdAntidiff (polyIntegral (nextMultGammaPolyTaylor n Q))

private noncomputable def nextMultGammaPoly (n : ℕ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  let Q₀ := nextMultGammaPolyBase n Q
  Q₀ + Polynomial.C (Real.log (Complex.exp (-(Polynomial.aeval (1 : ℂ) Q₀)) *
    invMultGammaWeierstrass (n + 1) 1).re) * Polynomial.X

private lemma nextMultGammaPoly_natDegree_le {n : ℕ} (hn : 1 ≤ n) (Q : Polynomial ℝ) :
    (nextMultGammaPoly n Q).natDegree ≤ n + 1 :=
  (Polynomial.natDegree_add_le _ _).trans <| max_le ((fwdAntidiff_natDegree_le _).trans <|
    Nat.succ_le_succ ((polyIntegral_natDegree_le _).trans <| Nat.succ_le_of_lt
      ((Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
        (Polynomial.natDegree_C_mul_X_pow_le (_ : ℝ) k).trans
          (by have := Finset.mem_range.mp hk; omega)).trans_lt (by omega : n - 1 < n))))
    (by
      rw [← pow_one Polynomial.X]
      exact (Polynomial.natDegree_C_mul_X_pow_le (_ : ℝ) 1).trans (Nat.le_add_left 1 n))

private lemma nextMultGammaPoly_eval_zero (n : ℕ) (Q : Polynomial ℝ) :
    (nextMultGammaPoly n Q).eval 0 = 0 := by
  simp [nextMultGammaPoly, nextMultGammaPolyBase, fwdAntidiff_eval_zero]

private lemma iteratedDeriv_shiftLogDerivDiff_eq_zero {n : ℕ} (hn : 1 ≤ n) {Q : Polynomial ℝ}
    (hdeg : Q.natDegree ≤ n) {w : ℂ} (hw : -1 < w.re) :
    iteratedDeriv n (shiftLogDerivDiff n Q) w = 0 := by
  have hw_ne := ne_neg_succ_of_neg_one_lt_re hw
  have hw1_ne := ne_neg_succ_of_neg_one_lt_re (w := w + 1) (by simp [Complex.add_re]; linarith)
  have hcd1 : ContDiffAt ℂ n (fun u ↦ logDeriv (invMultGammaWeierstrass (n + 1)) (u + 1)) w :=
    ((analyticAt_logDeriv_invMultGammaWeierstrass (by omega) hw1_ne).fun_comp
      (f := fun u : ℂ ↦ u + 1) (x := w) (analyticAt_id.add analyticAt_const)).contDiffAt
  have hcd2 := (analyticAt_logDeriv_invMultGammaWeierstrass (m := n + 1) (by omega)
    hw_ne).contDiffAt (n := n)
  have hcd3 := (analyticAt_logDeriv_invMultGammaWeierstrass (m := n) hn hw_ne).contDiffAt (n := n)
  have hcd4 := ((Polynomial.differentiable_aeval Q.derivative).analyticAt w).contDiffAt (n := n)
  have hpoly0 : iteratedDeriv n (fun u : ℂ ↦ (Polynomial.aeval u Q.derivative : ℂ)) w = 0 := by
    simpa only [one_mul, sub_zero] using iteratedDeriv_aeval_sub_eq_zero
      ((Polynomial.natDegree_derivative_le Q).trans_lt (by omega)) 1 0 w
  rw [show shiftLogDerivDiff n Q = fun u ↦ ((logDeriv (invMultGammaWeierstrass (n + 1)) (u + 1) -
      logDeriv (invMultGammaWeierstrass (n + 1)) u) + logDeriv (invMultGammaWeierstrass n) u) -
      (Polynomial.aeval u Q.derivative : ℂ) from rfl,
    iteratedDeriv_fun_sub ((hcd1.sub hcd2).add hcd3) hcd4, hpoly0, sub_zero,
    iteratedDeriv_fun_add (hcd1.sub hcd2) hcd3, iteratedDeriv_fun_sub hcd1 hcd2,
    iteratedDeriv_comp_add_const]
  dsimp only
  have ht1 := tendsto_iteratedDeriv_partialSum_logDeriv (r := n) (n := n + 1) (by omega) hw1_ne
  have ht2 := tendsto_iteratedDeriv_partialSum_logDeriv (r := n) (n := n + 1) (by omega) hw_ne
  have ht3 := tendsto_iteratedDeriv_partialSum_logDeriv (r := n) (n := n) hn hw_ne
  let F : ℕ → ℂ := fun N ↦ if N = 0 then 0 else (-1 : ℂ) ^ n * (n.factorial : ℂ) *
    (Nat.choose (n + (N - 1)) n : ℂ) / (w + ((N : ℂ) + 1)) ^ (n + 1)
  have htel (N : ℕ) : (∑ k ∈ Finset.range N, iteratedDeriv n
      (logDeriv (multGammaFactor (n + 1) k)) (w + 1)) - (∑ k ∈ Finset.range N, iteratedDeriv n
        (logDeriv (multGammaFactor (n + 1) k)) w) + (∑ k ∈ Finset.range N, iteratedDeriv n
        (logDeriv (multGammaFactor n k)) w) = F N := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hstep (k : ℕ) : iteratedDeriv n (logDeriv (multGammaFactor (n + 1) k)) (w + 1) -
        iteratedDeriv n (logDeriv (multGammaFactor (n + 1) k)) w +
        iteratedDeriv n (logDeriv (multGammaFactor n k)) w = F (k + 1) - F k := by
      have hw1k : (w + 1) + ((k : ℂ) + 1) ≠ 0 := fun h ↦ hw1_ne k (eq_neg_of_add_eq_zero_left h)
      have hwk : w + ((k : ℂ) + 1) ≠ 0 := fun h ↦ hw_ne k (eq_neg_of_add_eq_zero_left h)
      rw [iteratedDeriv_logDeriv_multGammaFactor_pred n k hw1k,
        iteratedDeriv_logDeriv_multGammaFactor_pred n k hwk,
        iteratedDeriv_logDeriv_multGammaFactor hn (le_refl n) hwk,
        show w + 1 + ((k : ℂ) + 1) = w + ((k : ℂ) + 2) by ring]
      cases k with
      | zero => simp [F]; ring
      | succ m =>
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp only [F, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
        rw [show Nat.choose (j + 1 + (m + 1)) (j + 1) = Nat.choose (j + 1 + m) j +
            Nat.choose (j + 1 + m) (j + 1) by
          rw [show j + 1 + (m + 1) = (j + 1 + m) + 1 by omega, Nat.choose_succ_succ, add_comm]]
        rw [show Nat.choose (j + 1 - 1 + (m + 1)) (j + 1 - 1) = Nat.choose (j + 1 + m) j by
          congr 1; omega]
        push_cast; ring
    simp_rw [hstep, Finset.sum_range_sub]; simp [F]
  have ht0 : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨2 * ⌈‖w‖⌉₊ + 1, fun N hN ↦ ?_⟩) (by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := (n.factorial : ℝ) * 2 ^ (n + 1))).mul
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
            (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop)
    have hN0 : N ≠ 0 := by omega
    rw [norm_norm]; simp only [F, hN0, ite_false, norm_div, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, Complex.norm_natCast]
    have hm_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hlow := half_le_norm_add_nat_add_one hN
    have h1 := choose_add_le_pow n (N - 1); rw [show (N - 1) + 1 = N by omega] at h1
    have hc_le : (Nat.choose (n + (N - 1)) n : ℝ) ≤ ((N : ℝ) + 1) ^ n :=
      (by exact_mod_cast h1 : (Nat.choose (n + (N - 1)) n : ℝ) ≤ (N : ℝ) ^ n).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg N) (by linarith) n)
    calc (n.factorial : ℝ) * (Nat.choose (n + (N - 1)) n : ℝ) / ‖w + ((N : ℂ) + 1)‖ ^ (n + 1)
        ≤ (n.factorial : ℝ) * ((N : ℝ) + 1) ^ n / (((N : ℝ) + 1) / 2) ^ (n + 1) := by gcongr
      _ = (n.factorial : ℝ) * 2 ^ (n + 1) / ((N : ℝ) + 1) := by
            rw [div_pow, div_div_eq_mul_div, pow_succ ((N : ℝ) + 1) n]; field_simp [hm_pos.ne']
  exact tendsto_nhds_unique (((ht1.sub ht2).add ht3).congr htel) ht0

private lemma eqOn_of_logDeriv_eqOn {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUp : IsPreconnected U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hf0 : ∀ z ∈ U, f z ≠ 0) (hg0 : ∀ z ∈ U, g z ≠ 0) (hld : ∀ z ∈ U, logDeriv f z = logDeriv g z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (heq0 : f z₀ = g z₀) : Set.EqOn f g U := by
  have hconst : ∀ z ∈ U, f z / g z = f z₀ / g z₀ := fun z hz ↦
    hU.is_const_of_deriv_eq_zero hUp (hf.div hg hg0) (fun u hu ↦ by
      rw [((hf.differentiableAt (hU.mem_nhds hu)).hasDerivAt.div
        (hg.differentiableAt (hU.mem_nhds hu)).hasDerivAt (hg0 u hu)).deriv]
      have hmul := congr_arg (· * (f u * g u)) (by simpa [logDeriv_apply] using hld u hu)
      field_simp [hf0 u hu, hg0 u hu] at hmul
      simp [show deriv f u * g u - f u * deriv g u = 0 by linear_combination hmul]) hz hz₀
  exact fun z hz ↦ (div_eq_one_iff_eq (hg0 z hz)).mp <|
    by rw [hconst z hz, heq0, div_self (hg0 z₀ hz₀)]

private lemma eq_of_re_pos {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hre : ∀ z : ℂ, 0 < z.re → f z = g z) : f = g :=
  (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := (1 : ℂ))
    (Filter.eventually_of_mem (nhdsWithin_le_nhds
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))) hre).frequently

private lemma logDeriv_comp_add_const {f : ℂ → ℂ} (c : ℂ) {w : ℂ}
    (hf : DifferentiableAt ℂ f (w + c)) :
    logDeriv (fun u ↦ f (u + c)) w = logDeriv f (w + c) := by
  have hd : HasDerivAt (fun u ↦ f (u + c)) (deriv f (w + c)) w := by
    simpa only [Function.comp_def, mul_one] using
      hf.hasDerivAt.comp w ((hasDerivAt_id' w).add_const c)
  rw [logDeriv_apply, logDeriv_apply, hd.deriv]

private noncomputable def expPolyW (P : Polynomial ℝ) (m : ℕ) (w : ℂ) : ℂ :=
  Complex.exp (-(Polynomial.aeval w P : ℂ)) * invMultGammaWeierstrass m w

private lemma differentiable_expPolyW (P : Polynomial ℝ) (m : ℕ) :
    Differentiable ℂ (expPolyW P m) :=
  (Complex.differentiable_exp.fun_comp (Polynomial.differentiable_aeval P).fun_neg).mul
    (differentiable_invMultGammaWeierstrass m)

private lemma expPolyW_ne_zero {m : ℕ} (hm : 1 ≤ m) (P : Polynomial ℝ) {w : ℂ}
    (hw : -1 < w.re) : expPolyW P m w ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) ((invMultGammaWeierstrass_eq_zero_iff hm w).not.mpr
    (by push Not; exact ne_neg_succ_of_neg_one_lt_re hw))

private lemma expPolyW_zero {P : Polynomial ℝ} (hP : P.eval 0 = 0) (m : ℕ) :
    expPolyW P m 0 = 1 := by
  rw [expPolyW, invMultGammaWeierstrass_zero, mul_one, ← Complex.ofReal_zero, aeval_ofReal, hP]
  simp

private lemma logDeriv_expPolyW (P : Polynomial ℝ) {m : ℕ} (hm : 1 ≤ m) {w : ℂ} (hw : -1 < w.re) :
    logDeriv (expPolyW P m) w =
      -(Polynomial.aeval w P.derivative : ℂ) + logDeriv (invMultGammaWeierstrass m) w := by
  change logDeriv (fun u ↦ Complex.exp (-(Polynomial.aeval u P : ℂ)) *
      invMultGammaWeierstrass m u) w = _
  rw [logDeriv_fun_mul (f := fun u ↦ Complex.exp (-(Polynomial.aeval u P : ℂ))) w
      (Complex.exp_ne_zero _) ((invMultGammaWeierstrass_eq_zero_iff hm w).not.mpr
        (by push Not; exact ne_neg_succ_of_neg_one_lt_re hw))
      (Complex.differentiableAt_exp.comp w (Polynomial.differentiableAt_aeval P).neg)
      (differentiable_invMultGammaWeierstrass m).differentiableAt]
  congr 1; rw [logDeriv_apply, (Polynomial.hasDerivAt_aeval P w).fun_neg.cexp.deriv,
    mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

private lemma logDeriv_invMultGammaWeierstrass_ofReal (m : ℕ) (x : ℝ) :
    ((logDeriv (invMultGammaWeierstrass m) (x : ℂ)).re : ℂ) =
      logDeriv (invMultGammaWeierstrass m) (x : ℂ) := by
  have hw (u : ℝ) (_ : (u : ℂ) ∈ Set.univ) :
      ((invMultGammaWeierstrass m (u : ℂ)).re : ℂ) = invMultGammaWeierstrass m (u : ℂ) :=
    Complex.conj_eq_iff_re.mp (by rw [← invMultGammaWeierstrass_conj, Complex.conj_ofReal])
  have hd := iteratedDeriv_ofReal_eq_self isOpen_univ
    (differentiable_invMultGammaWeierstrass m).differentiableOn hw 1 (Set.mem_univ (x : ℂ))
  rw [iteratedDeriv_one] at hd
  rw [logDeriv_apply, ← hd, ← hw x (Set.mem_univ _), ← Complex.ofReal_div, Complex.ofReal_re]

private lemma nextMultGammaPoly_step {n : ℕ} (hn : 1 ≤ n) {Q : Polynomial ℝ}
    (hdeg : Q.natDegree ≤ n) (h0 : Q.eval 0 = 0) :
    ∀ z : ℂ, (Complex.exp (-(Polynomial.aeval (z + 1 - 1) (nextMultGammaPoly n Q) : ℂ)) *
        invMultGammaWeierstrass (n + 1) (z + 1 - 1)) *
      (Complex.exp (-(Polynomial.aeval (z - 1) Q : ℂ)) * invMultGammaWeierstrass n (z - 1)) =
      Complex.exp (-(Polynomial.aeval (z - 1) (nextMultGammaPoly n Q) : ℂ)) *
        invMultGammaWeierstrass (n + 1) (z - 1) := by
  let R := nextMultGammaPolyTaylor n Q; let Q₀ := nextMultGammaPolyBase n Q
  let r₀ : ℝ := (expPolyW Q₀ (n + 1) 1).re; let Q₁ := nextMultGammaPoly n Q
  let U : Set ℂ := {w : ℂ | -1 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hw1_re {w : ℂ} (hw : -1 < w.re) : -1 < (w + 1).re := by simp [Complex.add_re]; linarith
  have hshift_diff : DifferentiableOn ℂ (shiftLogDerivDiff n Q) U := fun w hw ↦ by
    have hw_ne := ne_neg_succ_of_neg_one_lt_re hw
    have hw1_ne := ne_neg_succ_of_neg_one_lt_re (w := w + 1) (hw1_re hw)
    exact (((((analyticAt_logDeriv_invMultGammaWeierstrass (m := n + 1) (by omega) hw1_ne
      ).fun_comp (f := fun u : ℂ ↦ u + 1) (x := w) (analyticAt_id.add analyticAt_const)
      ).differentiableAt.fun_sub (analyticAt_logDeriv_invMultGammaWeierstrass (m := n + 1)
        (by omega) hw_ne).differentiableAt).fun_add (analyticAt_logDeriv_invMultGammaWeierstrass
          (m := n) hn hw_ne).differentiableAt).fun_sub
      (Polynomial.differentiableAt_aeval Q.derivative (x := w))).differentiableWithinAt
  have hshift_real : ∀ x : ℝ, -1 < x →
      ((shiftLogDerivDiff n Q (x : ℂ)).re : ℂ) = shiftLogDerivDiff n Q (x : ℂ) := fun x _ ↦ by
    have h1 := logDeriv_invMultGammaWeierstrass_ofReal (n + 1) (x + 1)
    rw [Complex.ofReal_add, Complex.ofReal_one] at h1; dsimp only [shiftLogDerivDiff]
    rw [← h1, ← logDeriv_invMultGammaWeierstrass_ofReal (n + 1) x,
      ← logDeriv_invMultGammaWeierstrass_ofReal n x, aeval_ofReal]
    simp only [← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.ofReal_re]
  have hR_eq := eq_taylor_of_iteratedDeriv_eq_zero n hshift_diff hshift_real
    fun w hw ↦ iteratedDeriv_shiftLogDerivDiff_eq_zero hn hdeg hw
  have hd0 := differentiable_expPolyW Q₀ (n + 1)
  have hdn := differentiable_expPolyW Q n; have hd1 := differentiable_expPolyW Q₁ (n + 1)
  have heq_W : Set.EqOn (fun w ↦ expPolyW Q₀ (n + 1) (w + 1) * expPolyW Q n w)
      (fun w ↦ expPolyW Q₀ (n + 1) 1 * expPolyW Q₀ (n + 1) w) U := by
    have hne1 {w : ℂ} (hw : -1 < w.re) := expPolyW_ne_zero (m := n + 1) (by omega) Q₀ hw
    have h1ne := hne1 (w := (1 : ℂ)) (by norm_num)
    refine eqOn_of_logDeriv_eqOn hU (convex_halfSpace_re_gt (-1 : ℝ)).isPreconnected
      ((hd0.fun_comp (differentiable_fun_id.add_const 1)).mul hdn).differentiableOn
      ((differentiableOn_const _).mul hd0.differentiableOn)
      (fun _ hw ↦ mul_ne_zero (hne1 (hw1_re hw)) (expPolyW_ne_zero (m := n) hn Q hw))
      (fun _ hw ↦ mul_ne_zero h1ne (hne1 hw)) (fun w hw ↦ ?_) (z₀ := 0)
      (by rw [Set.mem_ofPred_eq, Complex.zero_re]; norm_num) (by
        rw [zero_add, expPolyW_zero h0, mul_one]; dsimp only [Q₀, nextMultGammaPolyBase]
        rw [expPolyW_zero (fwdAntidiff_eval_zero _), mul_one])
    rw [logDeriv_fun_mul (f := fun u ↦ expPolyW Q₀ (n + 1) (u + 1)) (g := expPolyW Q n) w
        (hne1 (hw1_re hw)) (expPolyW_ne_zero (m := n) hn Q hw)
        (hd0.fun_comp (differentiable_fun_id.add_const 1)).differentiableAt hdn.differentiableAt,
      logDeriv_fun_mul (f := fun _ ↦ expPolyW Q₀ (n + 1) 1) (g := expPolyW Q₀ (n + 1)) w h1ne
        (hne1 hw) (differentiableAt_const _) hd0.differentiableAt, logDeriv_const, Pi.zero_apply,
      zero_add, logDeriv_comp_add_const 1 hd0.differentiableAt,
      logDeriv_expPolyW Q₀ (m := n + 1) (by omega) (hw1_re hw),
      logDeriv_expPolyW Q₀ (m := n + 1) (by omega) hw, logDeriv_expPolyW Q (m := n) hn hw]
    have hQ₀_eval : (Polynomial.aeval (w + 1) Q₀.derivative : ℂ) -
        (Polynomial.aeval w Q₀.derivative : ℂ) = (Polynomial.aeval w R : ℂ) := by
      have hev := congr_arg (Polynomial.aeval w) (show (Q₀.comp (Polynomial.X + 1) -
        Q₀).derivative = R by dsimp only [Q₀, nextMultGammaPolyBase]; rw [fwdAntidiff_fwdDiff,
          polyIntegral_derivative])
      rw [Polynomial.derivative_sub, Polynomial.derivative_comp, Polynomial.derivative_add,
        Polynomial.derivative_X, Polynomial.derivative_one, add_zero, one_mul, map_sub,
        Polynomial.aeval_comp] at hev
      simpa only [map_add, Polynomial.aeval_X, map_one] using hev
    have hR := hR_eq w hw; dsimp only [shiftLogDerivDiff] at hR
    dsimp only [R, nextMultGammaPolyTaylor] at hQ₀_eval; linear_combination hR - hQ₀_eval
  have hr₀_pos : 0 < r₀ ∧ (r₀ : ℂ) = expPolyW Q₀ (n + 1) 1 := by
    obtain ⟨wpos, hwreal⟩ := invMultGammaWeierstrass_ofReal_pos (n + 1) (x := 1) (by norm_num)
    rw [Complex.ofReal_one] at hwreal
    have hW1 : expPolyW Q₀ (n + 1) 1 =
        ((Real.exp (-(Q₀.eval 1)) * (invMultGammaWeierstrass (n + 1) 1).re : ℝ) : ℂ) := by
      rw [expPolyW, show (Polynomial.aeval (1 : ℂ) Q₀ : ℂ) = ((Q₀.eval 1 : ℝ) : ℂ) by
        simpa using aeval_ofReal Q₀ 1, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      conv_lhs => rw [← hwreal]
      rw [← Complex.ofReal_mul]
    have hr₀_eq : r₀ = Real.exp (-(Q₀.eval 1)) * (invMultGammaWeierstrass (n + 1) 1).re := by
      dsimp only [r₀]; rw [hW1, Complex.ofReal_re]
    exact ⟨hr₀_eq ▸ mul_pos (Real.exp_pos _) wpos, hr₀_eq ▸ hW1.symm⟩
  have hW₁_eq (u : ℂ) : expPolyW Q₁ (n + 1) u =
      Complex.exp (-((Real.log r₀ : ℝ) : ℂ) * u) * expPolyW Q₀ (n + 1) u := by
    dsimp only [expPolyW]; rw [show Q₁ = Q₀ + Polynomial.C (Real.log r₀) * Polynomial.X from rfl,
      map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap, neg_add,
      Complex.exp_add, neg_mul]; ring
  refine fun z ↦ congr_fun (eq_of_re_pos ((hd1.fun_comp (differentiable_fun_id.sub_const 1)
    |>.fun_comp (differentiable_fun_id.add_const 1)).mul (hdn.fun_comp
      (differentiable_fun_id.sub_const 1))) (hd1.fun_comp (differentiable_fun_id.sub_const 1))
    fun w hw ↦ ?_) z
  change expPolyW Q₁ (n + 1) (w + 1 - 1) * expPolyW Q n (w - 1) = expPolyW Q₁ (n + 1) (w - 1)
  have h0 := heq_W (by rw [Complex.sub_re, Complex.one_re]; linarith : -1 < (w - 1).re)
  simp only [sub_add_cancel] at h0
  have hexp : Complex.exp (-((Real.log r₀ : ℝ) : ℂ) * w) * (r₀ : ℂ) =
      Complex.exp (-((Real.log r₀ : ℝ) : ℂ) * (w - 1)) := by
    conv_lhs => rw [show w = (w - 1) + 1 by ring]
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp,
      Real.exp_log hr₀_pos.1]; field_simp [Complex.ofReal_ne_zero.mpr hr₀_pos.1.ne']
  rw [show w + 1 - 1 = w by ring, hW₁_eq w, hW₁_eq (w - 1), mul_assoc, h0, ← hr₀_pos.2,
    ← mul_assoc, hexp]

/-- Normalizing polynomial `Q_n ∈ ℝ[X]` in the Weierstrass product for `Γ_n(z)⁻¹` (`n ≥ 1`),
with `Q_0 = 0`, `Q_1 = -γ X`, and `Q_{n+1}` constructed recursively so that
`Γ_{n+1}(z + 1)⁻¹ Γ_n(z)⁻¹ = Γ_{n+1}(z)⁻¹` and `Γ_{n+1}(1) = Γ_{n+1}(2) = 1`. -/
noncomputable def multGammaPoly : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => -Polynomial.C Real.eulerMascheroniConstant * Polynomial.X
  | n + 2 => nextMultGammaPoly (n + 1) (multGammaPoly (n + 1))

/-- `Complex.multGammaPoly 0 = 0`. -/
@[simp] theorem multGammaPoly_zero : multGammaPoly 0 = 0 := by rfl

/-- `Complex.multGammaPoly 1 = -C γ * X`. -/
theorem multGammaPoly_one :
    multGammaPoly 1 = -Polynomial.C Real.eulerMascheroniConstant * Polynomial.X := by rfl

/-- Degree bound `(Complex.multGammaPoly n).natDegree ≤ n`. -/
theorem multGammaPoly_natDegree_le (n : ℕ) : (multGammaPoly n).natDegree ≤ n := by
  match n with
  | 0 => simp
  | 1 => rw [multGammaPoly_one, ← Polynomial.C_neg, ← pow_one Polynomial.X]
         exact Polynomial.natDegree_C_mul_X_pow_le (-Real.eulerMascheroniConstant) 1
  | n + 2 => exact nextMultGammaPoly_natDegree_le (by omega) _

/-- Zero constant term `(Complex.multGammaPoly n).eval 0 = 0`. -/
@[simp, grind =] theorem multGammaPoly_eval_zero (n : ℕ) : (multGammaPoly n).eval 0 = 0 := by
  match n with
  | 0 => simp
  | 1 => simp [multGammaPoly_one]
  | n + 2 => exact nextMultGammaPoly_eval_zero _ _

/-- The entire reciprocal multiple gamma function `Γ_n(z)⁻¹`. -/
noncomputable def invMultGamma (n : ℕ) (z : ℂ) : ℂ :=
  if n = 0 then z else
    Complex.exp (-(Polynomial.aeval (z - 1) (multGammaPoly n) : ℂ)) *
      invMultGammaWeierstrass n (z - 1)

/-- Definitional unfolding of `Complex.invMultGamma`. -/
theorem invMultGamma_def (n : ℕ) (z : ℂ) :
    invMultGamma n z = if n = 0 then z else
      Complex.exp (-(Polynomial.aeval (z - 1) (multGammaPoly n) : ℂ)) *
        invMultGammaWeierstrass n (z - 1) := by rfl

/-- At order `0`, `Complex.invMultGamma 0 z = z`. -/
@[simp, grind =] theorem invMultGamma_zero (z : ℂ) : invMultGamma 0 z = z := by
  simp [invMultGamma_def]

/-- Unfolding of `Complex.invMultGamma` for `1 ≤ n`. -/
theorem invMultGamma_of_pos {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    invMultGamma n z = Complex.exp (-(Polynomial.aeval (z - 1) (multGammaPoly n) : ℂ)) *
      invMultGammaWeierstrass n (z - 1) := by simp [invMultGamma_def, show n ≠ 0 by omega]

/-- Normalization `Complex.invMultGamma n 1 = 1`. -/
@[simp, grind =] theorem invMultGamma_eval_one (n : ℕ) : invMultGamma n 1 = 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [invMultGamma_of_pos (Nat.pos_of_ne_zero hn), sub_self, invMultGammaWeierstrass_zero,
      mul_one, ← Complex.ofReal_zero, aeval_ofReal, multGammaPoly_eval_zero]; simp

/-- The Barnes/Choi–Srivastava multiple gamma function `Γ_n(z) := (Γ_n(z)⁻¹)⁻¹`. -/
noncomputable def multGamma (n : ℕ) (z : ℂ) : ℂ := (invMultGamma n z)⁻¹

/-- Definitional unfolding of `Complex.multGamma`. -/
theorem multGamma_def (n : ℕ) (z : ℂ) : multGamma n z = (invMultGamma n z)⁻¹ := by rfl

/-- At order `0`, `Complex.multGamma 0 z = z⁻¹`. -/
@[simp, grind =] theorem multGamma_zero (z : ℂ) : multGamma 0 z = z⁻¹ := by simp [multGamma_def]

/-- Normalization `Complex.multGamma n 1 = 1`. -/
@[simp, grind =] theorem multGamma_eval_one (n : ℕ) : multGamma n 1 = 1 := by simp [multGamma_def]

/-- `Complex.invMultGamma n` is an entire function. -/
theorem differentiable_invMultGamma (n : ℕ) : Differentiable ℂ (invMultGamma n) := by
  by_cases hn : n = 0
  · subst hn; rw [funext invMultGamma_zero]; exact differentiable_id
  · rw [show invMultGamma n = fun z ↦ expPolyW (multGammaPoly n) n (z - 1) from
      funext (invMultGamma_of_pos (Nat.pos_of_ne_zero hn))]
    exact (differentiable_expPolyW _ _).fun_comp (differentiable_id.sub_const 1)

/-- Exact zero set of `Complex.invMultGamma n`. -/
theorem invMultGamma_eq_zero_iff (n : ℕ) (z : ℂ) :
    invMultGamma n z = 0 ↔ (if n = 0 then z = 0 else ∃ m : ℕ, z = -(m : ℂ)) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    simp only [hn, ↓reduceIte, invMultGamma_of_pos hn1, mul_eq_zero, Complex.exp_ne_zero,
      false_or, invMultGammaWeierstrass_eq_zero_iff hn1]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by linear_combination hm⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, by linear_combination hm⟩⟩

/-- Nonvanishing of `Complex.multGamma n z` away from nonpositive integers. -/
theorem multGamma_ne_zero {n : ℕ} {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) : multGamma n z ≠ 0 := by
  rw [multGamma_def, ne_eq, inv_eq_zero, invMultGamma_eq_zero_iff]
  split_ifs; · simpa using hz 0
  · push Not; exact hz

/-- Conjugation symmetry of `Complex.invMultGamma`. -/
theorem invMultGamma_conj (n : ℕ) (z : ℂ) :
    invMultGamma n (conj z) = conj (invMultGamma n z) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [invMultGamma_of_pos (Nat.pos_of_ne_zero hn), invMultGamma_of_pos (Nat.pos_of_ne_zero hn)]
    conv_lhs => rw [← map_one conj, ← map_sub]
    rw [map_mul, ← Complex.exp_conj, map_neg, aeval_realPoly_conj, invMultGammaWeierstrass_conj]

/-- Conjugation symmetry of `Complex.multGamma`. -/
theorem multGamma_conj (n : ℕ) (z : ℂ) : multGamma n (conj z) = conj (multGamma n z) := by
  simp [multGamma_def, invMultGamma_conj]

private lemma logDeriv_invMultGamma_of_re_pos {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : 0 < w.re) :
    logDeriv (invMultGamma n) w = -(Polynomial.aeval (w - 1) (multGammaPoly n).derivative : ℂ) +
      logDeriv (invMultGammaWeierstrass n) (w - 1) := by
  have hF : invMultGamma n = fun u ↦ expPolyW (multGammaPoly n) n (u + (-1)) := by
    ext u; rw [invMultGamma_of_pos hn, sub_eq_add_neg]; rfl
  rw [hF, logDeriv_comp_add_const (-1) (differentiable_expPolyW _ _).differentiableAt,
    ← sub_eq_add_neg]
  exact logDeriv_expPolyW (multGammaPoly n) hn (by simp [Complex.sub_re]; linarith)

private lemma invMultGamma_one_eq_one_div_Gamma (z : ℂ) :
    invMultGamma 1 z = (Complex.Gamma z)⁻¹ := by
  refine congr_fun (eq_of_re_pos (differentiable_invMultGamma 1)
    Complex.differentiable_one_div_Gamma fun u hu ↦ ?_) z
  refine eqOn_of_logDeriv_eqOn (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
    (differentiable_invMultGamma 1).differentiableOn
    Complex.differentiable_one_div_Gamma.differentiableOn
    (fun _ hv ↦ by simpa [invMultGamma_eq_zero_iff] using ne_neg_nat_of_re_pos hv)
    (fun _ hv ↦ inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos hv))
    (fun v hv ↦ ?_) (z₀ := (1 : ℂ)) (by norm_num) (by simp [Complex.Gamma_one]) hu
  have hv_ne := ne_neg_nat_of_re_pos hv
  have hd : HasDerivAt (fun w : ℂ ↦ (Complex.Gamma w)⁻¹)
      (-(deriv Complex.Gamma v) / Complex.Gamma v ^ 2) v := by
    simpa only [Pi.inv_def] using
      (Complex.differentiableAt_Gamma v hv_ne).hasDerivAt.inv (Complex.Gamma_ne_zero hv_ne)
  have hlogG : logDeriv (fun w ↦ (Complex.Gamma w)⁻¹) v = -Complex.digamma v := by
    rw [logDeriv_apply, hd.deriv, Complex.digamma_def, logDeriv_apply]
    field_simp [Complex.Gamma_ne_zero hv_ne]
  have hw_ne := ne_neg_succ_of_neg_one_lt_re (w := v - 1) (by
    rw [Complex.sub_re, Complex.one_re]; linarith [show (0 : ℝ) < v.re from hv])
  have hterm (k : ℕ) : (-1 : ℂ) ^ 1 * (Nat.choose (1 - 1 + k) (1 - 1) : ℂ) * (v - 1) ^ 1 /
      (((k : ℂ) + 1) ^ 1 * (v - 1 + ((k : ℂ) + 1))) =
      -(1 / ((k : ℂ) + 1) - 1 / (v + (k : ℂ))) := by
    rw [div_sub_div _ _ (nat_add_one_ne_zero k) fun h ↦ hv_ne k (eq_neg_of_add_eq_zero_left h)]
    simp only [Nat.sub_self, zero_add, Nat.choose_zero_right, Nat.cast_one, pow_one,
      show v - 1 + ((k : ℂ) + 1) = v + (k : ℂ) by ring]; ring
  rw [hlogG, Complex.digamma_eq_gaussSeries hv_ne, logDeriv_invMultGamma_of_re_pos (le_refl 1) hv,
    show -(Polynomial.aeval (v - 1) (multGammaPoly 1).derivative : ℂ) =
      (Real.eulerMascheroniConstant : ℂ) by rw [multGammaPoly_one]; simp [Complex.coe_algebraMap],
    logDeriv_invMultGammaWeierstrass (le_refl 1) hw_ne, tsum_congr hterm, tsum_neg]; ring

/-- Identification at order `1`: `Complex.multGamma 1 z = Complex.Gamma z`. -/
theorem multGamma_one_eq_Gamma (z : ℂ) : multGamma 1 z = Complex.Gamma z := by
  rw [multGamma_def, invMultGamma_one_eq_one_div_Gamma, inv_inv]

/-- Shift functional equation for `Complex.invMultGamma` for all `n : ℕ` and `z : ℂ`. -/
theorem invMultGamma_succ_add_one (n : ℕ) (z : ℂ) :
    invMultGamma (n + 1) (z + 1) * invMultGamma n z = invMultGamma (n + 1) z := by
  cases n with
  | zero =>
    rw [zero_add, invMultGamma_zero, invMultGamma_one_eq_one_div_Gamma,
      invMultGamma_one_eq_one_div_Gamma, mul_comm]
    exact (Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z).symm
  | succ n =>
    rw [invMultGamma_of_pos (by omega), invMultGamma_of_pos (by omega),
      invMultGamma_of_pos (by omega)]
    exact nextMultGammaPoly_step (by omega) (multGammaPoly_natDegree_le _)
      (multGammaPoly_eval_zero _) z

/-- Shift functional equation `Γ_{n+1}(z + 1) = Γ_{n+1}(z) / Γ_n(z)`. -/
theorem multGamma_succ_add_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    multGamma (n + 1) (z + 1) = multGamma (n + 1) z / multGamma n z := by
  have hnz {m : ℕ} (hm : 1 ≤ m) {w : ℂ} (hw : ∀ k : ℕ, w ≠ -(k : ℂ)) : invMultGamma m w ≠ 0 := by
    rw [ne_eq, invMultGamma_eq_zero_iff]; simp only [show m ≠ 0 by omega, ↓reduceIte]
    push Not; exact hw
  have hrec := invMultGamma_succ_add_one n z
  rw [multGamma_def, multGamma_def, multGamma_def, div_eq_mul_inv, inv_inv]
  field_simp [hnz hn hz, hnz (m := n + 1) (by omega) hz, hnz (m := n + 1) (by omega) (w := z + 1)
    fun m hm ↦ hz (m + 1) (by push_cast; linear_combination hm)]; linear_combination -hrec

/-- Identification at order `2`: `Complex.multGamma 2 z = (AutomorphicForm.barnesG z)⁻¹`. -/
theorem multGamma_two_eq_inv_barnesG (z : ℂ) :
    multGamma 2 z = (AutomorphicForm.barnesG z)⁻¹ := by
  rw [multGamma_def]; congr 1
  let Pstar : Polynomial ℝ := Polynomial.C (Real.log (2 * Real.pi) / 2 - 1 / 2) * Polynomial.X -
    Polynomial.C ((Real.eulerMascheroniConstant + 1) / 2) * Polynomial.X ^ 2
  let D : Polynomial ℝ := -multGammaPoly 2 - Pstar
  have hD_deg : D.natDegree ≤ 2 := (Polynomial.natDegree_sub_le _ _).trans (max_le
    (by rw [Polynomial.natDegree_neg]; exact multGammaPoly_natDegree_le 2)
    ((Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans
      (by simp)) (Polynomial.natDegree_C_mul_X_pow_le (_ : ℝ) 2))))
  have hD_eval0 : D.eval 0 = 0 := by simp [D, Pstar, multGammaPoly_eval_zero 2]
  have hbarnes_eq (x : ℝ) (hx : 0 < x) :
      AutomorphicForm.barnesG (x : ℂ) = expPolyW (-Pstar) 2 ((x : ℂ) - 1) := by
    rw [AutomorphicForm.barnesG_def, AutomorphicForm.barnesGPlusOne_def,
      show (2 * (Real.pi : ℂ)) ^ (((x : ℂ) - 1) / 2) = Complex.exp
        (((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) * ((x : ℂ) - 1)) by
          rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
            ← Complex.ofReal_log (by positivity)]; congr 1; push_cast; ring,
      show (∏' k : ℕ, AutomorphicForm.barnesFactor k ((x : ℂ) - 1)) =
        invMultGammaWeierstrass 2 ((x : ℂ) - 1) from
        invMultGammaWeierstrass_def 2 _ ▸ tprod_congr fun k ↦ (multGammaFactor_two k _).symm]
    dsimp only [expPolyW]; rw [← Complex.exp_add]; congr 2
    simp only [Pstar, map_neg, neg_neg, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      map_pow, Complex.coe_algebraMap]; push_cast; ring
  have hD_per (x : ℝ) (hx : 0 < x) : D.eval x = D.eval (x - 1) := by
    have hrec := invMultGamma_succ_add_one 1 (x : ℂ)
    rw [show (1 : ℕ) + 1 = 2 by rfl, invMultGamma_one_eq_one_div_Gamma,
      Complex.Gamma_ofReal] at hrec
    have hG_ne : (Real.barnesG x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.barnesG_pos hx).ne'
    have hGam_ne : (Real.Gamma x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hx).ne'
    have hrat : invMultGamma 2 ((x + 1 : ℝ) : ℂ) / AutomorphicForm.barnesG ((x + 1 : ℝ) : ℂ) =
        invMultGamma 2 (x : ℂ) / AutomorphicForm.barnesG (x : ℂ) := by
      rw [← Real.ofReal_barnesG (x + 1), ← Real.ofReal_barnesG x, Real.barnesG_add_one hx.ne']
      push_cast at hrec ⊢; field_simp [hGam_ne, hG_ne] at hrec ⊢; linear_combination hrec
    have hratio (y : ℝ) (hy : 0 < y) : invMultGamma 2 (y : ℂ) / AutomorphicForm.barnesG (y : ℂ) =
        ((Real.exp (D.eval (y - 1)) : ℝ) : ℂ) := by
      have hw_ne : invMultGammaWeierstrass 2 ((y : ℂ) - 1) ≠ 0 := by
        rw [ne_eq, invMultGammaWeierstrass_eq_zero_iff (by omega)]; push Not
        exact ne_neg_succ_of_neg_one_lt_re (by simp; linarith)
      rw [invMultGamma_of_pos (by omega), hbarnes_eq y hy, expPolyW, mul_div_mul_right _ _ hw_ne,
        ← Complex.exp_sub, Complex.ofReal_exp]; congr 1
      rw [show ((y : ℂ) - 1) = (((y - 1 : ℝ)) : ℂ) by push_cast; rfl, ← aeval_ofReal D (y - 1)]
      dsimp only [D]; simp only [map_sub, map_neg]; ring
    rw [hratio (x + 1) (by linarith), hratio x hx, add_sub_cancel_right] at hrat
    exact Real.exp_injective (Complex.ofReal_injective hrat)
  have hD_zero : D = 0 := by
    have h10 : D.eval 1 = 0 := (hD_per 1 one_pos).trans (by simp [hD_eval0])
    have h21 : D.eval 2 = 0 := (hD_per 2 (by norm_num)).trans (by norm_num; exact h10)
    have hsum : D = Polynomial.C (D.coeff 1) * Polynomial.X +
        Polynomial.C (D.coeff 2) * Polynomial.X ^ 2 := by
      conv_lhs => rw [Polynomial.as_sum_range' D 3 (by omega)]
      simp [Finset.sum_range_succ, Polynomial.coeff_zero_eq_eval_zero, hD_eval0,
        ← Polynomial.C_mul_X_pow_eq_monomial]
    rw [hsum] at h10 h21; simp at h10 h21
    rw [hsum, show D.coeff 1 = 0 by linarith, show D.coeff 2 = 0 by linarith]; simp
  refine congr_fun ((differentiable_invMultGamma 2).differentiableOn.analyticOnNhd isOpen_univ
    |>.eq_of_frequently_eq (AutomorphicForm.differentiable_barnesG.differentiableOn.analyticOnNhd
      isOpen_univ) (z₀ := (1 : ℂ)) (Filter.frequently_iff.mpr fun {s} hs ↦ ?_)) z
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.mp hs
  refine ⟨((1 + r / 2 : ℝ) : ℂ), hrs ⟨?_, fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith⟩, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, show ((1 + r / 2 : ℝ) : ℂ) - 1 = ((r / 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith
  · rw [invMultGamma_of_pos (by omega), hbarnes_eq _ (by positivity)]; dsimp only [expPolyW]
    rw [show multGammaPoly 2 = -Pstar by dsimp only [D] at hD_zero; linear_combination -hD_zero]

/-- Choi–Srivastava / Weierstrass product formula for `Complex.multGamma n (z + 1)`. -/
theorem multGamma_choi_weierstrass {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ∀ m : ℕ, z ≠ -((m + 1 : ℕ) : ℂ)) :
    multGamma n (z + 1) = Complex.exp ((Polynomial.aeval z (multGammaPoly n) : ℂ)) *
      (invMultGammaWeierstrass n z)⁻¹ := by
  have hw_ne : invMultGammaWeierstrass n z ≠ 0 := by
    rw [ne_eq, invMultGammaWeierstrass_eq_zero_iff hn]; push Not
    exact fun m ↦ by simpa using hz m
  rw [multGamma_def, invMultGamma_of_pos hn, add_sub_cancel_right, eq_mul_inv_iff_mul_eq₀ hw_ne,
    mul_inv, ← Complex.exp_neg, neg_neg, mul_assoc, inv_mul_cancel₀ hw_ne, mul_one]

/-- Convergent reciprocal Weierstrass infinite product `∏' k, (multGammaFactor n k z)⁻¹`. -/
theorem hasProd_multGamma_weierstrass {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ∀ m : ℕ, z ≠ -((m + 1 : ℕ) : ℂ)) :
    HasProd (fun k : ℕ ↦ (multGammaFactor n k z)⁻¹) ((invMultGammaWeierstrass n z)⁻¹) := by
  have hne : invMultGammaWeierstrass n z ≠ 0 := by
    rw [ne_eq, invMultGammaWeierstrass_eq_zero_iff hn]; push Not
    exact fun m ↦ by simpa using hz m
  rw [invMultGammaWeierstrass_def] at hne ⊢
  exact (AutomorphicForm.multipliable_of_locally_summable
    (multGammaFactor_locally_summable n) z).hasProd.inv₀ hne

end Complex

namespace Real

/-! ### Real restriction, positivity, smoothness, and polygamma-type series -/

/-- The real Barnes/Choi–Srivastava multiple gamma function `Γ_n(x)` on `ℝ`. -/
noncomputable def multGamma (n : ℕ) (x : ℝ) : ℝ := (Complex.multGamma n (x : ℂ)).re

/-- Definitional unfolding of `Real.multGamma`. -/
theorem multGamma_def (n : ℕ) (x : ℝ) :
    multGamma n x = (Complex.multGamma n (x : ℂ)).re := by rfl

/-- Complex embedding compatibility: `(Real.multGamma n x : ℂ) = Complex.multGamma n (x : ℂ)`. -/
theorem ofReal_multGamma (n : ℕ) (x : ℝ) :
    (multGamma n x : ℂ) = Complex.multGamma n (x : ℂ) := by
  have hc := Complex.multGamma_conj n (x : ℂ)
  rw [Complex.conj_ofReal] at hc; exact Complex.conj_eq_iff_re.mp hc.symm

private lemma invMultGamma_ofReal_pos {n : ℕ} {x : ℝ} (hx : 0 < x) :
    0 < (Complex.invMultGamma n (x : ℂ)).re ∧
      ((Complex.invMultGamma n (x : ℂ)).re : ℂ) = Complex.invMultGamma n (x : ℂ) := by
  by_cases hn : n = 0
  · subst hn; simp [hx]
  · obtain ⟨wpos, hwreal⟩ :=
      Complex.invMultGammaWeierstrass_ofReal_pos n (x := x - 1) (by linarith)
    rw [show Complex.invMultGamma n (x : ℂ) =
        ((Real.exp (-((Complex.multGammaPoly n).eval (x - 1))) *
          (Complex.invMultGammaWeierstrass n ((x - 1 : ℝ) : ℂ)).re : ℝ) : ℂ) by
      rw [Complex.invMultGamma_of_pos (Nat.pos_of_ne_zero hn),
        show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl, ← hwreal, Complex.aeval_ofReal]
      push_cast; rfl, Complex.ofReal_re]
    exact ⟨mul_pos (Real.exp_pos _) wpos, rfl⟩

/-- Positivity of `Real.multGamma n x` on `(0, ∞)`. -/
theorem multGamma_pos {n : ℕ} {x : ℝ} (hx : 0 < x) : 0 < multGamma n x := by
  obtain ⟨hpos, hreal⟩ := invMultGamma_ofReal_pos (n := n) hx
  rw [multGamma_def, Complex.multGamma_def, ← hreal, ← Complex.ofReal_inv, Complex.ofReal_re]
  exact inv_pos.mpr hpos

/-- At order `1`, `Real.multGamma 1 x = Real.Gamma x`. -/
theorem multGamma_one (x : ℝ) : multGamma 1 x = Real.Gamma x := by
  rw [← Complex.ofReal_inj, ofReal_multGamma,
    Complex.multGamma_one_eq_Gamma, Complex.Gamma_ofReal]

/-- At order `2`, `Real.multGamma 2 x = (Real.barnesG x)⁻¹`. -/
theorem multGamma_two (x : ℝ) : multGamma 2 x = (Real.barnesG x)⁻¹ := by
  rw [← Complex.ofReal_inj, ofReal_multGamma, Complex.multGamma_two_eq_inv_barnesG,
    ← Real.ofReal_barnesG, ← Complex.ofReal_inv]

/-- Normalization `Real.multGamma n 1 = 1`. -/
@[simp, grind =] theorem multGamma_eval_one (n : ℕ) : multGamma n 1 = 1 := by simp [multGamma_def]

/-- Shift functional equation `Γ_{n+1}(x + 1) = Γ_{n+1}(x) / Γ_n(x)` on `(0, ∞)`. -/
theorem multGamma_succ_add_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    multGamma (n + 1) (x + 1) = multGamma (n + 1) x / multGamma n x := by
  rw [← Complex.ofReal_inj, Complex.ofReal_div, ofReal_multGamma, ofReal_multGamma,
    ofReal_multGamma, Complex.ofReal_add, Complex.ofReal_one]
  exact Complex.multGamma_succ_add_one hn (Complex.ne_neg_nat_of_re_pos (by simpa using hx))

/-- Real analyticity (`ContDiffOn ℝ ⊤`) of `Real.multGamma n` on `(0, ∞)`. -/
theorem contDiffOn_multGamma_Ioi (n : ℕ) : ContDiffOn ℝ ⊤ (multGamma n) (Set.Ioi 0) := by
  rw [funext (multGamma_def n)]; intro x hx
  have hne : Complex.invMultGamma n (x : ℂ) ≠ 0 := fun h0 ↦ by
    have hpos := (invMultGamma_ofReal_pos (n := n) hx).1
    rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  exact ((((Complex.differentiable_invMultGamma n).differentiableOn.analyticOnNhd
    isOpen_univ _ (Set.mem_univ _)).inv hne).congr (Eventually.of_forall fun z ↦ by
      rw [Complex.multGamma_def, Pi.inv_apply]) |>.contDiffAt (n := ⊤)).real_of_complex
    |>.contDiffWithinAt

/-- Real analyticity (`ContDiffOn ℝ ⊤`) of `Real.log ∘ Real.multGamma n` on `(0, ∞)`. -/
theorem contDiffOn_log_multGamma_Ioi (n : ℕ) :
    ContDiffOn ℝ ⊤ (fun x ↦ Real.log (multGamma n x)) (Set.Ioi 0) :=
  (contDiffOn_multGamma_Ioi n).log fun _ hx ↦ (multGamma_pos hx).ne'

private lemma iteratedDeriv_real_of_complex {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (k : ℕ) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    iteratedDeriv k (fun u : ℝ ↦ (f (u : ℂ)).re) x = (iteratedDeriv k f (x : ℂ)).re := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hev : iteratedDeriv k (fun u : ℝ ↦ (f (u : ℂ)).re) =ᶠ[𝓝 x]
        fun u : ℝ ↦ (iteratedDeriv k f (u : ℂ)).re := Filter.eventually_of_mem
      ((Complex.continuous_ofReal.isOpen_preimage U hU).mem_nhds hx) fun _ hu ↦ ih hu
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq]
    exact ((Complex.differentiableOn_iteratedDeriv hU hf k).differentiableAt
      (hU.mem_nhds hx)).hasDerivAt.real_of_complex.deriv

/-- Higher-order partial-fraction series for
`iteratedDeriv s (fun y ↦ Real.log (Real.multGamma l y))` for `1 ≤ l`, `l + 1 ≤ s`, `0 < x`. -/
theorem hasSum_iteratedDeriv_log_multGamma {l s : ℕ} (hl : 1 ≤ l) (hs : l + 1 ≤ s) {x : ℝ}
    (hx : 0 < x) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ s * ((s - 1).factorial : ℝ) *
        (Nat.choose (m + l - 1) (l - 1) : ℝ) / (x + (m : ℝ)) ^ s)
      (iteratedDeriv s (fun y ↦ Real.log (multGamma l y)) x) := by
  set r : ℕ := s - 1; have hs_eq : s = r + 1 := by omega
  let F : ℂ → ℂ := Complex.invMultGamma l; let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hxU : (x : ℂ) ∈ U := by simpa [U] using hx
  have hderiv_hev : deriv (fun u : ℝ ↦ Real.log (multGamma l u)) =ᶠ[𝓝 x]
      fun u : ℝ ↦ (-logDeriv F (u : ℂ)).re := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    have hev : (fun u : ℝ ↦ Real.log (multGamma l u)) =ᶠ[𝓝 y]
        fun u : ℝ ↦ -Real.log (F (u : ℂ)).re :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy) fun u hu ↦ by
        dsimp only; rw [multGamma_def, Complex.multGamma_def,
          ← (invMultGamma_ofReal_pos (n := l) hu).2, ← Complex.ofReal_inv, Complex.ofReal_re,
          Real.log_inv]
    obtain ⟨hFpos, hFreal⟩ := invMultGamma_ofReal_pos (n := l) hy
    have hdF_real : ((deriv F (y : ℂ)).re : ℂ) = deriv F (y : ℂ) := by
      simpa only [iteratedDeriv_one] using Complex.iteratedDeriv_ofReal_eq_self isOpen_univ
        (Complex.differentiable_invMultGamma l).differentiableOn
        (fun u _ ↦ Complex.conj_eq_iff_re.mp (by
          rw [← Complex.invMultGamma_conj, Complex.conj_ofReal])) 1 (Set.mem_univ (y : ℂ))
    rw [hev.deriv_eq, (((Complex.differentiable_invMultGamma l
        (y : ℂ)).hasDerivAt).real_of_complex.log hFpos.ne').fun_neg.deriv, Complex.neg_re,
      ← Complex.ofReal_re ((deriv F (y : ℂ)).re / (F (y : ℂ)).re), Complex.ofReal_div,
      hdF_real, hFreal, ← logDeriv_apply]
  have hdiff_neg : DifferentiableOn ℂ (fun w ↦ -logDeriv F w) U := by
    have han := (Complex.differentiable_invMultGamma l).differentiableOn.analyticOnNhd isOpen_univ
    refine DifferentiableOn.neg fun w hw ↦ (((han.deriv w (Set.mem_univ w)).differentiableAt.div
      (han w (Set.mem_univ w)).differentiableAt ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ logDeriv_apply F u)).differentiableWithinAt
    rw [ne_eq, Complex.invMultGamma_eq_zero_iff]; simp only [show l ≠ 0 by omega, ↓reduceIte]
    push Not; exact Complex.ne_neg_nat_of_re_pos hw
  have hlog_eq : iteratedDeriv s (fun y ↦ Real.log (multGamma l y)) x =
      (-(iteratedDeriv r (logDeriv F) (x : ℂ))).re := by
    rw [hs_eq, iteratedDeriv_succ', hderiv_hev.iteratedDeriv_eq,
      iteratedDeriv_real_of_complex hU hdiff_neg r hxU, iteratedDeriv_fun_neg]
  have hw1 : -1 < ((x : ℂ) - 1).re := by simp; linarith
  have hlogDeriv_eval : iteratedDeriv r (logDeriv F) (x : ℂ) =
      iteratedDeriv r (logDeriv (Complex.invMultGammaWeierstrass l)) ((x : ℂ) - 1) := by
    let A : ℂ → ℂ := fun w ↦ -(Polynomial.aeval (w - 1) (Complex.multGammaPoly l).derivative : ℂ)
    have hev : logDeriv F =ᶠ[𝓝 (x : ℂ)] fun w ↦
        A w + logDeriv (Complex.invMultGammaWeierstrass l) (w - 1) :=
      Filter.eventually_of_mem (hU.mem_nhds hxU) fun _ hw ↦
        Complex.logDeriv_invMultGamma_of_re_pos hl hw
    have hP0 : iteratedDeriv r A (x : ℂ) = 0 := by
      simpa only [A, neg_one_mul] using Complex.iteratedDeriv_aeval_sub_eq_zero
        ((Polynomial.natDegree_derivative_le _).trans_lt
          (by have := Complex.multGammaPoly_natDegree_le l; omega)) (-1) 1 (x : ℂ)
    have hcdA : ContDiffAt ℂ r A (x : ℂ) := (((Polynomial.differentiable_aeval _).fun_comp
      (differentiable_fun_id.sub_const 1)).fun_neg.analyticAt (x : ℂ)).contDiffAt
    have hcdB : ContDiffAt ℂ r
        (fun w : ℂ ↦ logDeriv (Complex.invMultGammaWeierstrass l) (w - 1)) (x : ℂ) :=
      ((Complex.analyticAt_logDeriv_invMultGammaWeierstrass hl
        (Complex.ne_neg_succ_of_neg_one_lt_re hw1)).fun_comp (f := fun u : ℂ ↦ u - 1)
        (x := (x : ℂ)) ((differentiable_fun_id.sub_const 1).analyticAt (x : ℂ))).contDiffAt
    rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_add hcdA hcdB, hP0, zero_add, congr_fun
      (iteratedDeriv_comp_sub_const r (logDeriv (Complex.invMultGammaWeierstrass l)) 1) (x : ℂ)]
  rw [hlog_eq, hlogDeriv_eval]
  refine (Complex.hasSum_re (Complex.hasSum_iteratedDeriv_logDeriv_invMultGammaWeierstrass hl
    (by omega : l ≤ r) (Complex.ne_neg_succ_of_neg_one_lt_re hw1)).neg).congr_fun fun m ↦ ?_
  rw [← Complex.ofReal_re (((-1 : ℝ) ^ s * ((s - 1).factorial : ℝ) *
      (Nat.choose (m + l - 1) (l - 1) : ℝ) / (x + (m : ℝ)) ^ s : ℝ))]
  congr 1; rw [show (x : ℂ) - 1 + ((m : ℂ) + 1) = ((x + (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
    show l - 1 + m = m + l - 1 by omega, hs_eq]
  simp only [Nat.add_sub_cancel]; push_cast; rw [pow_succ (-1 : ℂ) r]; ring

end Real
