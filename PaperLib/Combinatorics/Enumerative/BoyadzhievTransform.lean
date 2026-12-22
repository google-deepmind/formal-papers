/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Analysis.Analytic.IteratedFDeriv
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Boyadzhiev's Power-Series Derivative Transformation Formula

This module develops formal algebraic and real/complex analytic forms of Boyadzhiev's
power-series derivative transformation, converting series of the form
$\sum_{k=0}^\infty b_k f(k) x^k$ into series involving Stirling numbers of the second kind
$S_2(n, k)$ and higher derivatives $x^k g^{(k)}(x)$ of $g(x) = \sum_{k=0}^\infty b_k x^k$. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PowerSeries.boyadzhievTransform`: formal power-series polynomial transformation over any
  commutative ring $R$:
  $$\sum_{k=0}^{\infty} ([X^k] g)\, P(k)\, X^k =
    \sum_{n=0}^{\deg P} ([X^n] P) \sum_{k=0}^{n} S_2(n, k)\, X^k\, \partial_X^k g.$$
* `Real.hasSum_iteratedDeriv_of_hasFPowerSeriesOnBall`,
  `Real.hasSum_choose_mul_factorial_of_mem_ball`, `Real.hasSum_iteratedDeriv_of_hasSum`,
  `Real.tsum_choose_mul_of_hasSum`: shifted Taylor-series expansions for higher derivatives of
  real-analytic functions.
* `Real.hasSum_boyadzhievTransform_poly`, `Real.hasSum_boyadzhievTransform`: real-analytic
  Boyadzhiev transformations for polynomials $P \in \mathbb{R}[X]$ and entire functions
  $f : \mathbb{R} \to \mathbb{R}$ under Fubini summability.
* `Complex.hasSum_iteratedDeriv_of_hasFPowerSeriesOnBall`, `Complex.hasSum_iteratedDeriv_of_hasSum`,
  `Complex.hasSum_boyadzhievTransform_poly`, `Complex.hasSum_boyadzhievTransform`: complex-analytic
  shifted Taylor-series expansions and Boyadzhiev transformations.
* `PowerSeries.exists_seriesTransform_witness`: non-vacuity witness on
  $\mathbb{Q}\llbracket X \rrbracket$ and $\mathbb{R}$ via `PowerSeries.exp ℚ` and `Real.exp`.

## References

* K. N. Boyadzhiev, *A series transformation formula and related polynomials*, Int. J. Math. Math.
  Sci. **2005** (2005), no. 23, 3849–3866, `doi:10.1155/ijmms.2005.3849`.
* K. N. Boyadzhiev, *Exponential Polynomials, Stirling Numbers, and Evaluation of Some Gamma
  Integrals*, Abstr. Appl. Anal. **2009** (2009), Art. ID 168672, `doi:10.1155/2009/168672`.
* K. N. Boyadzhiev, *Series transformation formulas of Euler type, Hadamard product of series, and
  harmonic number identities*, Indian J. Pure Appl. Math. **42** (2011), no. 5, 371–386,
  `doi:10.1007/s13226-011-0024-6`.
* K. N. Boyadzhiev, *Notes on the Binomial Transform*, World Scientific, 2017,
  `doi:10.1142/10848`.
* J. Quaintance and H. W. Gould, *Combinatorial Identities for Stirling Numbers*, World Scientific,
  2015, `doi:10.1142/9821`.
* Lahcen Oussi, *New type degenerate Simsek numbers and related aspects*, arXiv:2508.11720
  (2025) (source licensed under CC BY 4.0).

## Tags

Boyadzhiev transformation, Stirling numbers of the second kind, power series, iterated derivatives,
Taylor series
-/

public section

open Finset
open scoped ENNReal NNReal Topology

/-! ### 1. Formal power-series identities over commutative rings -/

private lemma natCast_pow_eq_sum_stirlingSecond_descPochhammer
    (S : Type*) [CommRing S] (n r : ℕ) :
    (r : S) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (n.stirlingSecond k : S) * (descPochhammer S k).eval (r : S) := by
  have h := congrArg (Polynomial.eval (r : S)) (X_pow_eq_sum_stirlingSecond_descPochhammer S n)
  simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_smul, smul_eq_mul] using h

private lemma natCast_pow_eq_sum_stirlingSecond_choose_factorial
    (S : Type*) [CommRing S] (n r : ℕ) :
    (r : S) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (n.stirlingSecond k : S) * (r.choose k : S) * (k.factorial : S) := by
  rw [natCast_pow_eq_sum_stirlingSecond_descPochhammer S n r]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

namespace PowerSeries

/-- Boyadzhiev's formal power-series polynomial transformation over any commutative ring $R$. -/
theorem boyadzhievTransform {R : Type*} [CommRing R]
    (g : R⟦X⟧) (P : Polynomial R) :
    PowerSeries.mk (fun k ↦ PowerSeries.coeff k g * P.eval (k : R)) =
      ∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n •
        ∑ k ∈ Finset.range (n + 1),
          (n.stirlingSecond k : R) •
            (PowerSeries.X ^ k * (PowerSeries.derivative (R := R))^[k] g) := by
  ext r
  rw [PowerSeries.coeff_mk]
  simp only [map_sum, LinearMap.map_smul_of_tower, PowerSeries.coeff_X_pow_mul_iterate_derivative,
    ← descPochhammer_eval_eq_descFactorial, smul_eq_mul]
  rw [Polynomial.eval_eq_sum_range]
  simp_rw [natCast_pow_eq_sum_stirlingSecond_descPochhammer R _ r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end PowerSeries

/-! ### 2. Analytic Taylor helpers and Boyadzhiev transformations over R and C -/

section RCLikeHelpers

private lemma iteratedDeriv_eq_factorial_mul_coeff {𝕜 : Type*} [RCLike 𝕜]
    {g : 𝕜 → 𝕜} {q : FormalMultilinearSeries 𝕜 𝕜 𝕜} {y : 𝕜} {s : ℝ≥0∞}
    (hq : HasFPowerSeriesOnBall g q y s) (n : ℕ) :
    iteratedDeriv n g y = (n.factorial : 𝕜) * q.coeff n := by
  rw [iteratedDeriv_eq_iteratedFDeriv, hq.iteratedFDeriv_eq_sum_of_completeSpace]
  change ∑ _ : Equiv.Perm (Fin n), q.coeff n = (n.factorial : 𝕜) * q.coeff n
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma changeOriginSeries_apply_ones {𝕜 : Type*} [RCLike 𝕜]
    (p : FormalMultilinearSeries 𝕜 𝕜 𝕜) (x : 𝕜) (k m : ℕ) :
    p.changeOriginSeries k m (fun _ ↦ x) (fun _ ↦ 1) =
      ((m + k).choose k : 𝕜) * p.coeff (m + k) * x ^ m := by
  simp only [FormalMultilinearSeries.changeOriginSeries, sum_apply,
    FormalMultilinearSeries.changeOriginSeriesTerm_apply]
  have hterm :
      ∀ s : { s : Finset (Fin (k + m)) // s.card = m },
        p (k + m) (s.val.piecewise (fun _ ↦ x) (fun _ ↦ 1)) = x ^ m * p.coeff (k + m) := by
    intro s
    have hvec : s.val.piecewise (fun _ ↦ x) (fun _ ↦ 1) =
        fun i ↦ s.val.piecewise (fun _ ↦ x) (fun _ ↦ 1) i • (1 : 𝕜) := by ext i; simp
    rw [hvec, (p (k + m)).map_smul_univ, Finset.prod_piecewise]
    simp [s.property, smul_eq_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_finset_len,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show (k + m).choose m = (m + k).choose k by rw [add_comm k m, Nat.choose_symm_add],
    add_comm k m]
  ring

private lemma hasSum_iteratedDeriv_of_hasFPowerSeriesOnBall_rclike {𝕜 : Type*} [RCLike 𝕜]
    {g : 𝕜 → 𝕜} {p : FormalMultilinearSeries 𝕜 𝕜 𝕜} {r : ℝ≥0∞} {x : 𝕜}
    (hg : HasFPowerSeriesOnBall g p 0 r) (hx : x ∈ Metric.eball 0 r) (k : ℕ) :
    HasSum (fun m : ℕ ↦ (iteratedDeriv (m + k) g 0 / ((m + k).factorial : 𝕜)) *
      ((m + k).choose k : 𝕜) * (k.factorial : 𝕜) * x ^ m) (iteratedDeriv k g x) := by
  have hx_nn : (‖x‖₊ : ℝ≥0∞) < r := by
    simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hx
  have hx_rad : x ∈ Metric.eball 0 (p.changeOriginSeries k).radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact hx_nn.trans_le (hg.r_le.trans (p.le_changeOriginSeries_radius k))
  have hchg : HasFPowerSeriesOnBall g (p.changeOrigin x) x (r - ‖x‖₊) := by
    simpa only [zero_add] using hg.changeOrigin hx_nn
  have hsum_k :
      HasSum (fun m : ℕ ↦ (k.factorial : 𝕜) * p.changeOriginSeries k m (fun _ ↦ x) (fun _ ↦ 1))
        (iteratedDeriv k g x) := by
    rw [iteratedDeriv_eq_factorial_mul_coeff hchg k]
    exact (hasSum_apply
      ((p.changeOriginSeries k).hasSum hx_rad) (fun _ ↦ 1)).mul_left (k.factorial : 𝕜)
  refine hsum_k.congr_fun fun m ↦ ?_
  rw [changeOriginSeries_apply_ones, iteratedDeriv_eq_factorial_mul_coeff hg (m + k),
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k)))]
  ring

private lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum {𝕜 : Type*} [RCLike 𝕜]
    {b : ℕ → 𝕜} {g : 𝕜 → 𝕜} {r : ℝ}
    (hg : ∀ y : 𝕜, ‖y‖ < r → HasSum (fun m : ℕ ↦ b m * y ^ m) (g y)) (hr : 0 < r) :
    HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars 𝕜 b) 0 (ENNReal.ofReal r) where
  r_pos := ENNReal.ofReal_pos.mpr hr
  hasSum {y} hy := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff hr] at hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using hg y hy
  r_le := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r' hr'0 hr' ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr] at hr'
    have hr'0' : (0 : ℝ) < (r' : ℝ) := NNReal.coe_pos.mpr hr'0
    have hy_norm : ‖((((r' : ℝ) + r) / 2 : ℝ) : 𝕜)‖ = ((r' : ℝ) + r) / 2 := by
      rw [RCLike.norm_ofReal, abs_of_pos (by linarith)]
    have hlim : Filter.Tendsto (fun m : ℕ ↦ ‖b m * ((((r' : ℝ) + r) / 2 : ℝ) : 𝕜) ^ m‖)
        Filter.atTop (𝓝 0) :=
      tendsto_norm_zero.comp (hg _ (by rw [hy_norm]; linarith)).summable.tendsto_atTop_zero
    refine (FormalMultilinearSeries.ofScalars 𝕜 b).le_radius_of_tendsto
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun m ↦ by positivity) fun m ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, hy_norm]
    gcongr
    linarith

private lemma hasSum_iteratedDeriv_of_hasSum_rclike {𝕜 : Type*} [RCLike 𝕜]
    {b : ℕ → 𝕜} {g : 𝕜 → 𝕜} {r : ℝ} {x : 𝕜}
    (hg : ∀ y : 𝕜, ‖y‖ < r → HasSum (fun m : ℕ ↦ b m * y ^ m) (g y)) (hx : ‖x‖ < r) (k : ℕ) :
    HasSum (fun m : ℕ ↦ b (m + k) * ((m + k).choose k : 𝕜) * (k.factorial : 𝕜) * x ^ m)
      (iteratedDeriv k g x) := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg x) hx
  have hp := hasFPowerSeriesOnBall_ofScalars_of_hasSum hg hr
  have hx_eb : x ∈ Metric.eball 0 (ENNReal.ofReal r) := by
    simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm,
      ENNReal.ofReal_lt_ofReal_iff hr] using hx
  refine (hasSum_iteratedDeriv_of_hasFPowerSeriesOnBall_rclike hp hx_eb k).congr_fun fun m ↦ ?_
  have hderiv : iteratedDeriv (m + k) g 0 = ((m + k).factorial : 𝕜) * b (m + k) := by
    simpa [FormalMultilinearSeries.coeff_ofScalars] using
      iteratedDeriv_eq_factorial_mul_coeff hp (m + k)
  rw [hderiv, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k)))]

private lemma hasSum_shifted_binomial_rclike {𝕜 : Type*} [RCLike 𝕜]
    {b : ℕ → 𝕜} {g : 𝕜 → 𝕜} {x : 𝕜}
    (hg : ∀ k : ℕ, HasSum (fun m : ℕ ↦
      b (m + k) * ((m + k).choose k : 𝕜) * (k.factorial : 𝕜) * x ^ m) (iteratedDeriv k g x))
    (k : ℕ) :
    HasSum (fun r : ℕ ↦ b r * (r.choose k : 𝕜) * (k.factorial : 𝕜) * x ^ r)
      (iteratedDeriv k g x * x ^ k) := by
  let u : ℕ → 𝕜 := fun r ↦ b r * (r.choose k : 𝕜) * (k.factorial : 𝕜) * x ^ r
  change HasSum u (iteratedDeriv k g x * x ^ k)
  rw [← hasSum_nat_add_iff' k,
    Finset.sum_eq_zero (fun i hi ↦ by simp [u, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]),
    sub_zero]
  refine (hg k).mul_right (x ^ k) |>.congr_fun fun m ↦ ?_
  simp only [u, pow_add]
  ring

private lemma hasSum_boyadzhievTransform_poly_rclike {𝕜 : Type*} [RCLike 𝕜]
    {b : ℕ → 𝕜} {g : 𝕜 → 𝕜} {x : 𝕜}
    (hg : ∀ k : ℕ, HasSum (fun m : ℕ ↦
      b (m + k) * ((m + k).choose k : 𝕜) * (k.factorial : 𝕜) * x ^ m) (iteratedDeriv k g x))
    (P : Polynomial 𝕜) :
    HasSum (fun k : ℕ ↦ b k * P.eval (k : 𝕜) * x ^ k)
      (∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n *
        ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : 𝕜) * iteratedDeriv k g x * x ^ k) := by
  have hinner : ∀ n : ℕ, HasSum (fun r : ℕ ↦ P.coeff n * ∑ k ∈ Finset.range (n + 1),
      (n.stirlingSecond k : 𝕜) * (b r * (r.choose k : 𝕜) * (k.factorial : 𝕜) * x ^ r))
      (P.coeff n * ∑ k ∈ Finset.range (n + 1),
        (n.stirlingSecond k : 𝕜) * iteratedDeriv k g x * x ^ k) :=
    fun n ↦ (hasSum_sum fun k _ ↦ by
      simpa [mul_assoc] using
        (hasSum_shifted_binomial_rclike hg k).mul_left (n.stirlingSecond k : 𝕜)).mul_left
      (P.coeff n)
  refine (hasSum_sum fun n (_ : n ∈ Finset.range (P.natDegree + 1)) ↦ hinner n).congr_fun
    fun r ↦ ?_
  rw [Polynomial.eval_eq_sum_range]
  simp_rw [natCast_pow_eq_sum_stirlingSecond_choose_factorial 𝕜 _ r,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private def boyadzhievIndexEquiv :
    ((n : ℕ) × Fin (n + 1) × ℕ) ≃ ((r : ℕ) × (n : ℕ) × Fin (min n r + 1)) where
  toFun p :=
    ⟨p.2.2 + p.2.1, p.1,
      ⟨p.2.1, Nat.lt_succ_of_le (le_min (Nat.lt_succ_iff.mp p.2.1.isLt) (Nat.le_add_left _ _))⟩⟩
  invFun q :=
    ⟨q.2.1,
      ⟨q.2.2, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp q.2.2.isLt) (min_le_left _ _))⟩,
      q.1 - q.2.2⟩
  left_inv := by
    rintro ⟨n, ⟨k, hkn⟩, m⟩
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext rfl) (Nat.add_sub_cancel m k)))
  right_inv := by
    rintro ⟨r, n, ⟨k, hk⟩⟩
    obtain ⟨m, hm⟩ : ∃ m, r - k = m := ⟨r - k, rfl⟩
    have hr : m + k = r :=
      hm ▸ Nat.sub_add_cancel (le_trans (Nat.lt_succ_iff.mp hk) (min_le_right n r))
    dsimp only
    rw [hm]
    refine Sigma.ext hr ?_
    revert hk; rw [← hr]; intro hk; rfl

private lemma sum_min_eq_sum_stirlingSecond_choose_factorial
    (𝕜 : Type*) [CommRing 𝕜] (n r : ℕ) :
    (∑ k : Fin (min n r + 1),
        (n.stirlingSecond k : 𝕜) * (r.choose k : 𝕜) * ((k : ℕ).factorial : 𝕜)) =
      (r : 𝕜) ^ n := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ (n.stirlingSecond k : 𝕜) * (r.choose k : 𝕜) * (k.factorial : 𝕜)),
    natCast_pow_eq_sum_stirlingSecond_choose_factorial 𝕜 n r]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left n r))) ?_
  intro k hk hkn
  simp only [Finset.mem_range, not_lt] at hk hkn
  simp [Nat.choose_eq_zero_of_lt (by omega : r < k)]

private lemma hasSum_boyadzhievTransform_rclike {𝕜 : Type*} [RCLike 𝕜]
    {b : ℕ → 𝕜} {g f : 𝕜 → 𝕜} {x : 𝕜}
    (hg : ∀ k : ℕ, HasSum (fun m : ℕ ↦
      b (m + k) * ((m + k).choose k : 𝕜) * (k.factorial : 𝕜) * x ^ m) (iteratedDeriv k g x))
    (hf : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ (iteratedDeriv n f 0 / (n.factorial : 𝕜)) * (k : 𝕜) ^ n) (f k))
    (hsumm : Summable (fun p : (n : ℕ) × Fin (n + 1) × ℕ ↦
      ‖iteratedDeriv p.1 f 0 / (p.1.factorial : 𝕜)‖ * (p.1.stirlingSecond p.2.1 : ℝ) *
        ‖b (p.2.2 + p.2.1)‖ * ((p.2.2 + p.2.1).choose p.2.1 : ℝ) *
        ((p.2.1 : ℕ).factorial : ℝ) * ‖x‖ ^ (p.2.2 + p.2.1))) :
    HasSum (fun k : ℕ ↦ b k * f k * x ^ k)
      (∑' n : ℕ, (iteratedDeriv n f 0 / (n.factorial : 𝕜)) *
        ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : 𝕜) * iteratedDeriv k g x * x ^ k) := by
  -- Step 1: Establish absolute summability of the triple series `F(n, k, m)`.
  let F : (n : ℕ) × Fin (n + 1) × ℕ → 𝕜 := fun p ↦
    (iteratedDeriv p.1 f 0 / (p.1.factorial : 𝕜)) * (p.1.stirlingSecond p.2.1 : 𝕜) *
      b (p.2.2 + p.2.1) * ((p.2.2 + p.2.1).choose p.2.1 : 𝕜) * ((p.2.1 : ℕ).factorial : 𝕜) *
      x ^ (p.2.2 + p.2.1)
  have hF : Summable F := Summable.of_norm_bounded hsumm fun p ↦ by
    simp only [F, norm_mul, norm_pow, RCLike.norm_natCast]; exact le_rfl
  -- Step 2: Sum fiberwise over `n` to obtain the Stirling-derivative expansion.
  have hsum_n := hF.hasSum.sigma fun n ↦ (hF.sigma_factor n).hasSum
  have hval_n : ∀ n : ℕ, (∑' q : Fin (n + 1) × ℕ, F ⟨n, q⟩) =
      (iteratedDeriv n f 0 / (n.factorial : 𝕜)) *
        ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : 𝕜) * iteratedDeriv k g x * x ^ k := by
    intro n
    have hfk : ∀ k : Fin (n + 1), HasSum (fun m : ℕ ↦ F ⟨n, k, m⟩)
        ((iteratedDeriv n f 0 / (n.factorial : 𝕜)) * (n.stirlingSecond k : 𝕜) *
          iteratedDeriv k g x * x ^ (k : ℕ)) := fun k ↦
      (((hg k).mul_left
        ((iteratedDeriv n f 0 / (n.factorial : 𝕜)) * (n.stirlingSecond k : 𝕜))).mul_right
        (x ^ (k : ℕ))).congr_fun fun m ↦ by simp only [F, pow_add]; ring
    rw [← (HasSum.prod_fiberwise (hF.sigma_factor n).hasSum hfk).tsum_eq, tsum_fintype,
      Fin.sum_univ_eq_sum_range (fun k ↦ (iteratedDeriv n f 0 / (n.factorial : 𝕜)) *
        (n.stirlingSecond k : 𝕜) * iteratedDeriv k g x * x ^ k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  -- Step 3: Re-index by `r = m + k` and evaluate the `(n, k)` fiber to recover `b r * f r * x ^ r`.
  have hFr : Summable (F ∘ boyadzhievIndexEquiv.symm) :=
    boyadzhievIndexEquiv.symm.summable_iff.mpr hF
  have hsum_r := (boyadzhievIndexEquiv.symm.hasSum_iff.mpr hF.hasSum).sigma fun r ↦
    (hFr.sigma_factor r).hasSum
  have hval_r : ∀ r : ℕ, b r * f r * x ^ r =
      ∑' q : (n : ℕ) × Fin (min n r + 1), (F ∘ boyadzhievIndexEquiv.symm) ⟨r, q⟩ := by
    intro r
    have hFr_r := hFr.sigma_factor r
    have hsum_rn := hFr_r.hasSum.sigma fun n ↦ (hFr_r.sigma_factor n).hasSum
    have hterm_rn : ∀ n : ℕ,
        b r * ((iteratedDeriv n f 0 / (n.factorial : 𝕜)) * (r : 𝕜) ^ n) * x ^ r =
          ∑' k : Fin (min n r + 1), (F ∘ boyadzhievIndexEquiv.symm) ⟨r, n, k⟩ := by
      intro n
      rw [tsum_fintype, ← sum_min_eq_sum_stirlingSecond_choose_factorial 𝕜 n r]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkr : (k : ℕ) ≤ r := le_trans (Nat.lt_succ_iff.mp k.isLt) (min_le_right n r)
      simp only [Function.comp_apply, boyadzhievIndexEquiv, Equiv.coe_fn_symm_mk, F]
      rw [Nat.sub_add_cancel hkr]; ring
    exact (((hf r).mul_left (b r)).mul_right (x ^ r)).unique (hsum_rn.congr_fun hterm_rn)
  rw [← hsum_n.tsum_eq, tsum_congr hval_n] at hsum_r
  exact hsum_r.congr_fun hval_r

end RCLikeHelpers

namespace Real

/-- Shifted Taylor-series expansion of `iteratedDeriv k g x` on `Metric.eball 0 r`. -/
theorem hasSum_iteratedDeriv_of_hasFPowerSeriesOnBall
    {g : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞} {x : ℝ}
    (hg : HasFPowerSeriesOnBall g p 0 r) (hx : x ∈ Metric.eball 0 r) (k : ℕ) :
    HasSum (fun m : ℕ ↦ (iteratedDeriv (m + k) g 0 / ((m + k).factorial : ℝ)) *
      ((m + k).choose k : ℝ) * (k.factorial : ℝ) * x ^ m) (iteratedDeriv k g x) :=
  hasSum_iteratedDeriv_of_hasFPowerSeriesOnBall_rclike hg hx k

/-- Shifted Taylor-series expansion of `iteratedDeriv k g x` on `|x| < r`. -/
theorem hasSum_choose_mul_factorial_of_mem_ball
    {g : ℝ → ℝ} {p : FormalMultilinearSeries ℝ ℝ ℝ} {r x : ℝ}
    (hg : HasFPowerSeriesOnBall g p 0 (ENNReal.ofReal r)) (hx : |x| < r) (k : ℕ) :
    HasSum (fun m : ℕ ↦ (iteratedDeriv (m + k) g 0 / ((m + k).factorial : ℝ)) *
      ((m + k).choose k : ℝ) * (k.factorial : ℝ) * x ^ m) (iteratedDeriv k g x) :=
  hasSum_iteratedDeriv_of_hasFPowerSeriesOnBall hg
    (by simpa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (abs_nonneg x) hx)] using hx) k

/-- Shifted Taylor-series expansion of `iteratedDeriv k g x` from $\sum b_m y^m = g(y)$. -/
theorem hasSum_iteratedDeriv_of_hasSum {b : ℕ → ℝ} {g : ℝ → ℝ} {r x : ℝ}
    (hg : ∀ y : ℝ, |y| < r → HasSum (fun m : ℕ ↦ b m * y ^ m) (g y)) (hx : |x| < r) (k : ℕ) :
    HasSum (fun m : ℕ ↦ b (m + k) * ((m + k).choose k : ℝ) * (k.factorial : ℝ) * x ^ m)
      (iteratedDeriv k g x) :=
  hasSum_iteratedDeriv_of_hasSum_rclike (𝕜 := ℝ) (fun y hy ↦ hg y (by simpa using hy))
    (by simpa using hx) k

/-- `tsum` identity
`iteratedDeriv k g x / k! = ∑' m, ((m + k).choose k : ℝ) * b (m + k) * x ^ m`. -/
theorem tsum_choose_mul_of_hasSum {b : ℕ → ℝ} {g : ℝ → ℝ} {r x : ℝ}
    (hg : ∀ y : ℝ, |y| < r → HasSum (fun m : ℕ ↦ b m * y ^ m) (g y)) (hx : |x| < r) (k : ℕ) :
    iteratedDeriv k g x / (k.factorial : ℝ) =
      ∑' m : ℕ, ((m + k).choose k : ℝ) * b (m + k) * x ^ m := by
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  refine ((hasSum_iteratedDeriv_of_hasSum hg hx k).div_const (k.factorial : ℝ)).congr_fun
    (fun m ↦ ?_) |>.tsum_eq.symm
  field_simp [hk]

/-- Real-analytic Boyadzhiev power-series transformation for polynomials $P \in \mathbb{R}[X]$. -/
theorem hasSum_boyadzhievTransform_poly {b : ℕ → ℝ} {g : ℝ → ℝ} {x : ℝ}
    (hg : ∀ k : ℕ, HasSum (fun m : ℕ ↦
      b (m + k) * ((m + k).choose k : ℝ) * (k.factorial : ℝ) * x ^ m) (iteratedDeriv k g x))
    (P : Polynomial ℝ) :
    HasSum (fun k : ℕ ↦ b k * P.eval (k : ℝ) * x ^ k)
      (∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n *
        ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℝ) * iteratedDeriv k g x * x ^ k) :=
  hasSum_boyadzhievTransform_poly_rclike hg P

/-- Real-analytic Boyadzhiev power-series transformation for entire functions
$f : \mathbb{R} \to \mathbb{R}$. -/
theorem hasSum_boyadzhievTransform {b : ℕ → ℝ} {g f : ℝ → ℝ} {x : ℝ}
    (hg : ∀ k : ℕ, HasSum (fun m : ℕ ↦
      b (m + k) * ((m + k).choose k : ℝ) * (k.factorial : ℝ) * x ^ m) (iteratedDeriv k g x))
    (hf : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ (iteratedDeriv n f 0 / (n.factorial : ℝ)) * (k : ℝ) ^ n) (f k))
    (hsumm : Summable (fun p : (n : ℕ) × Fin (n + 1) × ℕ ↦
      |iteratedDeriv p.1 f 0 / (p.1.factorial : ℝ)| * (p.1.stirlingSecond p.2.1 : ℝ) *
        |b (p.2.2 + p.2.1)| * ((p.2.2 + p.2.1).choose p.2.1 : ℝ) *
        ((p.2.1 : ℕ).factorial : ℝ) * |x| ^ (p.2.2 + p.2.1))) :
    HasSum (fun k : ℕ ↦ b k * f k * x ^ k)
      (∑' n : ℕ, (iteratedDeriv n f 0 / (n.factorial : ℝ)) *
        ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℝ) * iteratedDeriv k g x * x ^ k) := by
  refine hasSum_boyadzhievTransform_rclike hg hf ?_
  simpa only [Real.norm_eq_abs] using hsumm

end Real

namespace Complex

/-- Complex-analytic shifted Taylor-series expansion of `iteratedDeriv k g z` on
`Metric.eball 0 r`. -/
theorem hasSum_iteratedDeriv_of_hasFPowerSeriesOnBall
    {g : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ℝ≥0∞} {z : ℂ}
    (hg : HasFPowerSeriesOnBall g p 0 r) (hz : z ∈ Metric.eball 0 r) (k : ℕ) :
    HasSum (fun m : ℕ ↦ (iteratedDeriv (m + k) g 0 / ((m + k).factorial : ℂ)) *
      ((m + k).choose k : ℂ) * (k.factorial : ℂ) * z ^ m) (iteratedDeriv k g z) :=
  hasSum_iteratedDeriv_of_hasFPowerSeriesOnBall_rclike hg hz k

/-- Complex-analytic shifted Taylor-series expansion of `iteratedDeriv k g z` from
$\sum b_m w^m = g(w)$. -/
theorem hasSum_iteratedDeriv_of_hasSum {b : ℕ → ℂ} {g : ℂ → ℂ} {r : ℝ} {z : ℂ}
    (hg : ∀ w : ℂ, ‖w‖ < r → HasSum (fun m : ℕ ↦ b m * w ^ m) (g w)) (hz : ‖z‖ < r) (k : ℕ) :
    HasSum (fun m : ℕ ↦ b (m + k) * ((m + k).choose k : ℂ) * (k.factorial : ℂ) * z ^ m)
      (iteratedDeriv k g z) :=
  hasSum_iteratedDeriv_of_hasSum_rclike hg hz k

/-- Complex-analytic Boyadzhiev power-series transformation for polynomials
$P \in \mathbb{C}[X]$. -/
theorem hasSum_boyadzhievTransform_poly {b : ℕ → ℂ} {g : ℂ → ℂ} {z : ℂ}
    (hg : ∀ k : ℕ, HasSum (fun m : ℕ ↦
      b (m + k) * ((m + k).choose k : ℂ) * (k.factorial : ℂ) * z ^ m) (iteratedDeriv k g z))
    (P : Polynomial ℂ) :
    HasSum (fun k : ℕ ↦ b k * P.eval (k : ℂ) * z ^ k)
      (∑ n ∈ Finset.range (P.natDegree + 1), P.coeff n *
        ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℂ) * iteratedDeriv k g z * z ^ k) :=
  hasSum_boyadzhievTransform_poly_rclike hg P

/-- Complex-analytic Boyadzhiev power-series transformation for entire functions
$f : \mathbb{C} \to \mathbb{C}$. -/
theorem hasSum_boyadzhievTransform {b : ℕ → ℂ} {g f : ℂ → ℂ} {z : ℂ}
    (hg : ∀ k : ℕ, HasSum (fun m : ℕ ↦
      b (m + k) * ((m + k).choose k : ℂ) * (k.factorial : ℂ) * z ^ m) (iteratedDeriv k g z))
    (hf : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ (iteratedDeriv n f 0 / (n.factorial : ℂ)) * (k : ℂ) ^ n) (f k))
    (hsumm : Summable (fun p : (n : ℕ) × Fin (n + 1) × ℕ ↦
      ‖iteratedDeriv p.1 f 0 / (p.1.factorial : ℂ)‖ * (p.1.stirlingSecond p.2.1 : ℝ) *
        ‖b (p.2.2 + p.2.1)‖ * ((p.2.2 + p.2.1).choose p.2.1 : ℝ) *
        ((p.2.1 : ℕ).factorial : ℝ) * ‖z‖ ^ (p.2.2 + p.2.1))) :
    HasSum (fun k : ℕ ↦ b k * f k * z ^ k)
      (∑' n : ℕ, (iteratedDeriv n f 0 / (n.factorial : ℂ)) *
        ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℂ) * iteratedDeriv k g z * z ^ k) :=
  hasSum_boyadzhievTransform_rclike hg hf hsumm

end Complex

/-! ### 3. Non-vacuity witness on Q[[X]] and R -/

private lemma iteratedDeriv_real_exp (n : ℕ) : iteratedDeriv n Real.exp = Real.exp := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]

private lemma summable_witness_stirling :
    Summable (fun kd : ℕ × ℕ ↦
      ((kd.2 + kd.1).stirlingSecond kd.1 : ℝ) / ((kd.2 + kd.1).factorial : ℝ)) := by
  have hfull : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ (n.stirlingSecond k : ℝ) / (n.factorial : ℝ))
        ((Real.exp 1 - 1) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    simpa only [one_pow, mul_one] using Real.hasSum_stirlingSecond_div_factorial k 1
  have hnn : ∀ kd : ℕ × ℕ,
      0 ≤ ((kd.2 + kd.1).stirlingSecond kd.1 : ℝ) / ((kd.2 + kd.1).factorial : ℝ) :=
    fun kd ↦ by positivity
  have htsum_nn : ∀ k : ℕ,
      0 ≤ ∑' d : ℕ, ((d + k).stirlingSecond k : ℝ) / ((d + k).factorial : ℝ) :=
    fun k ↦ tsum_nonneg fun d ↦ by positivity
  refine (summable_prod_of_nonneg hnn).mpr
    ⟨fun k ↦ (summable_nat_add_iff k).mpr (hfull k).summable,
    Summable.of_nonneg_of_le htsum_nn (fun k ↦ ?_)
      (Real.summable_pow_div_factorial (Real.exp 1 - 1))⟩
  rw [((hasSum_nat_add_iff' k).mpr (hfull k)).tsum_eq]
  exact sub_le_self _ (Finset.sum_nonneg fun i _ ↦ by positivity)

namespace PowerSeries

/-- Non-vacuity witness on $\mathbb{Q}\llbracket X \rrbracket$ and $\mathbb{R}$: exhibits
`PowerSeries.boyadzhievTransform` on `PowerSeries.exp ℚ` and `Polynomial.X ^ 2`,
`Real.hasSum_boyadzhievTransform_poly` summing $\sum_{k=0}^{\infty} \frac{k^2}{k!} = 2 e$,
and joint satisfaction of all hypotheses of `Real.hasSum_boyadzhievTransform` on `Real.exp`. -/
theorem exists_seriesTransform_witness :
    Nontrivial (PowerSeries ℚ) ∧ Nontrivial ℝ ∧
      PowerSeries.coeff 3
        (∑ n ∈ Finset.range ((Polynomial.X ^ 2 : Polynomial ℚ).natDegree + 1),
          (Polynomial.X ^ 2 : Polynomial ℚ).coeff n •
            ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℚ) •
              (PowerSeries.X ^ k *
                (PowerSeries.derivative (R := ℚ))^[k] (PowerSeries.exp ℚ))) = 3 / 2 ∧
      HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (k : ℝ) ^ 2 * (1 : ℝ) ^ k) (2 * Real.exp 1) ∧
      HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * Real.exp k * (1 : ℝ) ^ k)
        (∑' n : ℕ, (iteratedDeriv n Real.exp 0 / (n.factorial : ℝ)) *
          ∑ k ∈ Finset.range (n + 1),
            (n.stirlingSecond k : ℝ) * iteratedDeriv k Real.exp 1 * (1 : ℝ) ^ k) := by
  have hg : ∀ k : ℕ, HasSum (fun m : ℕ ↦
      ((m + k).factorial : ℝ)⁻¹ * ((m + k).choose k : ℝ) * (k.factorial : ℝ) * (1 : ℝ) ^ m)
      (iteratedDeriv k Real.exp 1) :=
    Real.hasSum_iteratedDeriv_of_hasSum (b := fun m : ℕ ↦ (m.factorial : ℝ)⁻¹)
      (fun y _ ↦ by
        rw [Real.exp_eq_exp_ℝ]
        simpa [div_eq_inv_mul, mul_comm] using NormedSpace.expSeries_div_hasSum_exp y)
      (by norm_num : |(1 : ℝ)| < 2)
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
  · -- Step 1: Verify the formal `ℚ⟦X⟧` identity at `[X^3]` for `PowerSeries.exp ℚ` and `X ^ 2`.
    rw [← PowerSeries.boyadzhievTransform (PowerSeries.exp ℚ) (Polynomial.X ^ 2),
      PowerSeries.coeff_mk, PowerSeries.coeff_exp]
    norm_num [Nat.factorial]
  · -- Step 2: Evaluate the real-analytic polynomial transform at `P = X ^ 2` and `x = 1`.
    have hrhs :
        (∑ n ∈ Finset.range ((Polynomial.X ^ 2 : Polynomial ℝ).natDegree + 1),
            (Polynomial.X ^ 2 : Polynomial ℝ).coeff n *
              ∑ k ∈ Finset.range (n + 1),
                (n.stirlingSecond k : ℝ) * iteratedDeriv k Real.exp 1 * (1 : ℝ) ^ k) =
          2 * Real.exp 1 := by
      rw [Polynomial.natDegree_X_pow 2, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, zero_mul,
        OfNat.one_ne_ofNat, one_mul, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Nat.stirlingSecond_self, Nat.stirlingSecond_succ_zero, Nat.cast_zero,
        Nat.cast_one, iteratedDeriv_real_exp, one_pow, mul_one]
      rw [show Nat.stirlingSecond 2 1 = 1 from rfl]; push_cast; ring
    have hpoly := Real.hasSum_boyadzhievTransform_poly
      (b := fun m : ℕ ↦ (m.factorial : ℝ)⁻¹) (x := (1 : ℝ)) hg (Polynomial.X ^ 2)
    rw [hrhs] at hpoly
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hpoly
  · -- Step 3: Verify the Fubini summability hypothesis and apply `Real.hasSum_boyadzhievTransform`.
    have hf : ∀ k : ℕ,
        HasSum (fun n : ℕ ↦ (iteratedDeriv n Real.exp 0 / (n.factorial : ℝ)) * (k : ℝ) ^ n)
          (Real.exp k) := fun k ↦ by
      have h := NormedSpace.expSeries_div_hasSum_exp (k : ℝ)
      rw [← Real.exp_eq_exp_ℝ] at h
      exact h.congr_fun fun n ↦ by simp [iteratedDeriv_real_exp, div_eq_inv_mul, mul_comm]
    refine Real.hasSum_boyadzhievTransform (b := fun m : ℕ ↦ (m.factorial : ℝ)⁻¹)
      (x := (1 : ℝ)) hg hf ?_
    let φ : ((n : ℕ) × Fin (n + 1) × ℕ) → (ℕ × ℕ) × ℕ :=
      fun p ↦ ((p.2.1, p.1 - p.2.1), p.2.2)
    have hφ : Function.Injective φ := by
      rintro ⟨n₁, ⟨k₁, hk₁⟩, m₁⟩ ⟨n₂, ⟨k₂, hk₂⟩, m₂⟩ h
      simp only [φ, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, hd⟩, rfl⟩
      have hn : n₁ = n₂ := by
        have h1 : n₁ - k₁ + k₁ = n₁ := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk₁)
        have h2 : n₂ - k₁ + k₁ = n₂ := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk₂)
        omega
      subst hn; rfl
    have hnn1 : ∀ kd : ℕ × ℕ,
        0 ≤ ((kd.2 + kd.1).stirlingSecond kd.1 : ℝ) / ((kd.2 + kd.1).factorial : ℝ) :=
      fun kd ↦ by positivity
    have hnn2 : ∀ m : ℕ, (0 : ℝ) ≤ (m.factorial : ℝ)⁻¹ := fun m ↦ by positivity
    have hprod : Summable (fun q : (ℕ × ℕ) × ℕ ↦
        (((q.1.2 + q.1.1).stirlingSecond q.1.1 : ℝ) / ((q.1.2 + q.1.1).factorial : ℝ)) *
          (q.2.factorial : ℝ)⁻¹) :=
      summable_witness_stirling.mul_of_nonneg
        (by simpa only [one_pow, one_div] using Real.summable_pow_div_factorial (1 : ℝ)) hnn1 hnn2
    refine (hprod.comp_injective hφ).congr fun ⟨n, ⟨k, hk⟩, m⟩ ↦ ?_
    have hn : n - k + k = n := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)
    have hinv :
        ((m + k).factorial : ℝ)⁻¹ * ((m + k).choose k : ℝ) * (k.factorial : ℝ) =
          (m.factorial : ℝ)⁻¹ := by
      rw [mul_assoc,
        inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))),
        eq_mul_inv_iff_mul_eq₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
      exact_mod_cast
        (Nat.add_sub_cancel m k ▸ Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m))
    simp only [Function.comp_apply, φ, hn, iteratedDeriv_real_exp, Real.exp_zero, abs_one,
      one_pow, mul_one, one_div]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m + k).factorial : ℝ)⁻¹), ← hinv]
    ring

end PowerSeries

end
