/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Wigert's Upper Bound on the Divisor-Counting Function

This module proves Wigert's classical upper bound (Wigert 1907; Hardy and Wright,
*An Introduction to the Theory of Numbers*, Theorem 317) on the divisor-counting function
$\sigma_0(n) = |n.\mathrm{divisors}|$ completely from first principles under standard Lean axioms.

Given any real threshold $X \ge 2$ and $\delta = (\log_2 X)^{-1}$, every positive integer
$n \ge 1$ satisfies the elementary multiplicative estimate
$$
  \sigma_0(n) \le n^{\delta} \cdot (2 \log_2 X)^{\lfloor X \rfloor}.
$$
Splitting the prime factorization of $n$ at the threshold $X$:
* primes $p \ge X$ satisfy $p^{\delta} \ge X^{\delta} = 2$, so $(e + 1) / p^{e\delta} \le
  (e + 1) / 2^e \le 1$;
* primes $p < X$ satisfy $p^{e\delta} \ge 2^{e\delta} = \exp(e\delta \log 2) \ge
  1 + e\delta \log 2$, whence $(e + 1) / p^{e\delta} \le (\delta \log 2)^{-1} \le 2 \log_2 X$,
  and there are at most $\lfloor X \rfloor$ such primes.

Choosing $X = (\log_2 n)^{(1 + \varepsilon/2)^{-1}}$ yields the sharp base-$2$ asymptotic Wigert
bound $\sigma_0(n) < 2^{(1 + \varepsilon)\log_2 n / \log_2 \log_2 n}$ (as well as the simultaneous
factorization bound $\sigma_0(a)\,\sigma_0(b) < 2^{(1 + \varepsilon)\log_2 n / \log_2 \log_2 n}$
for every factorization $a b = n$), together with the classical natural-logarithm form
$\sigma_0(n) < 2^{(1 + \varepsilon)\log n / \log \log n}$.

## Main results

* `Nat.card_divisors_le_mul_rpow_of_threshold`: elementary threshold bound
  `(n.divisors.card : ℝ) ≤ (n : ℝ) ^ (Real.logb 2 X)⁻¹ * (2 * Real.logb 2 X) ^ ⌊X⌋₊` for
  `X ≥ 2` and `n ≥ 1`.
* `Nat.eventually_card_divisors_mul_lt_two_rpow_logb`: simultaneous base-`2` Wigert bound for all
  factorizations `a * b = n` of sufficiently large `n`.
* `Nat.eventually_card_divisors_lt_two_rpow_logb`: base-`2` Wigert bound on `n.divisors`.
* `Nat.eventually_card_divisors_mul_lt_two_rpow_log`,
  `Nat.eventually_card_divisors_lt_two_rpow_log`: classical natural-logarithm Wigert bounds.
* `ArithmeticFunction.eventually_sigma_zero_lt_two_rpow_logb`,
  `ArithmeticFunction.eventually_sigma_zero_mul_lt_two_rpow_logb`,
  `ArithmeticFunction.eventually_sigma_zero_lt_two_rpow_log`,
  `ArithmeticFunction.eventually_sigma_zero_mul_lt_two_rpow_log`: versions stated for
  `ArithmeticFunction.sigma 0`.
* `ArithmeticFunction.sigma_zero_twelve`, `Nat.card_divisors_twelve_le_threshold_two`: concrete
  numerical evaluations at `n = 12`.

## References

* S. Wigert, *Sur l'ordre de grandeur du nombre des diviseurs d'un entier*,
  Ark. Mat. Astr. Fys. **3** (1907), no. 18, 1–9.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, 2008, Theorem 317, `doi:10.1093/oso/9780199219858.001.0001`.
* S. Ramanujan, *Highly Composite Numbers*, Proc. London Math. Soc. **s2-14** (1915), no. 1,
  347–409, `doi:10.1112/plms/s2_14.1.347`.
* R. R. Hall and G. Tenenbaum, *Divisors*, Cambridge University Press, 1988,
  `doi:10.1017/cbo9780511566004`.
* T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  `doi:10.1007/978-3-662-28579-4`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  American Mathematical Society, 2015, `doi:10.1090/gsm/163`.
* Jesse Stern, *On the Number of Distinct Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With
  Tiles of Fixed Size*, arXiv:2303.06717 (2023) (source licensed under CC BY 4.0).

## Tags

divisor function, Wigert bound, maximal order, elementary number theory
-/

public section

namespace Nat

section ElementaryThreshold

private lemma logb_two_ge_one {X : ℝ} (hX : 2 ≤ X) : 1 ≤ Real.logb 2 X := by
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 X := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hX

private lemma rpow_inv_logb_two {X : ℝ} (hX : 2 ≤ X) :
    X ^ (Real.logb 2 X)⁻¹ = (2 : ℝ) := by
  have hX_pos : 0 < X := by linarith
  have hlogb_pos : 0 < Real.logb 2 X := lt_of_lt_of_le zero_lt_one (logb_two_ge_one hX)
  calc X ^ (Real.logb 2 X)⁻¹
      = ((2 : ℝ) ^ Real.logb 2 X) ^ (Real.logb 2 X)⁻¹ := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hX_pos]
    _ = (2 : ℝ) ^ (Real.logb 2 X * (Real.logb 2 X)⁻¹) := by
          rw [← Real.rpow_mul (by norm_num)]
    _ = (2 : ℝ) := by rw [mul_inv_cancel₀ hlogb_pos.ne', Real.rpow_one]

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma prime_pow_divisor_ratio_le_one {X : ℝ} (hX : 2 ≤ X) {p : ℕ}
    (hpX : X ≤ (p : ℝ)) (e : ℕ) :
    ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * (Real.logb 2 X)⁻¹) ≤ 1 := by
  set δ : ℝ := (Real.logb 2 X)⁻¹
  have hlogb_pos : 0 < Real.logb 2 X := lt_of_lt_of_le zero_lt_one (logb_two_ge_one hX)
  have hδ_pos : 0 < δ := inv_pos.mpr hlogb_pos
  have hp_pos : (0 : ℝ) < p := by linarith
  have h2_le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
    calc (2 : ℝ) = X ^ δ := (rpow_inv_logb_two hX).symm
      _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by linarith) hpX hδ_pos.le
  have hbound : (e : ℝ) + 1 ≤ (p : ℝ) ^ ((e : ℝ) * δ) := by
    calc (e : ℝ) + 1 = ((e + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((2 ^ e : ℕ) : ℝ) := Nat.cast_le.mpr Nat.lt_two_pow_self
      _ = (2 : ℝ) ^ e := by push_cast; rfl
      _ ≤ ((p : ℝ) ^ δ) ^ e := pow_le_pow_left₀ (by norm_num) h2_le e
      _ = (p : ℝ) ^ ((e : ℝ) * δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm]
  exact (div_le_one (Real.rpow_pos_of_pos hp_pos _)).mpr hbound

private lemma prime_pow_divisor_ratio_le_two_mul_logb {X : ℝ} (hX : 2 ≤ X) {p : ℕ}
    (hp : 2 ≤ p) (e : ℕ) :
    ((e : ℝ) + 1) / (p : ℝ) ^ ((e : ℝ) * (Real.logb 2 X)⁻¹) ≤ 2 * Real.logb 2 X := by
  set δ : ℝ := (Real.logb 2 X)⁻¹
  set t : ℝ := δ * Real.log 2
  have hlogb_ge : 1 ≤ Real.logb 2 X := logb_two_ge_one hX
  have hlogb_pos : 0 < Real.logb 2 X := lt_of_lt_of_le zero_lt_one hlogb_ge
  have hδ_pos : 0 < δ := inv_pos.mpr hlogb_pos
  have hδ_le_one : δ ≤ 1 := inv_le_one_of_one_le₀ hlogb_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt_one : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have ht_le_one : t ≤ 1 := by
    have : δ * Real.log 2 ≤ 1 * 1 := mul_le_mul hδ_le_one hlog2_lt_one.le hlog2_pos.le zero_le_one
    linarith
  have hp_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hexp_bound : 1 + (e : ℝ) * t ≤ (p : ℝ) ^ ((e : ℝ) * δ) := by
    calc 1 + (e : ℝ) * t = (e : ℝ) * t + 1 := add_comm _ _
      _ ≤ Real.exp ((e : ℝ) * t) := Real.add_one_le_exp _
      _ = Real.exp (Real.log 2 * ((e : ℝ) * δ)) := by congr 1; simp only [t]; ring
      _ = (2 : ℝ) ^ ((e : ℝ) * δ) := (Real.rpow_def_of_pos (by norm_num) _).symm
      _ ≤ (p : ℝ) ^ ((e : ℝ) * δ) :=
          Real.rpow_le_rpow (by norm_num) hp_ge (mul_nonneg (Nat.cast_nonneg e) hδ_pos.le)
  have hte : t * ((e : ℝ) + 1) ≤ (p : ℝ) ^ ((e : ℝ) * δ) := by
    have : t * ((e : ℝ) + 1) ≤ 1 + (e : ℝ) * t := by nlinarith
    exact le_trans this hexp_bound
  have hnum : (e : ℝ) + 1 ≤ (2 * Real.logb 2 X) * (p : ℝ) ^ ((e : ℝ) * δ) := by
    have h1 : (e : ℝ) + 1 ≤ (2 * Real.log 2) * ((e : ℝ) + 1) := by nlinarith
    have h2 : (2 * Real.log 2) * ((e : ℝ) + 1) = (2 * Real.logb 2 X) * (t * ((e : ℝ) + 1)) := by
      simp only [t, δ]
      field_simp [hlogb_pos.ne']
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hte (by positivity))
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hp_pos _)).mpr hnum

/-- Elementary threshold upper bound on the divisor-counting function: for every real threshold
`X ≥ 2` and positive integer `n ≥ 1`,
`(n.divisors.card : ℝ) ≤ (n : ℝ) ^ (Real.logb 2 X)⁻¹ * (2 * Real.logb 2 X) ^ ⌊X⌋₊`. -/
theorem card_divisors_le_mul_rpow_of_threshold {X : ℝ} (hX : 2 ≤ X) {n : ℕ} (hn : 1 ≤ n) :
    (n.divisors.card : ℝ) ≤ (n : ℝ) ^ (Real.logb 2 X)⁻¹ * (2 * Real.logb 2 X) ^ ⌊X⌋₊ := by
  classical
  -- Step 1: Express `σ₀(n)` and `n ^ δ` as products over `n.primeFactors` and split at `p < X`.
  set δ : ℝ := (Real.logb 2 X)⁻¹
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogb_ge : 1 ≤ Real.logb 2 X := logb_two_ge_one hX
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    push_cast
    rfl
  have hn_prod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hn0
    conv_lhs => rw [← hfac]
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow]
  have hn_rpow : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * δ) := by
    rw [hn_prod, finset_prod_rpow _ _ (fun p _ ↦ by positivity)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
  rw [← div_le_iff₀' (Real.rpow_pos_of_pos hn_pos δ), hcard, hn_rpow, ← Finset.prod_div_distrib]
  set P : ℕ → Prop := fun p ↦ (p : ℝ) < X
  rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors P]
  -- Step 2: Bound the `p < X` factors by `2 * logb 2 X` across at most `⌊X⌋₊` primes.
  have hsmall :
      ∏ p ∈ n.primeFactors.filter P,
        ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ ((n.factorization p : ℝ) * δ) ≤
        (2 * Real.logb 2 X) ^ ⌊X⌋₊ := by
    have hle :
        ∏ p ∈ n.primeFactors.filter P,
          ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ ((n.factorization p : ℝ) * δ) ≤
          ∏ _p ∈ n.primeFactors.filter P, (2 * Real.logb 2 X) := by
      refine Finset.prod_le_prod₀ (fun p _ ↦ by positivity) fun p hp ↦ ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact prime_pow_divisor_ratio_le_two_mul_logb hX hprime.two_le (n.factorization p)
    rw [Finset.prod_const] at hle
    have hsub : n.primeFactors.filter P ⊆ Finset.Icc 1 ⌊X⌋₊ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_Icc]
      refine ⟨(Nat.prime_of_mem_primeFactors hp.1).one_le, Nat.le_floor hp.2.le⟩
    have hcard_le : (n.primeFactors.filter P).card ≤ ⌊X⌋₊ := by
      calc (n.primeFactors.filter P).card
          ≤ (Finset.Icc 1 ⌊X⌋₊).card := Finset.card_le_card hsub
        _ = ⌊X⌋₊ := by simp
    exact le_trans hle (pow_le_pow_right₀ (by linarith) hcard_le)
  -- Step 3: Bound each `p ≥ X` factor by `1` and combine both products.
  have hlarge :
      ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ P p),
        ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ ((n.factorization p : ℝ) * δ) ≤ 1 := by
    calc ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ P p),
          ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ ((n.factorization p : ℝ) * δ)
        ≤ ∏ _p ∈ n.primeFactors.filter (fun p ↦ ¬ P p), (1 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun p _ ↦ by positivity) fun p hp ↦ ?_
          exact prime_pow_divisor_ratio_le_one hX (not_lt.mp (Finset.mem_filter.mp hp).2) _
      _ = 1 := Finset.prod_const_one
  have hlarge_nonneg :
      0 ≤ ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ P p),
        ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ ((n.factorization p : ℝ) * δ) :=
    Finset.prod_nonneg fun p _ ↦ by positivity
  calc (∏ p ∈ n.primeFactors.filter P,
          ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ ((n.factorization p : ℝ) * δ)) *
        (∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ P p),
          ((n.factorization p : ℝ) + 1) / (p : ℝ) ^ ((n.factorization p : ℝ) * δ))
      ≤ (2 * Real.logb 2 X) ^ ⌊X⌋₊ * 1 :=
        mul_le_mul hsmall hlarge hlarge_nonneg (by positivity)
    _ = (2 * Real.logb 2 X) ^ ⌊X⌋₊ := mul_one _

end ElementaryThreshold

section AsymptoticWigert

private lemma logb_two_le_two_mul {u : ℝ} (hu : 1 ≤ u) : Real.logb 2 u ≤ 2 * u := by
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_le : Real.log u ≤ u := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
    linarith
  rw [Real.logb]
  calc Real.log u / Real.log 2 ≤ u / (1 / 2) :=
        div_le_div₀ (by linarith) hlog_le (by norm_num) hlog2_gt.le
    _ = 2 * u := by ring

private lemma eventually_wigert_threshold_error_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in Filter.atTop,
      2 ≤ L ^ (1 + ε / 2)⁻¹ ∧
      1 < Real.logb 2 L ∧
      2 * L ^ (1 + ε / 2)⁻¹ * Real.logb 2 (2 * Real.logb 2 (L ^ (1 + ε / 2)⁻¹)) <
        (ε / 2) * L / Real.logb 2 L := by
  -- Step 1: Compare `(log L) ^ 2` against `L ^ (1 - θ)` via little-o growth.
  set θ : ℝ := (1 + ε / 2)⁻¹
  have h1ε : 1 < 1 + ε / 2 := by linarith
  have hθ_pos : 0 < θ := inv_pos.mpr (by linarith)
  have hθ_lt_one : θ < 1 := inv_lt_one_of_one_lt₀ h1ε
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt_one
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := ε * (Real.log 2) ^ 2 / 32
  have hc_pos : 0 < c := by positivity
  have hlittle := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) h1mθ_pos).bound hc_pos
  have hX2 : ∀ᶠ L : ℝ in Filter.atTop, 2 ≤ L ^ θ :=
    (tendsto_rpow_atTop hθ_pos).eventually_ge_atTop 2
  have hlogb1 : ∀ᶠ L : ℝ in Filter.atTop, 1 < Real.logb 2 L :=
    (Real.tendsto_logb_atTop (by norm_num)).eventually_gt_atTop 1
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hX2, hlogb1, hlittle] with
    L hL2 hX hlogb hbound
  refine ⟨hX, hlogb, ?_⟩
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlogL_sq : (Real.log L) ^ 2 ≤ c * L ^ (1 - θ) := by
    have hnormL : ‖Real.log L ^ (2 : ℝ)‖ = (Real.log L) ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hnormR : ‖L ^ (1 - θ)‖ = L ^ (1 - θ) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _)
    rwa [hnormL, hnormR] at hbound
  have h8 : 8 * (Real.logb 2 L) ^ 2 < (ε / 2) * L ^ (1 - θ) := by
    have hdiv : 8 * (Real.logb 2 L) ^ 2 = (8 / (Real.log 2) ^ 2) * (Real.log L) ^ 2 := by
      rw [Real.logb, div_pow]; ring
    rw [hdiv]
    have hstep : (8 / (Real.log 2) ^ 2) * (Real.log L) ^ 2 ≤ (ε / 4) * L ^ (1 - θ) := by
      calc (8 / (Real.log 2) ^ 2) * (Real.log L) ^ 2
          ≤ (8 / (Real.log 2) ^ 2) * (c * L ^ (1 - θ)) :=
            mul_le_mul_of_nonneg_left hlogL_sq (by positivity)
        _ = (ε / 4) * L ^ (1 - θ) := by
            simp only [c]
            field_simp [hlog2_pos.ne']
            ring
    have hpow_pos : 0 < L ^ (1 - θ) := Real.rpow_pos_of_pos hL_pos _
    nlinarith
  -- Step 2: Bound `logb 2 (2 * logb 2 (L ^ θ))` by `4 * logb 2 L` and assemble the error bound.
  have hlogbX : Real.logb 2 (L ^ θ) = θ * Real.logb 2 L :=
    Real.logb_rpow_eq_mul_logb_of_pos hL_pos
  have hlogbX_ge : 1 ≤ Real.logb 2 (L ^ θ) := logb_two_ge_one hX
  have hlogbX_le : Real.logb 2 (L ^ θ) ≤ Real.logb 2 L := by
    rw [hlogbX]
    nlinarith
  have hinner : Real.logb 2 (2 * Real.logb 2 (L ^ θ)) ≤ 4 * Real.logb 2 L := by
    calc Real.logb 2 (2 * Real.logb 2 (L ^ θ))
        ≤ 2 * (2 * Real.logb 2 (L ^ θ)) := logb_two_le_two_mul (by linarith)
      _ ≤ 2 * (2 * Real.logb 2 L) := by linarith
      _ = 4 * Real.logb 2 L := by ring
  have hlogb_pos : 0 < Real.logb 2 L := by linarith
  have hL_split : L ^ (1 - θ) * L ^ θ = L := by
    rw [← Real.rpow_add hL_pos, sub_add_cancel, Real.rpow_one]
  calc 2 * L ^ θ * Real.logb 2 (2 * Real.logb 2 (L ^ θ))
      ≤ 2 * L ^ θ * (4 * Real.logb 2 L) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (8 * (Real.logb 2 L) ^ 2) * (L ^ θ / Real.logb 2 L) := by
        field_simp [hlogb_pos.ne']
        ring
    _ < ((ε / 2) * L ^ (1 - θ)) * (L ^ θ / Real.logb 2 L) :=
        mul_lt_mul_of_pos_right h8 (by positivity)
    _ = (ε / 2) * (L ^ (1 - θ) * L ^ θ) / Real.logb 2 L := by ring
    _ = (ε / 2) * L / Real.logb 2 L := by rw [hL_split]

/-- Simultaneous base-`2` Wigert upper bound on products of divisor counts: for every `ε > 0`,
for all sufficiently large `n : ℕ` and every factorization `a * b = n`,
`(a.divisors.card : ℝ) * (b.divisors.card : ℝ) <
  (2 : ℝ) ^ ((1 + ε) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)))`. -/
theorem eventually_card_divisors_mul_lt_two_rpow_logb {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a b : ℕ, a * b = n →
      (a.divisors.card : ℝ) * (b.divisors.card : ℝ) <
        (2 : ℝ) ^ ((1 + ε) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  -- Step 1: Choose threshold `X = (logb 2 n) ^ (1 + ε / 2)⁻¹` and apply the threshold bound.
  set θ : ℝ := (1 + ε / 2)⁻¹
  have hθ_inv : θ⁻¹ = 1 + ε / 2 := inv_inv _
  have htend : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hev := htend.eventually (eventually_wigert_threshold_error_lt hε)
  filter_upwards [Filter.eventually_ge_atTop 2, hev] with n hn2 ⟨hX, _, herr⟩ a b hab
  set L : ℝ := Real.logb 2 (n : ℝ)
  set X : ℝ := L ^ θ
  set δ : ℝ := (Real.logb 2 X)⁻¹
  have ha1 : 1 ≤ a := by
    by_contra h
    have ha0 : a = 0 := by omega
    rw [ha0, zero_mul] at hab
    omega
  have hb1 : 1 ≤ b := by
    by_contra h
    have hb0 : b = 0 := by omega
    rw [hb0, mul_zero] at hab
    omega
  have hlogbX_ge : 1 ≤ Real.logb 2 X := logb_two_ge_one hX
  have hB_ge : 2 ≤ 2 * Real.logb 2 X := by linarith
  have hB_pos : 0 < 2 * Real.logb 2 X := by linarith
  have hbound_a := card_divisors_le_mul_rpow_of_threshold hX ha1
  have hbound_b := card_divisors_le_mul_rpow_of_threshold hX hb1
  have hmul_le :
      (a.divisors.card : ℝ) * (b.divisors.card : ℝ) ≤
        (n : ℝ) ^ δ * (2 * Real.logb 2 X) ^ (2 * ⌊X⌋₊) := by
    have h1 := mul_le_mul hbound_a hbound_b (Nat.cast_nonneg _) (by positivity)
    have hrpow : (a : ℝ) ^ δ * (b : ℝ) ^ δ = (n : ℝ) ^ δ := by
      rw [← Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b), ← Nat.cast_mul, hab]
    have hpow2 :
        (2 * Real.logb 2 X) ^ ⌊X⌋₊ * (2 * Real.logb 2 X) ^ ⌊X⌋₊ =
          (2 * Real.logb 2 X) ^ (2 * ⌊X⌋₊) := by
      rw [← pow_add, ← two_mul]
    calc (a.divisors.card : ℝ) * (b.divisors.card : ℝ)
        ≤ ((a : ℝ) ^ δ * (2 * Real.logb 2 X) ^ ⌊X⌋₊) *
            ((b : ℝ) ^ δ * (2 * Real.logb 2 X) ^ ⌊X⌋₊) := h1
      _ = ((a : ℝ) ^ δ * (b : ℝ) ^ δ) *
            ((2 * Real.logb 2 X) ^ ⌊X⌋₊ * (2 * Real.logb 2 X) ^ ⌊X⌋₊) := by ring
      _ = (n : ℝ) ^ δ * (2 * Real.logb 2 X) ^ (2 * ⌊X⌋₊) := by rw [hrpow, hpow2]
  -- Step 2: Write both factors in base `2` and bound the exponent below
  -- `(1 + ε) * L / logb 2 L`.
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_pos : 0 < L := by
    have : 1 ≤ L := logb_two_ge_one (by exact_mod_cast hn2)
    linarith
  have hn_rpow_eq : (n : ℝ) ^ δ = (2 : ℝ) ^ (L * δ) := by
    calc (n : ℝ) ^ δ = ((2 : ℝ) ^ L) ^ δ := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
      _ = (2 : ℝ) ^ (L * δ) := by rw [← Real.rpow_mul (by norm_num)]
  have hB_pow_eq :
      (2 * Real.logb 2 X) ^ (2 * ⌊X⌋₊) =
        (2 : ℝ) ^ (((2 * ⌊X⌋₊ : ℕ) : ℝ) * Real.logb 2 (2 * Real.logb 2 X)) := by
    calc (2 * Real.logb 2 X) ^ (2 * ⌊X⌋₊)
        = (2 * Real.logb 2 X) ^ ((2 * ⌊X⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = ((2 : ℝ) ^ Real.logb 2 (2 * Real.logb 2 X)) ^ ((2 * ⌊X⌋₊ : ℕ) : ℝ) := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) hB_pos]
      _ = (2 : ℝ) ^ (((2 * ⌊X⌋₊ : ℕ) : ℝ) * Real.logb 2 (2 * Real.logb 2 X)) := by
            rw [← Real.rpow_mul (by norm_num), mul_comm]
  have hmain_exp : L * δ = (1 + ε / 2) * L / Real.logb 2 L := by
    have hlogbX : Real.logb 2 X = θ * Real.logb 2 L :=
      Real.logb_rpow_eq_mul_logb_of_pos hL_pos
    simp only [δ]
    rw [hlogbX, mul_inv, hθ_inv]
    ring
  have herr_floor :
      ((2 * ⌊X⌋₊ : ℕ) : ℝ) * Real.logb 2 (2 * Real.logb 2 X) <
        (ε / 2) * L / Real.logb 2 L := by
    have hfloor : ((2 * ⌊X⌋₊ : ℕ) : ℝ) ≤ 2 * X := by
      push_cast
      linarith [Nat.floor_le (by linarith : 0 ≤ X)]
    have hlogbB_nonneg : 0 ≤ Real.logb 2 (2 * Real.logb 2 X) :=
      le_trans zero_le_one (logb_two_ge_one hB_ge)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hfloor hlogbB_nonneg) herr
  have hexp_lt :
      L * δ + ((2 * ⌊X⌋₊ : ℕ) : ℝ) * Real.logb 2 (2 * Real.logb 2 X) <
        (1 + ε) * L / Real.logb 2 L := by
    rw [hmain_exp]
    have hsum :
        (1 + ε / 2) * L / Real.logb 2 L + (ε / 2) * L / Real.logb 2 L =
          (1 + ε) * L / Real.logb 2 L := by ring
    linarith
  calc (a.divisors.card : ℝ) * (b.divisors.card : ℝ)
      ≤ (n : ℝ) ^ δ * (2 * Real.logb 2 X) ^ (2 * ⌊X⌋₊) := hmul_le
    _ = (2 : ℝ) ^ (L * δ) *
          (2 : ℝ) ^ (((2 * ⌊X⌋₊ : ℕ) : ℝ) * Real.logb 2 (2 * Real.logb 2 X)) := by
        rw [hn_rpow_eq, hB_pow_eq]
    _ = (2 : ℝ) ^ (L * δ + ((2 * ⌊X⌋₊ : ℕ) : ℝ) * Real.logb 2 (2 * Real.logb 2 X)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ < (2 : ℝ) ^ ((1 + ε) * L / Real.logb 2 L) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt

/-- Wigert's upper bound (base-`2` logarithm form): for every `ε > 0`, for all sufficiently large
`n : ℕ`,
`(n.divisors.card : ℝ) <
  (2 : ℝ) ^ ((1 + ε) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)))`. -/
theorem eventually_card_divisors_lt_two_rpow_logb {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n.divisors.card : ℝ) <
        (2 : ℝ) ^ ((1 + ε) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  filter_upwards [eventually_card_divisors_mul_lt_two_rpow_logb hε] with n hn
  simpa using hn n 1 (mul_one n)

private lemma logb_div_logb_logb_lt_log_div_log_log {x : ℝ} (hx : 1 < Real.log x) :
    Real.logb 2 x / Real.logb 2 (Real.logb 2 x) < Real.log x / Real.log (Real.log x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlogx_pos : 0 < Real.log x := by linarith
  have hloglogx_pos : 0 < Real.log (Real.log x) := Real.log_pos hx
  have hlogx_lt_logb : Real.log x < Real.logb 2 x := by
    rw [Real.logb]
    exact lt_div_iff₀ hlog2_pos |>.mpr (by nlinarith)
  have hlog_lt : Real.log (Real.log x) < Real.log (Real.logb 2 x) :=
    Real.log_lt_log hlogx_pos hlogx_lt_logb
  have hcancel :
      Real.logb 2 x / Real.logb 2 (Real.logb 2 x) = Real.log x / Real.log (Real.logb 2 x) := by
    rw [Real.logb, Real.logb, div_div_div_cancel_right₀ hlog2_pos.ne']
  rw [hcancel]
  exact div_lt_div_of_pos_left hlogx_pos hloglogx_pos hlog_lt

/-- Simultaneous classical Wigert upper bound (natural-logarithm form) on products of divisor
counts: for every `ε > 0`, for all sufficiently large `n : ℕ` and every factorization `a * b = n`,
`(a.divisors.card : ℝ) * (b.divisors.card : ℝ) <
  (2 : ℝ) ^ ((1 + ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))`. -/
theorem eventually_card_divisors_mul_lt_two_rpow_log {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a b : ℕ, a * b = n →
      (a.divisors.card : ℝ) * (b.divisors.card : ℝ) <
        (2 : ℝ) ^ ((1 + ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  have hlog1 : ∀ᶠ n : ℕ in Filter.atTop, 1 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [eventually_card_divisors_mul_lt_two_rpow_logb hε, hlog1] with n hn hlogn a b hab
  have hexp :
      (1 + ε) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) <
        (1 + ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_lt_mul_of_pos_left (logb_div_logb_logb_lt_log_div_log_log hlogn) (by linarith)
  exact lt_trans (hn a b hab) (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp)

/-- Wigert's upper bound (Hardy--Wright Theorem 317, natural-logarithm form): for every `ε > 0`,
for all sufficiently large `n : ℕ`,
`(n.divisors.card : ℝ) <
  (2 : ℝ) ^ ((1 + ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))`. -/
theorem eventually_card_divisors_lt_two_rpow_log {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n.divisors.card : ℝ) <
        (2 : ℝ) ^ ((1 + ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  filter_upwards [eventually_card_divisors_mul_lt_two_rpow_log hε] with n hn
  simpa using hn n 1 (mul_one n)

/-- Concrete threshold-bound witness at `n = 12` and `X = 2`. -/
theorem card_divisors_twelve_le_threshold_two :
    ((12 : ℕ).divisors.card : ℝ) ≤
      (12 : ℝ) ^ (Real.logb 2 (2 : ℝ))⁻¹ * (2 * Real.logb 2 (2 : ℝ)) ^ ⌊(2 : ℝ)⌋₊ :=
  card_divisors_le_mul_rpow_of_threshold le_rfl (by decide)

end AsymptoticWigert

end Nat

namespace ArithmeticFunction

section WigertBound

/-- Wigert's upper bound (base-`2` logarithm form) for `ArithmeticFunction.sigma 0`: for every
`ε > 0`, for all sufficiently large `n : ℕ`,
`(sigma 0 n : ℝ) <
  (2 : ℝ) ^ ((1 + ε) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)))`. -/
theorem eventually_sigma_zero_lt_two_rpow_logb {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (sigma 0 n : ℝ) <
        (2 : ℝ) ^ ((1 + ε) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  filter_upwards [Nat.eventually_card_divisors_lt_two_rpow_logb hε] with n hn
  simpa [sigma_zero_apply] using hn

/-- Simultaneous base-`2` Wigert upper bound on products of `ArithmeticFunction.sigma 0`:
for every `ε > 0`, for all sufficiently large `n : ℕ` and every factorization `a * b = n`,
`(sigma 0 a : ℝ) * (sigma 0 b : ℝ) <
  (2 : ℝ) ^ ((1 + ε) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)))`. -/
theorem eventually_sigma_zero_mul_lt_two_rpow_logb {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a b : ℕ, a * b = n →
      (sigma 0 a : ℝ) * (sigma 0 b : ℝ) <
        (2 : ℝ) ^ ((1 + ε) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  filter_upwards [Nat.eventually_card_divisors_mul_lt_two_rpow_logb hε] with n hn a b hab
  simpa [sigma_zero_apply] using hn a b hab

/-- Wigert's upper bound (natural-logarithm form) for `ArithmeticFunction.sigma 0`: for every
`ε > 0`, for all sufficiently large `n : ℕ`,
`(sigma 0 n : ℝ) <
  (2 : ℝ) ^ ((1 + ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))`. -/
theorem eventually_sigma_zero_lt_two_rpow_log {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (sigma 0 n : ℝ) <
        (2 : ℝ) ^ ((1 + ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  filter_upwards [Nat.eventually_card_divisors_lt_two_rpow_log hε] with n hn
  simpa [sigma_zero_apply] using hn

/-- Simultaneous natural-logarithm Wigert upper bound on products of `ArithmeticFunction.sigma 0`:
for every `ε > 0`, for all sufficiently large `n : ℕ` and every factorization `a * b = n`,
`(sigma 0 a : ℝ) * (sigma 0 b : ℝ) <
  (2 : ℝ) ^ ((1 + ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))`. -/
theorem eventually_sigma_zero_mul_lt_two_rpow_log {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ a b : ℕ, a * b = n →
      (sigma 0 a : ℝ) * (sigma 0 b : ℝ) <
        (2 : ℝ) ^ ((1 + ε) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  filter_upwards [Nat.eventually_card_divisors_mul_lt_two_rpow_log hε] with n hn a b hab
  simpa [sigma_zero_apply] using hn a b hab

/-- Concrete divisor-count witness: `sigma 0 12 = 6` (divisors `1, 2, 3, 4, 6, 12`). -/
theorem sigma_zero_twelve : sigma 0 12 = 6 := by
  rw [sigma_zero_apply]
  decide

end WigertBound

end ArithmeticFunction
