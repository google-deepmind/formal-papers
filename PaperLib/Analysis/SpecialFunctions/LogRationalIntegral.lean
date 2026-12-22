/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
public import PaperLib.NumberTheory.Harmonic.OddHarmonic

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Kölbig's Polygamma Quarter-Point Identities and Unit-Interval Logarithmic Rational Integrals

This module develops Kölbig's polygamma difference identities at the complementary quarter-points
$1/4$ and $3/4$ in terms of the canonical Dirichlet beta function
`PaperLib.DirichletBeta.dirichletBeta`, Euler's reflection evaluation
$\psi(3/4) - \psi(1/4) = \pi$, and closed-form evaluations for the unit-interval logarithmic
rational integrals $\int_0^1 x^a (\log x)^r / (1 + x^2)\,dx$ ($a > -1$, $r \in \mathbb{N}$):

1. **Kölbig's polygamma differences at $1/4$ and $3/4$**: odd-order and even-order evaluations
   expressing $\psi^{(m)}(1/4) - \psi^{(m)}(3/4)$ in terms of
   `PaperLib.DirichletBeta.dirichletBeta`, rationality of $\psi^{(2k)}(3/4) - \psi^{(2k)}(1/4)$
   modulo $\pi^{2k + 1}$, and the order-$0$ digamma difference $\psi(3/4) - \psi(1/4) = \pi$.
2. **Integrability on $(0, 1)$ and $[0, 1]$**: integrability of $x^a (\log x)^r / (1 + x^2)$ for
   all real $a > -1$ and $r \in \mathbb{N}$ via the exponential substitution $x = e^{-t}$.
3. **Closed-form integral evaluations**: polygamma difference formulas for general $a > -1$, the
   zeta evaluations $A(q, 1) = \int_0^1 x (\log x)^q / (1 + x^2)\,dx$, the Dirichlet beta
   evaluations $B(q, 1) = \int_0^1 (\log x)^q / (1 + x^2)\,dx$, and concrete special values in
   terms of `PaperLib.DirichletBeta.catalanConstant`, $\pi^2$, $\pi^3$, and $\zeta(3)$.

## Main declarations

* `Real.polygamma_one_fourth_sub_polygamma_three_fourth`,
  `Real.polygamma_three_fourth_sub_polygamma_one_fourth_even`,
  `Real.exists_rat_mul_pi_pow_polygamma_even_sub`,
  `Real.digamma_three_fourth_sub_digamma_one_fourth`: Kölbig's polygamma differences at $1/4$ and
  $3/4$ and Euler's reflection identity $\psi(3/4) - \psi(1/4) = \pi$.
* `Real.integrableOn_rpow_mul_log_pow_div_one_add_sq`,
  `Real.intervalIntegrable_rpow_mul_log_pow_div_one_add_sq`,
  `Real.integrableOn_pow_mul_log_pow_div_one_add_sq`,
  `Real.intervalIntegrable_pow_mul_log_pow_div_one_add_sq`: integrability of
  $x^a (\log x)^r / (1 + x^2)$ on $(0, 1)$ and $[0, 1]$ for $a > -1$ and $r \in \mathbb{N}$.
* `Real.integral_rpow_div_one_add_sq`, `Real.integral_rpow_mul_log_pow_div_one_add_sq`,
  `Real.integral_pow_div_one_add_sq`, `Real.integral_pow_mul_log_pow_div_one_add_sq`:
  unit-interval integrals evaluated via digamma and polygamma differences.
* `Real.integral_mul_log_pow_div_one_add_sq`, `Real.integral_log_pow_div_one_add_sq_odd_nat`,
  `Real.integral_log_pow_div_one_add_sq_even_nat`, `Real.integral_log_div_one_add_sq`,
  `Real.integral_mul_log_div_one_add_sq`, `Real.integral_log_sq_div_one_add_sq`,
  `Real.integral_mul_log_sq_div_one_add_sq`: $A(q, 1)$ zeta evaluations, $B(q, 1)$ beta
  evaluations, and concrete special values.

## References

* Xiaoyu Liu, Xinhua Xiong, *Values and recurrence relations for integrals of powers of arctan
  and logarithm and associated Euler-like sums*, arXiv:2308.01583 (2023) (source licensed under
  CC0 1.0).
-/

@[expose] public section

namespace Real

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Kölbig's Polygamma Difference Identities at $1/4$ and $3/4$ -/

section KolbigPolygamma

private lemma hasSum_dirichletBeta_paired_real {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun k : ℕ ↦ 1 / (4 * (k : ℝ) + 1) ^ σ - 1 / (4 * (k : ℝ) + 3) ^ σ)
      (PaperLib.DirichletBeta.dirichletBeta σ).re := by
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ σ
  have hf : Summable f := (PaperLib.DirichletBeta.hasSum_dirichletBeta_real hσ).summable
  have he : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hf.comp_injective fun j₁ j₂ h ↦ by omega
  have hsum : HasSum (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) (∑' n : ℕ, f n) := by
    rw [← tsum_even_add_odd he ho]
    exact he.hasSum.add ho.hasSum
  rw [PaperLib.DirichletBeta.tsum_dirichletBeta_real hσ] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  dsimp only [f]
  have h1 : 2 * ((2 * k : ℕ) : ℝ) + 1 = 4 * (k : ℝ) + 1 := by push_cast; ring
  have h3 : 2 * ((2 * k + 1 : ℕ) : ℝ) + 1 = 4 * (k : ℝ) + 3 := by push_cast; ring
  rw [h1, h3, pow_mul (-1 : ℝ) 2 k, neg_one_sq, one_pow, pow_succ, pow_mul, neg_one_sq, one_pow,
    one_mul, neg_div, ← sub_eq_add_neg]

private lemma polygamma_one_fourth_sub_three_fourth_aux {m : ℕ} (hm : 1 ≤ m) :
    polygamma m (1 / 4) - polygamma m (3 / 4) =
      (-1 : ℝ) ^ (m + 1) * 4 ^ (m + 1) * (m.factorial : ℝ) *
        (PaperLib.DirichletBeta.dirichletBeta (m + 1 : ℕ)).re := by
  have h1 := hasSum_polygamma_of_pos hm (by norm_num : (0 : ℝ) < 1 / 4)
  have h3 := hasSum_polygamma_of_pos hm (by norm_num : (0 : ℝ) < 3 / 4)
  have hdiff := h1.sub h3
  have hm1 : 1 < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 1)
  have hbeta := (hasSum_dirichletBeta_paired_real hm1).mul_left
    ((-1 : ℝ) ^ (m + 1) * 4 ^ (m + 1) * (m.factorial : ℝ))
  have heq : (fun j : ℕ ↦ (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (1 / 4 + j) ^ (m + 1) -
      (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (3 / 4 + j) ^ (m + 1)) =
      fun j : ℕ ↦ (-1 : ℝ) ^ (m + 1) * 4 ^ (m + 1) * (m.factorial : ℝ) *
        (1 / (4 * (j : ℝ) + 1) ^ ((m + 1 : ℕ) : ℝ) -
          1 / (4 * (j : ℝ) + 3) ^ ((m + 1 : ℕ) : ℝ)) := by
    ext j
    rw [rpow_natCast, rpow_natCast]
    have h41 : (1 / 4 + (j : ℝ)) = (4 * (j : ℝ) + 1) / 4 := by ring
    have h43 : (3 / 4 + (j : ℝ)) = (4 * (j : ℝ) + 3) / 4 := by ring
    rw [h41, h43, div_pow, div_pow, div_div_eq_mul_div, div_div_eq_mul_div]
    ring
  rw [heq] at hdiff
  push_cast at hbeta ⊢
  exact hdiff.unique (hbeta.congr_fun fun j ↦ by push_cast; rfl)

/-- **Kölbig's odd-order polygamma identity**: for every $q \ge 1$,
$\psi^{(2q - 1)}(1 / 4) - \psi^{(2q - 1)}(3 / 4) =
2^{4q} (2q - 1)!\,\mathrm{Re}\,\beta(2q)$. -/
theorem polygamma_one_fourth_sub_polygamma_three_fourth {q : ℕ} (hq : 1 ≤ q) :
    polygamma (2 * q - 1) (1 / 4) - polygamma (2 * q - 1) (3 / 4) =
      2 ^ (4 * q) * ((2 * q - 1).factorial : ℝ) *
        (PaperLib.DirichletBeta.dirichletBeta (2 * q : ℕ)).re := by
  have hm : 1 ≤ 2 * q - 1 := by omega
  have haux := polygamma_one_fourth_sub_three_fourth_aux hm
  have hadd : 2 * q - 1 + 1 = 2 * q := by omega
  have hsign : (-1 : ℝ) ^ (2 * q - 1 + 1) = 1 := by
    rw [hadd, pow_mul, neg_one_sq, one_pow]
  have hpow4 : (4 : ℝ) ^ (2 * q - 1 + 1) = 2 ^ (4 * q) := by
    rw [hadd, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (2 * q) = 4 * q by omega]
  rw [haux, hsign, hpow4, hadd, one_mul]

/-- **Kölbig's even-order polygamma identity**: for every $k \ge 1$,
$\psi^{(2k)}(3 / 4) - \psi^{(2k)}(1 / 4) =
4^{2k + 1} (2k)!\,\mathrm{Re}\,\beta(2k + 1)$. -/
theorem polygamma_three_fourth_sub_polygamma_one_fourth_even {k : ℕ} (hk : 1 ≤ k) :
    polygamma (2 * k) (3 / 4) - polygamma (2 * k) (1 / 4) =
      4 ^ (2 * k + 1) * ((2 * k).factorial : ℝ) *
        (PaperLib.DirichletBeta.dirichletBeta (2 * k + 1 : ℕ)).re := by
  have hm : 1 ≤ 2 * k := by omega
  have haux := polygamma_one_fourth_sub_three_fourth_aux hm
  have hsign : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hsign] at haux
  push_cast at haux ⊢
  linarith

/-- For every $k \ge 1$, $\psi^{(2k)}(3 / 4) - \psi^{(2k)}(1 / 4)$ is a rational multiple of
$\pi^{2k + 1}$. -/
theorem exists_rat_mul_pi_pow_polygamma_even_sub {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℚ, polygamma (2 * k) (3 / 4) - polygamma (2 * k) (1 / 4) =
      (q : ℝ) * Real.pi ^ (2 * k + 1) := by
  refine ⟨4 ^ (2 * k + 1) * ((2 * k).factorial : ℚ) *
    ((-1 : ℚ) ^ k * eulerNumber (2 * k) / (2 ^ (2 * k + 2) * ((2 * k).factorial : ℚ))), ?_⟩
  rw [polygamma_three_fourth_sub_polygamma_one_fourth_even hk,
    show ((2 * k + 1 : ℕ) : ℂ) = 2 * (k : ℂ) + 1 by push_cast; rfl,
    PaperLib.DirichletBeta.dirichletBeta_two_mul_add_one_re k]
  push_cast
  ring

/-- **Reflection evaluation of the digamma difference at quarter-points**:
$\psi(3 / 4) - \psi(1 / 4) = \pi$. -/
theorem digamma_three_fourth_sub_digamma_one_fourth :
    digamma (3 / 4) - digamma (1 / 4) = Real.pi := by
  have h14 : ∀ n : ℤ, ((1 / 4 : ℝ) : ℂ) ≠ n := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    rw [Complex.ofReal_re, Complex.intCast_re] at hre
    have hmul : (1 : ℤ) = 4 * n := by
      have : (1 : ℝ) = 4 * (n : ℝ) := by linarith
      exact_mod_cast this
    omega
  have href := Complex.digamma_one_sub h14
  have hcot : Complex.cot ((Real.pi : ℂ) * ((1 / 4 : ℝ) : ℂ)) = 1 := by
    rw [show (Real.pi : ℂ) * ((1 / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [show (1 : ℂ) - ((1 / 4 : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; norm_num,
    Complex.digamma_ofReal, Complex.digamma_ofReal, hcot, mul_one] at href
  apply Complex.ofReal_injective
  push_cast
  linear_combination href

end KolbigPolygamma

/-! ### Unit-Interval Logarithmic Rational Integrals on `(0, 1)` -/

section UnitIntervalIntegrals

private lemma exp_neg_image_Ioi : (fun t : ℝ ↦ Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo 0 1 := by
  ext x
  simp only [mem_image, mem_Ioi, mem_Ioo]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  · rintro ⟨hx0, hx1⟩
    exact ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx0 hx1), by rw [neg_neg, Real.exp_log hx0]⟩

private lemma exp_neg_antitoneOn_Ioi : AntitoneOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi (0 : ℝ)) :=
  fun _ _ _ _ h ↦ Real.exp_le_exp.mpr (neg_le_neg h)

private lemma hasDerivWithinAt_exp_neg_Ioi (t : ℝ) :
    HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) (Ioi (0 : ℝ)) t := by
  simpa using ((hasDerivAt_id t).neg.exp).hasDerivWithinAt

private lemma integrableOn_Ioo_iff_exp_neg_Ioi (g : ℝ → ℝ) :
    IntegrableOn g (Ioo 0 1) ↔
      IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * g (Real.exp (-t))) (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn measurableSet_Ioi
    (fun t _ ↦ hasDerivWithinAt_exp_neg_Ioi t) exp_neg_antitoneOn_Ioi g
  rw [exp_neg_image_Ioi] at h
  simpa [smul_eq_mul] using h

private lemma integral_Ioo_eq_integral_exp_neg_Ioi (g : ℝ → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, g x = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * g (Real.exp (-t)) := by
  have h := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi
    (fun t _ ↦ hasDerivWithinAt_exp_neg_Ioi t) exp_neg_antitoneOn_Ioi g
  rw [exp_neg_image_Ioi] at h
  simpa [smul_eq_mul] using h

private lemma exp_neg_integrand_eq (a : ℝ) (r : ℕ) {t : ℝ} :
    Real.exp (-t) * ((Real.exp (-t)) ^ a * (Real.log (Real.exp (-t))) ^ r /
        (1 + (Real.exp (-t)) ^ 2)) =
      (-1 : ℝ) ^ r * (t ^ r * Real.exp (-((a + 1) * t)) / (1 + Real.exp (-(2 * t)))) := by
  have hpow_neg : (-t) ^ r = (-1 : ℝ) ^ r * t ^ r := by rw [neg_eq_neg_one_mul, mul_pow]
  have hexp1 : Real.exp (-t) * (Real.exp (-t)) ^ a = Real.exp (-((a + 1) * t)) := by
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have hexp2 : (Real.exp (-t)) ^ 2 = Real.exp (-(2 * t)) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [Real.log_exp, hpow_neg, hexp2]
  calc
    Real.exp (-t) * ((Real.exp (-t)) ^ a * ((-1 : ℝ) ^ r * t ^ r) / (1 + Real.exp (-(2 * t))))
      = (-1 : ℝ) ^ r * (t ^ r * (Real.exp (-t) * (Real.exp (-t)) ^ a) /
          (1 + Real.exp (-(2 * t)))) := by ring
    _ = (-1 : ℝ) ^ r * (t ^ r * Real.exp (-((a + 1) * t)) / (1 + Real.exp (-(2 * t)))) := by
        rw [hexp1]

/-- For `a > -1` and `r : ℕ`, the function $x \mapsto x^a (\log x)^r / (1 + x^2)$ is
integrable on `(0, 1)`. -/
theorem integrableOn_rpow_mul_log_pow_div_one_add_sq {a : ℝ} (ha : -1 < a) (r : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ a * (Real.log x) ^ r / (1 + x ^ 2)) (Set.Ioo 0 1) := by
  rw [integrableOn_Ioo_iff_exp_neg_Ioi]
  have ha1 : 0 < a + 1 := by linarith
  have hmaj : IntegrableOn (fun t : ℝ ↦ t ^ r * Real.exp (-((a + 1) * t))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := (r : ℝ)) (b := a + 1) (by linarith [Nat.cast_nonneg (α := ℝ) r])
      one_pos ha1
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_one, Real.rpow_natCast, neg_mul]
  have hint : IntegrableOn
      (fun t : ℝ ↦ t ^ r * Real.exp (-((a + 1) * t)) / (1 + Real.exp (-(2 * t)))) (Ioi 0) := by
    refine hmaj.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hden : 1 ≤ 1 + Real.exp (-(2 * t)) := by linarith [Real.exp_pos (-(2 * t))]
    have hnn : 0 ≤ t ^ r * Real.exp (-((a + 1) * t)) / (1 + Real.exp (-(2 * t))) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact div_le_self (by positivity) hden
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ (-1 : ℝ) ^ r *
        (t ^ r * Real.exp (-((a + 1) * t)) / (1 + Real.exp (-(2 * t))))) (Ioi 0) :=
    hint.const_mul ((-1 : ℝ) ^ r)
  refine hint2.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  exact (exp_neg_integrand_eq a r).symm

/-- For `a > -1` and `r : ℕ`, the function $x \mapsto x^a (\log x)^r / (1 + x^2)$ is
interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_rpow_mul_log_pow_div_one_add_sq {a : ℝ} (ha : -1 < a) (r : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ a * (Real.log x) ^ r / (1 + x ^ 2)) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (integrableOn_rpow_mul_log_pow_div_one_add_sq ha r)

/-- Natural-power specialization of `integrableOn_rpow_mul_log_pow_div_one_add_sq`: for `m, r : ℕ`,
$x \mapsto x^m (\log x)^r / (1 + x^2)$ is integrable on `(0, 1)`. -/
theorem integrableOn_pow_mul_log_pow_div_one_add_sq (m r : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ m * (Real.log x) ^ r / (1 + x ^ 2)) (Set.Ioo 0 1) := by
  refine (integrableOn_rpow_mul_log_pow_div_one_add_sq
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : -1 < (m : ℝ)) r).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [rpow_natCast]

/-- Natural-power specialization of `intervalIntegrable_rpow_mul_log_pow_div_one_add_sq`: for
`m, r : ℕ`, $x \mapsto x^m (\log x)^r / (1 + x^2)$ is interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_pow_mul_log_pow_div_one_add_sq (m r : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ m * (Real.log x) ^ r / (1 + x ^ 2)) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (integrableOn_pow_mul_log_pow_div_one_add_sq m r)

private lemma exp_sub_exp_div_one_sub_exp_four (a t : ℝ) (ht : 0 < t) :
    Real.exp (-((a + 1) * t)) / (1 + Real.exp (-(2 * t))) =
      (Real.exp (-((a + 1) * t)) - Real.exp (-((a + 3) * t))) / (1 - Real.exp (-(4 * t))) := by
  have hlt : Real.exp (-(2 * t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1m : 1 - Real.exp (-(2 * t)) ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have h1p : 1 + Real.exp (-(2 * t)) ≠ 0 := by positivity
  have hexp4 : Real.exp (-(4 * t)) = Real.exp (-(2 * t)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp3 : Real.exp (-((a + 3) * t)) = Real.exp (-((a + 1) * t)) * Real.exp (-(2 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp4, hexp3,
    show 1 - Real.exp (-(2 * t)) ^ 2 = (1 - Real.exp (-(2 * t))) * (1 + Real.exp (-(2 * t))) by
      ring,
    show Real.exp (-((a + 1) * t)) - Real.exp (-((a + 1) * t)) * Real.exp (-(2 * t)) =
      Real.exp (-((a + 1) * t)) * (1 - Real.exp (-(2 * t))) by ring,
    div_eq_div_iff h1p (mul_ne_zero h1m h1p)]
  ring

/-- Unit-interval rational moment integral for `a > -1`:
$\int_0^1 \frac{x^a}{1 + x^2}\,dx = \frac{1}{4}\left(\psi\!\left(\frac{a+3}{4}\right)
- \psi\!\left(\frac{a+1}{4}\right)\right)$. -/
theorem integral_rpow_div_one_add_sq {a : ℝ} (ha : -1 < a) :
    ∫ x in (0 : ℝ)..1, x ^ a / (1 + x ^ 2) =
      1 / 4 * (digamma ((a + 3) / 4) - digamma ((a + 1) / 4)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioo_eq_integral_exp_neg_Ioi]
  have heq :
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * ((Real.exp (-t)) ^ a / (1 + (Real.exp (-t)) ^ 2)) =
      ∫ t in Ioi (0 : ℝ),
        (Real.exp (-((a + 1) / 4) * (4 * t)) - Real.exp (-((a + 3) / 4) * (4 * t))) /
          (1 - Real.exp (-(4 * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have h0 := exp_neg_integrand_eq a 0 (t := t)
    simp only [pow_zero, mul_one, one_mul] at h0
    rw [h0, exp_sub_exp_div_one_sub_exp_four a t ht]
    congr 2 <;> ring_nf
  rw [heq,
    integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (Real.exp (-((a + 1) / 4) * u) - Real.exp (-((a + 3) / 4) * u)) /
        (1 - Real.exp (-u)))
      0 (by norm_num : (0 : ℝ) < 4),
    mul_zero, smul_eq_mul, one_div,
    ← digamma_sub_digamma_eq_integral (by linarith : 0 < (a + 1) / 4)
      (by linarith : 0 < (a + 3) / 4)]

/-- Unit-interval logarithmic rational integral for `a > -1` and `r ≥ 1`:
$\int_0^1 \frac{x^a (\log x)^r}{1 + x^2}\,dx = \frac{1}{4^{r+1}}
\left(\psi^{(r)}\!\left(\frac{a+3}{4}\right) - \psi^{(r)}\!\left(\frac{a+1}{4}\right)\right)$.
-/
theorem integral_rpow_mul_log_pow_div_one_add_sq {a : ℝ} (ha : -1 < a) {r : ℕ} (hr : 1 ≤ r) :
    ∫ x in (0 : ℝ)..1, x ^ a * (Real.log x) ^ r / (1 + x ^ 2) =
      1 / (4 : ℝ) ^ (r + 1) * (polygamma r ((a + 3) / 4) - polygamma r ((a + 1) / 4)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioo_eq_integral_exp_neg_Ioi]
  let ker : ℝ → ℝ → ℝ := fun x u ↦ u ^ r * Real.exp (-x * u) / (1 - Real.exp (-u))
  have hker_int (x : ℝ) (hx : 0 < x) : IntegrableOn (fun t : ℝ ↦ ker x (4 * t)) (Ioi 0) := by
    have h4 : IntegrableOn (ker x) (Ioi ((4 : ℝ) * 0)) := by
      rw [mul_zero]
      exact integrableOn_pow_mul_exp_div_one_sub_exp_Ioi hr hx
    exact (integrableOn_Ioi_comp_mul_left_iff (ker x) 0 (by norm_num : (0 : ℝ) < 4)).mpr h4
  have h1 : 0 < (a + 1) / 4 := by linarith
  have h3 : 0 < (a + 3) / 4 := by linarith
  have hsplit :
      (fun t : ℝ ↦ Real.exp (-t) * ((Real.exp (-t)) ^ a *
        (Real.log (Real.exp (-t))) ^ r / (1 + (Real.exp (-t)) ^ 2)))
        =ᶠ[ae (volume.restrict (Ioi 0))]
      fun t : ℝ ↦ (-1 : ℝ) ^ r / (4 : ℝ) ^ r *
        (ker ((a + 1) / 4) (4 * t) - ker ((a + 3) / 4) (4 * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [exp_neg_integrand_eq a r, mul_div_assoc, exp_sub_exp_div_one_sub_exp_four a t ht]
    dsimp only [ker]
    rw [mul_pow, show -((a + 1) / 4) * (4 * t) = -((a + 1) * t) by ring,
      show -((a + 3) / 4) * (4 * t) = -((a + 3) * t) by ring]
    have h4r : (4 : ℝ) ^ r ≠ 0 := by positivity
    field_simp [h4r]
  rw [integral_congr_ae hsplit, integral_const_mul,
    integral_sub (hker_int _ h1) (hker_int _ h3),
    integral_comp_mul_left_Ioi (ker ((a + 1) / 4)) 0 (by norm_num : (0 : ℝ) < 4),
    integral_comp_mul_left_Ioi (ker ((a + 3) / 4)) 0 (by norm_num : (0 : ℝ) < 4),
    mul_zero, smul_eq_mul, smul_eq_mul,
    ← neg_one_pow_mul_polygamma_eq_integral hr h1,
    ← neg_one_pow_mul_polygamma_eq_integral hr h3]
  have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ (r + 1) = -1 := by
    rw [← pow_add, show r + (r + 1) = 2 * r + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul]
  rw [pow_succ (4 : ℝ) r]
  linear_combination (1 / ((4 : ℝ) ^ r * 4)) *
    (polygamma r ((a + 1) / 4) - polygamma r ((a + 3) / 4)) * hsign

/-- Natural-power specialization of `integral_rpow_div_one_add_sq`: for `m : ℕ`,
$\int_0^1 \frac{x^m}{1 + x^2}\,dx = \frac{1}{4}\left(\psi\!\left(\frac{m + 3}{4}\right)
- \psi\!\left(\frac{m + 1}{4}\right)\right)$. -/
theorem integral_pow_div_one_add_sq (m : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ m / (1 + x ^ 2) =
      1 / 4 * (digamma (((m : ℝ) + 3) / 4) - digamma (((m : ℝ) + 1) / 4)) := by
  have h := integral_rpow_div_one_add_sq (by linarith [Nat.cast_nonneg (α := ℝ) m] : -1 < (m : ℝ))
  rw [← h, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by rw [rpow_natCast]

/-- Natural-power specialization of `integral_rpow_mul_log_pow_div_one_add_sq`: for `m : ℕ` and
`r ≥ 1`, $\int_0^1 \frac{x^m (\log x)^r}{1 + x^2}\,dx = \frac{1}{4^{r+1}}
\left(\psi^{(r)}\!\left(\frac{m+3}{4}\right) - \psi^{(r)}\!\left(\frac{m+1}{4}\right)\right)$.
-/
theorem integral_pow_mul_log_pow_div_one_add_sq (m : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∫ x in (0 : ℝ)..1, x ^ m * (Real.log x) ^ r / (1 + x ^ 2) =
      1 / (4 : ℝ) ^ (r + 1) *
        (polygamma r (((m : ℝ) + 3) / 4) - polygamma r (((m : ℝ) + 1) / 4)) := by
  have h := integral_rpow_mul_log_pow_div_one_add_sq
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : -1 < (m : ℝ)) hr
  rw [← h, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by rw [rpow_natCast]

/-- Closed form for $A(q, 1)$ ($q \ge 1$):
$\int_0^1 \frac{x (\log x)^q}{1 + x^2}\,dx = \frac{(-1)^q q!}{2^{1 + 2q}}
(2^q - 1)\,\mathrm{Re}\,\zeta(q + 1)$. -/
theorem integral_mul_log_pow_div_one_add_sq {q : ℕ} (hq : 1 ≤ q) :
    ∫ x in (0 : ℝ)..1, x * (Real.log x) ^ q / (1 + x ^ 2) =
      (-1 : ℝ) ^ q * (q.factorial : ℝ) / (2 : ℝ) ^ (1 + 2 * q) * ((2 : ℝ) ^ q - 1) *
        (riemannZeta (q + 1)).re := by
  have h := integral_pow_mul_log_pow_div_one_add_sq 1 hq
  simp only [pow_one, Nat.cast_one] at h
  rw [show ((1 : ℝ) + 3) / 4 = 1 by norm_num, show ((1 : ℝ) + 1) / 4 = 1 / 2 by norm_num] at h
  have hdup := two_pow_mul_polygamma_two_mul_of_pos hq (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hdup
  have hsum := hasSum_polygamma_of_pos hq zero_lt_one
  have hzeta := (Harmonic.hasSum_one_div_nat_add_one_pow (by omega : 2 ≤ q + 1)).mul_left
    ((-1 : ℝ) ^ (q + 1) * (q.factorial : ℝ))
  have hpoly1 : polygamma q 1 = (-1 : ℝ) ^ (q + 1) * (q.factorial : ℝ) *
      (riemannZeta ((q + 1 : ℕ) : ℂ)).re := by
    refine hsum.unique (hzeta.congr_fun fun k ↦ ?_)
    rw [add_comm (1 : ℝ) k]; ring
  have hcast : ((q + 1 : ℕ) : ℂ) = (q : ℂ) + 1 := by push_cast; rfl
  rw [hcast] at hpoly1
  have hdiff : polygamma q 1 - polygamma q (1 / 2) =
      -2 * ((2 : ℝ) ^ q - 1) * polygamma q 1 := by
    rw [pow_succ (2 : ℝ) q] at hdup
    linarith
  rw [h, hdiff, hpoly1]
  have h4 : (4 : ℝ) ^ (q + 1) = (2 : ℝ) ^ (2 * (q + 1)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4, show 2 * (q + 1) = 1 + (1 + 2 * q) by omega, pow_add (2 : ℝ) 1 (1 + 2 * q), pow_one,
    pow_succ (-1 : ℝ) q]
  have h2ne : (2 : ℝ) ^ (1 + 2 * q) ≠ 0 := by positivity
  field_simp [h2ne]

/-- Closed form for $B(2k + 1, 1)$ ($k \in \mathbb{N}$):
$\int_0^1 \frac{(\log x)^{2k + 1}}{1 + x^2}\,dx =
-(2k + 1)!\,\mathrm{Re}\,\beta(2k + 2)$. -/
theorem integral_log_pow_div_one_add_sq_odd_nat (k : ℕ) :
    ∫ x in (0 : ℝ)..1, (Real.log x) ^ (2 * k + 1) / (1 + x ^ 2) =
      -(((2 * k + 1).factorial : ℝ) *
        (PaperLib.DirichletBeta.dirichletBeta (2 * k + 2 : ℕ)).re) := by
  have h := integral_pow_mul_log_pow_div_one_add_sq 0 (by omega : 1 ≤ 2 * k + 1)
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h
  have hkol := polygamma_one_fourth_sub_polygamma_three_fourth (by omega : 1 ≤ k + 1)
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by omega] at hkol
  rw [h, show polygamma (2 * k + 1) (3 / 4) - polygamma (2 * k + 1) (1 / 4) =
      -(polygamma (2 * k + 1) (1 / 4) - polygamma (2 * k + 1) (3 / 4)) by ring, hkol,
    show (4 : ℝ) ^ (2 * k + 1 + 1) = 2 ^ (4 * (k + 1)) by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega]
  have hpow : (2 : ℝ) ^ (4 * (k + 1)) ≠ 0 := by positivity
  push_cast
  field_simp [hpow]

/-- Closed form for $B(2k, 1)$ ($k \ge 1$):
$\int_0^1 \frac{(\log x)^{2k}}{1 + x^2}\,dx =
(2k)!\,\mathrm{Re}\,\beta(2k + 1)$. -/
theorem integral_log_pow_div_one_add_sq_even_nat {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, (Real.log x) ^ (2 * k) / (1 + x ^ 2) =
      ((2 * k).factorial : ℝ) * (PaperLib.DirichletBeta.dirichletBeta (2 * k + 1 : ℕ)).re := by
  have h := integral_pow_mul_log_pow_div_one_add_sq 0 (by omega : 1 ≤ 2 * k)
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add] at h
  rw [h, polygamma_three_fourth_sub_polygamma_one_fourth_even hk]
  have hpow : (4 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hpow]

/-- Concrete unit-interval evaluation: $\int_0^1 \frac{\log x}{1 + x^2}\,dx = -G$. -/
theorem integral_log_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, Real.log x / (1 + x ^ 2) = -PaperLib.DirichletBeta.catalanConstant := by
  have h := integral_log_pow_div_one_add_sq_odd_nat 0
  simpa [PaperLib.DirichletBeta.catalanConstant_def] using h

/-- Concrete unit-interval evaluation:
$\int_0^1 \frac{x \log x}{1 + x^2}\,dx = -\frac{\pi^2}{48}$. -/
theorem integral_mul_log_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, x * Real.log x / (1 + x ^ 2) = -Real.pi ^ 2 / 48 := by
  have h := integral_mul_log_pow_div_one_add_sq (le_refl 1)
  norm_num [Nat.factorial, Harmonic.riemannZeta_two_re] at h
  rw [h]
  ring

/-- Concrete unit-interval evaluation:
$\int_0^1 \frac{(\log x)^2}{1 + x^2}\,dx = \frac{\pi^3}{16}$. -/
theorem integral_log_sq_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, (Real.log x) ^ 2 / (1 + x ^ 2) = Real.pi ^ 3 / 16 := by
  have h := integral_log_pow_div_one_add_sq_even_nat (le_refl 1)
  norm_num [Nat.factorial] at h
  rw [h, PaperLib.DirichletBeta.dirichletBeta_three_re]
  ring

/-- Concrete unit-interval evaluation:
$\int_0^1 \frac{x (\log x)^2}{1 + x^2}\,dx = \frac{3}{16}\,\mathrm{Re}\,\zeta(3)$. -/
theorem integral_mul_log_sq_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, x * (Real.log x) ^ 2 / (1 + x ^ 2) = 3 / 16 * (riemannZeta 3).re := by
  have h := integral_mul_log_pow_div_one_add_sq (q := 2) (by decide)
  norm_num [Nat.factorial] at h
  rw [h]

end UnitIntervalIntegrals

end Real
