/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Probability.CentralLimitTheorem.BenderFourier
public import PaperLib.Probability.CentralLimitTheorem.LocalLimitTransfer

/-!
# Bender's Local Limit Theorem for Real-Rooted Polynomials

This module proves compact Fourier inversion for row generating polynomials
`ProbabilityTheory.polyOfCoeff`, a uniform quantitative local limit discrepancy bound against the
standard normal density `ProbabilityTheory.gaussianPDFReal 0 1` via Harper's Bernoulli
factorization (`ProbabilityTheory.eq_C_eval_one_mul_bernoulliProd`), Bender's local and central
limit theorems for real-rooted and nonpositive real-rooted polynomial sequences whose variances
diverge to $+\infty$, and the De Moivre–Laplace asymptotic normality theorem for Pascal's triangle
$\binom{n}{k}$ via `ProbabilityTheory.binomialGenPoly n (1 / 2)`.

## Main results

- `ProbabilityTheory.normalizedProb_eq_fourierIntegral`,
  `ProbabilityTheory.mul_normalizedProb_eq_scaledCharIntegrand`: Fourier inversion formulas
  expressing `normalizedProb a n k` and $\sigma \cdot \mathrm{normalizedProb}(a, n, k)$ via
  `ProbabilityTheory.scaledCharIntegrand`.
- `ProbabilityTheory.abs_mul_normalizedProb_sub_gaussianPDFReal_le`: uniform local limit error
  bound comparing $\sigma p(n, k)$ against `ProbabilityTheory.gaussianPDFReal 0 1` for split
  nonnegative-coefficient row polynomials.
- `ProbabilityTheory.uniform_llt_int_of_splits`,
  `ProbabilityTheory.isAsymptoticallyNormalLLT_of_splits`,
  `ProbabilityTheory.isAsymptoticallyNormalCLT_of_splits`,
  `ProbabilityTheory.isAsymptoticallyNormal_of_splits`,
  `ProbabilityTheory.isAsymptoticallyNormalMatrix_of_splits`: Bender's local and central limit
  theorems for real-splitting nonnegative-coefficient polynomial sequences with
  $\sigma_n^2 \to +\infty$.
- `ProbabilityTheory.isAsymptoticallyNormalLLT_of_isNonposRealRooted`,
  `ProbabilityTheory.isAsymptoticallyNormalCLT_of_isNonposRealRooted`,
  `ProbabilityTheory.isAsymptoticallyNormal_of_isNonposRealRooted`,
  `ProbabilityTheory.isAsymptoticallyNormalMatrix_of_isNonposRealRooted`: specialization to
  nonpositive real-rooted polynomials (`Polynomial.IsNonposRealRooted`).
- `ProbabilityTheory.polyOfCoeff_choose`, `ProbabilityTheory.seqMean_choose`,
  `ProbabilityTheory.seqVariance_choose`, `ProbabilityTheory.isAsymptoticallyNormalMatrix_choose`:
  De Moivre–Laplace asymptotic normality for Pascal's triangle via
  `ProbabilityTheory.binomialGenPoly n (1 / 2)`.

## References

- E. A. Bender, *Central and local limit theorems applied to asymptotic enumeration*, J.
  Combinatorial Theory Ser. A **15** (1973), 91–111.
- L. H. Harper, *Stirling behavior is asymptotically normal*, Ann. Math. Statist. **38** (1967),
  410–414.
- E. R. Canfield, *Central and local limit theorems for the coefficients of polynomials of binomial
  type*, J. Combinatorial Theory Ser. A **23** (1977), 275–290.
* Huyile Liang, Yaling Wang, Yi Wang, *Analytic aspects of generalized central trinomial
  coefficients*, arXiv:2303.06922 (2023) (source licensed under CC BY 4.0).

## Tags

local limit theorem, central limit theorem, real-rooted polynomials, generating functions,
Fourier inversion, De Moivre-Laplace
-/

public section

namespace ProbabilityTheory

open Complex Filter MeasureTheory Polynomial Real

section FourierInversion

private lemma coeff_polyOfCoeff_nonneg {a : ℕ → ℕ → ℝ} {n : ℕ} (hcoeff : ∀ j ≤ n, 0 ≤ a n j)
    (j : ℕ) : 0 ≤ (polyOfCoeff a n).coeff j := by
  rw [coeff_polyOfCoeff]
  split_ifs with hj
  · exact hcoeff j hj
  · exact le_rfl

private lemma cexp_I_mul_int_mul_pi_eq (m : ℤ) :
    Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
      Complex.exp (Complex.I * (m : ℂ) * (-Real.pi : ℂ)) := by
  have h1 : Complex.I * (m : ℂ) * (Real.pi : ℂ) = (((m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 :
      Complex.I * (m : ℂ) * (-Real.pi : ℂ) = ((-((m : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp [Real.cos_neg, Real.sin_neg, Real.sin_int_mul_pi]

private lemma integral_cexp_I_mul_int (m : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [sub_neg_eq_add, two_mul]
  · set c : ℂ := Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using h1.cexp.div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [c]
    rw [Complex.ofReal_neg, cexp_I_mul_int_mul_pi_eq m, sub_self]

private lemma fourier_coeff_term_eq (a : ℕ → ℕ → ℝ) (n j : ℕ) (k : ℤ) :
    (1 / (2 * Real.pi : ℂ)) *
        ((a n j : ℂ) * (if (j : ℤ) - k = 0 then (2 * Real.pi : ℂ) else 0)) =
      if (j : ℤ) = k then (a n j : ℂ) else 0 := by
  by_cases hjk : (j : ℤ) = k
  · have hsub : (j : ℤ) - k = 0 := sub_eq_zero.mpr hjk
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h, ite_eq_left_iff.mpr fun h ↦ absurd hjk h]
    field_simp [hpi]
  · have hsub : (j : ℤ) - k ≠ 0 := sub_ne_zero.mpr hjk
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsub, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
    ring

private lemma integral_aeval_polyOfCoeff_mul_cexp (a : ℕ → ℕ → ℝ) (n : ℕ) (k : ℤ) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ t in (-Real.pi)..Real.pi,
          aeval (Complex.exp (Complex.I * (t : ℂ))) (polyOfCoeff a n) *
            Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) =
      if 0 ≤ k ∧ k ≤ (n : ℤ) then (a n k.toNat : ℂ) else 0 := by
  -- Step 1: Expand `polyOfCoeff a n` as a finite exponential sum.
  have hfun : (fun t : ℝ ↦
      aeval (Complex.exp (Complex.I * (t : ℂ))) (polyOfCoeff a n) *
        Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        (a n j : ℂ) * Complex.exp (Complex.I * (((j : ℤ) - k : ℤ) : ℂ) * (t : ℂ)) := by
    ext t
    rw [polyOfCoeff_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, aeval_C, RCLike.algebraMap_eq_ofReal, map_pow, aeval_X, mul_assoc,
      ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  -- Step 2: Integrate termwise using Fourier orthogonality on `[-π, π]`.
  rw [hfun, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_cexp_I_mul_int, Finset.mul_sum,
      fourier_coeff_term_eq]
    split_ifs with hk
    · have hmem : k.toNat ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single k.toNat]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Int.toNat_of_nonneg hk.1) h]
      · intro j _ hjk
        exact ite_eq_right_iff.mpr fun hjeq ↦ absurd (by omega : j = k.toNat) hjk
      · exact fun hnot ↦ absurd hmem hnot
    · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun hjk ↦ ?_
      rw [Finset.mem_range] at hj
      omega
  · intro j _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Fourier inversion formula for `ProbabilityTheory.normalizedProb a n k` on $[-\pi, \pi]$ for
any $k \in \mathbb{Z}$. -/
theorem normalizedProb_eq_fourierIntegral (a : ℕ → ℕ → ℝ) (n : ℕ) (k : ℤ) :
    (normalizedProb a n k : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t in (-Real.pi)..Real.pi,
          (aeval (Complex.exp (Complex.I * (t : ℂ))) (polyOfCoeff a n) /
              ((Polynomial.eval 1 (polyOfCoeff a n) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by
  have hdiv : (fun t : ℝ ↦
      (aeval (Complex.exp (Complex.I * (t : ℂ))) (polyOfCoeff a n) /
          ((Polynomial.eval 1 (polyOfCoeff a n) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ (((Polynomial.eval 1 (polyOfCoeff a n) : ℝ) : ℂ))⁻¹ *
        (aeval (Complex.exp (Complex.I * (t : ℂ))) (polyOfCoeff a n) *
          Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) := by
    ext t
    ring
  rw [hdiv, intervalIntegral.integral_const_mul, ← mul_assoc,
    mul_comm (1 / (2 * Real.pi : ℂ)), mul_assoc, integral_aeval_polyOfCoeff_mul_cexp,
    normalizedProb_def, ← eval_one_polyOfCoeff]
  split_ifs with hk
  · push_cast
    ring
  · simp

private lemma aeval_bernoulliFactor_mul_cexp (p t : ℝ) :
    aeval (Complex.exp (Complex.I * (t : ℂ))) (bernoulliFactor p) *
        Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) =
      bernoulliChar p t := by
  rw [bernoulliFactor_def, bernoulliChar_def, map_add, map_mul, aeval_C, aeval_C,
    RCLike.algebraMap_eq_ofReal, aeval_X, mul_comm]
  push_cast
  rfl

private lemma aeval_bernoulliProd_mul_cexp (L : List ℝ) (t : ℝ) :
    aeval (Complex.exp (Complex.I * (t : ℂ))) (bernoulliProd L) *
        Complex.exp (-Complex.I * (L.sum : ℂ) * (t : ℂ)) =
      bernoulliProdChar L t := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [bernoulliProd_cons, map_mul, List.sum_cons, bernoulliProdChar_cons, ← ih,
      ← aeval_bernoulliFactor_mul_cexp]
    have hexp : Complex.exp (-Complex.I * ((p + L.sum : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (-Complex.I * (p : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * (L.sum : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring

private lemma aeval_div_eval_one_mul_cexp_eq_bernoulliProdChar {P : ℝ[X]}
    (hsplit : P.Splits) (hcoeff : ∀ k, 0 ≤ P.coeff k) (h1 : 0 < P.eval 1) (k : ℤ) (t : ℝ) :
    (aeval (Complex.exp (Complex.I * (t : ℂ))) P / ((P.eval 1 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) =
      bernoulliProdChar (bernoulliParams P) t *
        Complex.exp (-Complex.I * (((k : ℝ) - polyMean P : ℝ) : ℂ) * (t : ℂ)) := by
  have h1c : ((P.eval 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have hnum : aeval (Complex.exp (Complex.I * (t : ℂ))) P =
      ((P.eval 1 : ℝ) : ℂ) *
        aeval (Complex.exp (Complex.I * (t : ℂ))) (bernoulliProd (bernoulliParams P)) := by
    conv_lhs => rw [eq_C_eval_one_mul_bernoulliProd hsplit hcoeff h1]
    simp [RCLike.algebraMap_eq_ofReal]
  have haeval : aeval (Complex.exp (Complex.I * (t : ℂ))) P / ((P.eval 1 : ℝ) : ℂ) =
      aeval (Complex.exp (Complex.I * (t : ℂ))) (bernoulliProd (bernoulliParams P)) := by
    rw [hnum, mul_div_cancel_left₀ _ h1c]
  have hexp : Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) =
      Complex.exp (-Complex.I * ((bernoulliParams P).sum : ℂ) * (t : ℂ)) *
        Complex.exp (-Complex.I * (((k : ℝ) - polyMean P : ℝ) : ℂ) * (t : ℂ)) := by
    rw [polyMean_eq_sum_bernoulliParams hsplit hcoeff h1, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [haeval, hexp, ← mul_assoc, aeval_bernoulliProd_mul_cexp]

/-- Scaled Fourier representation of $\sigma \cdot \mathrm{normalizedProb}(a, n, k)$ on
$[-\pi \sigma, \pi \sigma]$ for a split polynomial row `ProbabilityTheory.polyOfCoeff a n` with
nonnegative coefficients and positive row sum. -/
theorem mul_normalizedProb_eq_scaledCharIntegrand {a : ℕ → ℕ → ℝ} {n : ℕ}
    (hsplit : (polyOfCoeff a n).Splits) (hcoeff : ∀ j ≤ n, 0 ≤ a n j)
    (h1 : 0 < (polyOfCoeff a n).eval 1) {σ : ℝ} (hσ : 0 < σ) (k : ℤ) :
    ((σ * normalizedProb a n k : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ u in (-Real.pi * σ)..(Real.pi * σ),
          scaledCharIntegrand (bernoulliParams (polyOfCoeff a n)) σ
            (((k : ℝ) - seqMean a n) / σ) u := by
  have hfun : (fun u : ℝ ↦
      scaledCharIntegrand (bernoulliParams (polyOfCoeff a n)) σ
        (((k : ℝ) - seqMean a n) / σ) u) =
      fun u : ℝ ↦
        (aeval (Complex.exp (Complex.I * ((u / σ : ℝ) : ℂ))) (polyOfCoeff a n) /
            (((polyOfCoeff a n).eval 1 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * ((u / σ : ℝ) : ℂ)) := by
    ext u
    rw [aeval_div_eval_one_mul_cexp_eq_bernoulliProdChar hsplit (coeff_polyOfCoeff_nonneg hcoeff)
      h1 k (u / σ), scaledCharIntegrand_def, seqMean_def]
    congr 2
    have hσne : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    push_cast
    field_simp [hσne]
  rw [hfun]
  have hcomp := intervalIntegral.integral_comp_div
    (f := fun t : ℝ ↦
      (aeval (Complex.exp (Complex.I * (t : ℂ))) (polyOfCoeff a n) /
          (((polyOfCoeff a n).eval 1 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)))
    (a := -Real.pi * σ) (b := Real.pi * σ) hσ.ne'
  rw [mul_div_cancel_right₀ (-Real.pi) hσ.ne', mul_div_cancel_right₀ Real.pi hσ.ne',
    Complex.real_smul] at hcomp
  rw [hcomp, Complex.ofReal_mul, normalizedProb_eq_fourierIntegral]
  ring

end FourierInversion

section BenderLocalLimitTheorem

/-- Uniform bound on $|\sigma p(n, k) - \phi((k - \mu_n) / \sigma)|$ for all $k \in \mathbb{Z}$
when `ProbabilityTheory.polyOfCoeff a n` splits over $\mathbb{R}$, has nonnegative coefficients,
satisfies $\sigma_n^2 = \sigma^2 > 0$, and $0 \le R \le \sigma$. -/
theorem abs_mul_normalizedProb_sub_gaussianPDFReal_le {a : ℕ → ℕ → ℝ} {n : ℕ}
    (hsplit : (polyOfCoeff a n).Splits) (hcoeff : ∀ j ≤ n, 0 ≤ a n j)
    {σ R : ℝ} (hσ : 0 < σ) (hvar : seqVariance a n = σ ^ 2)
    (hR0 : 0 ≤ R) (hRσ : R ≤ σ) (k : ℤ) :
    |σ * normalizedProb a n k - gaussianPDFReal 0 1 (((k : ℝ) - seqMean a n) / σ)| ≤
      4 * R ^ 4 / σ +
        ((∫ u : ℝ, Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) -
          ∫ u in (-R)..R, Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) +
        ((∫ u : ℝ, Real.exp (-(1 / 2) * u ^ 2)) -
          ∫ u in (-R)..R, Real.exp (-(1 / 2) * u ^ 2)) := by
  -- Step 1: Extract positivity of `eval 1` and Harper's Bernoulli parameter list `L`.
  have hPcoeff : ∀ j, 0 ≤ (polyOfCoeff a n).coeff j := coeff_polyOfCoeff_nonneg hcoeff
  have hvar_pos : 0 < polyVariance (polyOfCoeff a n) := by
    rw [← seqVariance_def, hvar]
    exact sq_pos_of_pos hσ
  have h1 : 0 < (polyOfCoeff a n).eval 1 :=
    eval_one_pos_of_coeff_nonneg_of_polyVariance_pos hPcoeff hvar_pos
  set L := bernoulliParams (polyOfCoeff a n)
  set y := ((k : ℝ) - seqMean a n) / σ
  have hL : ∀ p ∈ L, 0 ≤ p ∧ p ≤ 1 := fun p hp ↦ mem_Icc_of_mem_bernoulliParams hPcoeff h1 hp
  have hLvar : (L.map fun p ↦ p * (1 - p)).sum = σ ^ 2 := by
    rw [← polyVariance_eq_sum_bernoulliParams hsplit hPcoeff h1, ← seqVariance_def]
    exact hvar
  -- Step 2: Express the discrepancy as a scaled Fourier integral difference and apply the bound.
  have hdiff_c : ((σ * normalizedProb a n k - gaussianPDFReal 0 1 y : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ((∫ u in (-Real.pi * σ)..(Real.pi * σ), scaledCharIntegrand L σ y u) -
          ∫ u : ℝ, gaussFourierIntegrand y u) := by
    rw [Complex.ofReal_sub, mul_normalizedProb_eq_scaledCharIntegrand hsplit hcoeff h1 hσ k,
      gaussianPDFReal_zero_one_eq_fourierIntegral y, ← mul_sub]
  have hnorm_eq : |σ * normalizedProb a n k - gaussianPDFReal 0 1 y| =
      ‖((σ * normalizedProb a n k - gaussianPDFReal 0 1 y : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hdiff_c, norm_mul]
  have h2pi_le : ‖(1 / (2 * Real.pi : ℂ))‖ ≤ 1 := by
    rw [show (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_one (mul_pos two_pos Real.pi_pos)]
    linarith [Real.two_le_pi]
  have htri := norm_intervalIntegral_scaledCharIntegrand_sub_integral_gauss_le
    hL hσ hLvar hR0 hRσ y
  nlinarith [norm_nonneg ((∫ u in (-Real.pi * σ)..(Real.pi * σ), scaledCharIntegrand L σ y u) -
    ∫ u : ℝ, gaussFourierIntegrand y u)]

/-- Integer-indexed uniform local limit theorem for real-rooted polynomial sequences with
nonnegative coefficients and $\sigma_n^2 \to +\infty$. -/
theorem uniform_llt_int_of_splits {a : ℕ → ℕ → ℝ}
    (hsplit : ∀ᶠ n in atTop, (polyOfCoeff a n).Splits)
    (hcoeff : ∀ᶠ n in atTop, ∀ k ≤ n, 0 ≤ a n k)
    (hvar : Tendsto (seqVariance a) atTop atTop) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ k : ℤ,
      |Real.sqrt (seqVariance a n) * normalizedProb a n k -
        gaussianPDFReal 0 1 (((k : ℝ) - seqMean a n) / Real.sqrt (seqVariance a n))| < ε := by
  intro ε hε
  -- Step 1: Choose `R > 0` so both Gaussian tail integrals are strictly below `ε / 3`.
  have ht_pi : ∀ᶠ R : ℝ in atTop,
      (∫ u : ℝ, Real.exp (-(2 / Real.pi ^ 2) * u ^ 2)) -
        ∫ u in (-R)..R, Real.exp (-(2 / Real.pi ^ 2) * u ^ 2) < ε / 3 :=
    (tendsto_order.mp (tendsto_integral_sub_intervalIntegral_exp_neg_mul_sq
      (by positivity : (0 : ℝ) < 2 / Real.pi ^ 2))).2 (ε / 3) (by positivity)
  have ht2 : ∀ᶠ R : ℝ in atTop,
      (∫ u : ℝ, Real.exp (-(1 / 2) * u ^ 2)) -
        ∫ u in (-R)..R, Real.exp (-(1 / 2) * u ^ 2) < ε / 3 :=
    (tendsto_order.mp (tendsto_integral_sub_intervalIntegral_exp_neg_mul_sq
      (by positivity : (0 : ℝ) < 1 / 2))).2 (ε / 3) (by positivity)
  obtain ⟨R, hRpos, hRpi, hR2⟩ := ((eventually_gt_atTop (0 : ℝ)).and (ht_pi.and ht2)).exists
  -- Step 2: Take `n` large enough that `σ > max R (12 * R ^ 4 / ε)` and apply the bound.
  have hσ_atTop : Tendsto (fun n ↦ Real.sqrt (seqVariance a n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hvar
  filter_upwards [hsplit, hcoeff, hσ_atTop.eventually_gt_atTop R,
    hσ_atTop.eventually_gt_atTop (12 * R ^ 4 / ε)] with n hsplit_n hcoeff_n hσR hσerr k
  set σ := Real.sqrt (seqVariance a n)
  have hσ_pos : 0 < σ := hRpos.trans hσR
  have hbd := abs_mul_normalizedProb_sub_gaussianPDFReal_le hsplit_n hcoeff_n hσ_pos
    (Real.sq_sqrt (seqVariance_nonneg hcoeff_n)).symm hRpos.le hσR.le k
  have hmid : 4 * R ^ 4 / σ < ε / 3 := by
    rw [div_lt_iff₀ hσ_pos]
    linarith [(div_lt_iff₀ hε).mp hσerr]
  linarith

/-- **Bender's Local Limit Theorem**: if $\{f_n(x)\}_{n \ge 0}$ is eventually a sequence of
real-rooted polynomials with nonnegative coefficients and variance $\sigma_n^2 \to +\infty$, then
$a(n, k)$ satisfies `ProbabilityTheory.IsAsymptoticallyNormalLLT` with mean
`ProbabilityTheory.seqMean a` and standard deviation `fun n ↦ Real.sqrt (seqVariance a n)`. -/
theorem isAsymptoticallyNormalLLT_of_splits {a : ℕ → ℕ → ℝ}
    (hsplit : ∀ᶠ n in atTop, (polyOfCoeff a n).Splits)
    (hcoeff : ∀ᶠ n in atTop, ∀ k ≤ n, 0 ≤ a n k)
    (hvar : Tendsto (seqVariance a) atTop atTop) :
    IsAsymptoticallyNormalLLT a (seqMean a) (fun n ↦ Real.sqrt (seqVariance a n)) := by
  rw [isAsymptoticallyNormalLLT_iff_forall_eps]
  intro ε hε
  -- Step 1: Obtain uniform integer-indexed convergence at tolerance `ε / 2` and large `σ`.
  have h_int := uniform_llt_int_of_splits hsplit hcoeff hvar (ε / 2) (half_pos hε)
  have hσ_large : ∀ᶠ n in atTop, 4 / ε < Real.sqrt (seqVariance a n) :=
    (Real.tendsto_sqrt_atTop.comp hvar).eventually_gt_atTop (4 / ε)
  filter_upwards [h_int, hσ_large] with n hn hσ x
  set σ := Real.sqrt (seqVariance a n)
  set μ := seqMean a n
  set k := ⌊μ + x * σ⌋
  have hσ_pos : 0 < σ := lt_trans (by positivity) hσ
  have h1 := hn k
  -- Step 2: Combine with the 2-Lipschitz bound on `gaussianPDFReal 0 1` at `(k - μ) / σ`.
  have hk_diff : |((k : ℝ) - μ) / σ - x| ≤ 1 / σ := by
    have h_sub : ((k : ℝ) - μ) / σ - x = ((k : ℝ) - (μ + x * σ)) / σ := by
      have hne : σ ≠ 0 := hσ_pos.ne'
      field_simp [hne]
      ring
    rw [h_sub, abs_div, abs_of_pos hσ_pos]
    refine div_le_div_of_nonneg_right ?_ hσ_pos.le
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (μ + x * σ), Int.lt_floor_add_one (μ + x * σ)]
  have hpdf_diff : |gaussianPDFReal 0 1 (((k : ℝ) - μ) / σ) - gaussianPDFReal 0 1 x| < ε / 2 := by
    have hle : |gaussianPDFReal 0 1 (((k : ℝ) - μ) / σ) - gaussianPDFReal 0 1 x| ≤ 2 / σ := by
      linarith [abs_gaussianPDFReal_zero_one_sub_le (((k : ℝ) - μ) / σ) x,
        show 2 * (1 / σ) = 2 / σ by ring]
    have hlt : 2 / σ < ε / 2 := by
      rw [div_lt_iff₀ hσ_pos]
      linarith [(div_lt_iff₀ hε).mp hσ]
    exact hle.trans_lt hlt
  linarith [abs_sub_le (σ * normalizedProb a n k) (gaussianPDFReal 0 1 (((k : ℝ) - μ) / σ))
    (gaussianPDFReal 0 1 x)]

/-- If the row polynomials of $a$ eventually split over $\mathbb{R}$, have eventually nonnegative
coefficients, and satisfy $\sigma_n^2 \to +\infty$, then $a$ satisfies
`ProbabilityTheory.IsAsymptoticallyNormalCLT`. -/
theorem isAsymptoticallyNormalCLT_of_splits {a : ℕ → ℕ → ℝ}
    (hsplit : ∀ᶠ n in atTop, (polyOfCoeff a n).Splits)
    (hcoeff : ∀ᶠ n in atTop, ∀ k ≤ n, 0 ≤ a n k)
    (hvar : Tendsto (seqVariance a) atTop atTop) :
    IsAsymptoticallyNormalCLT a (seqMean a) (fun n ↦ Real.sqrt (seqVariance a n)) :=
  (isAsymptoticallyNormalLLT_of_splits hsplit hcoeff hvar).isAsymptoticallyNormalCLT hcoeff

/-- If the row polynomials of $a$ eventually split over $\mathbb{R}$, have eventually nonnegative
coefficients, and satisfy $\sigma_n^2 \to +\infty$, then $a$ satisfies
`ProbabilityTheory.IsAsymptoticallyNormal`. -/
theorem isAsymptoticallyNormal_of_splits {a : ℕ → ℕ → ℝ}
    (hsplit : ∀ᶠ n in atTop, (polyOfCoeff a n).Splits)
    (hcoeff : ∀ᶠ n in atTop, ∀ k ≤ n, 0 ≤ a n k)
    (hvar : Tendsto (seqVariance a) atTop atTop) :
    IsAsymptoticallyNormal a (seqMean a) (fun n ↦ Real.sqrt (seqVariance a n)) :=
  (isAsymptoticallyNormalLLT_of_splits hsplit hcoeff hvar).isAsymptoticallyNormal hcoeff

/-- Matrix form of Bender's limit theorem for lower triangular arrays whose row polynomials
eventually split over $\mathbb{R}$, have eventually nonnegative coefficients, and have variances
tending to $+\infty$. -/
theorem isAsymptoticallyNormalMatrix_of_splits {a : ℕ → ℕ → ℝ}
    (htri : IsLowerTriangularMatrix a)
    (hsplit : ∀ᶠ n in atTop, (polyOfCoeff a n).Splits)
    (hcoeff : ∀ᶠ n in atTop, ∀ k ≤ n, 0 ≤ a n k)
    (hvar : Tendsto (seqVariance a) atTop atTop) :
    IsAsymptoticallyNormalMatrix a (seqMean a) (fun n ↦ Real.sqrt (seqVariance a n)) :=
  (isAsymptoticallyNormalLLT_of_splits hsplit hcoeff hvar).isAsymptoticallyNormalMatrix htri hcoeff

private lemma coeff_nonneg_of_isNonposRealRooted {f : ℝ[X]} (hf : f.IsNonposRealRooted)
    (k : ℕ) : 0 ≤ f.coeff k := by
  have hprod : ∀ s : Multiset ℝ, (∀ r ∈ s, r ≤ 0) →
      ∀ n, 0 ≤ (s.map fun r ↦ X - C r).prod.coeff n := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty =>
      intro n
      rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
      split_ifs <;> norm_num
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      refine coeff_mul_nonneg (fun n ↦ ?_) (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))
      have ha : a ≤ 0 := hs a (Multiset.mem_cons_self a t)
      rw [coeff_sub, coeff_X, coeff_C]
      split_ifs <;> linarith
  rw [hf.splits.eq_prod_roots]
  refine coeff_mul_nonneg (fun n ↦ ?_) (hprod f.roots fun r hr ↦ hf.root_le_zero hr) k
  rw [coeff_C]
  split_ifs <;> [exact hf.leadingCoeff_pos.le; exact le_rfl]

private lemma eventually_coeff_nonneg_of_isNonposRealRooted {a : ℕ → ℕ → ℝ}
    (hneg : ∀ᶠ n in atTop, (polyOfCoeff a n).IsNonposRealRooted) :
    ∀ᶠ n in atTop, ∀ k ≤ n, 0 ≤ a n k :=
  hneg.mono fun _ hn k hk ↦ by
    simpa only [coeff_polyOfCoeff_of_le hk] using coeff_nonneg_of_isNonposRealRooted hn k

/-- Specialization of Bender's local limit theorem to polynomial sequences that are eventually
nonpositive real-rooted (`Polynomial.IsNonposRealRooted`) with variance $\sigma_n^2 \to +\infty$.
-/
theorem isAsymptoticallyNormalLLT_of_isNonposRealRooted {a : ℕ → ℕ → ℝ}
    (hneg : ∀ᶠ n in atTop, (polyOfCoeff a n).IsNonposRealRooted)
    (hvar : Tendsto (seqVariance a) atTop atTop) :
    IsAsymptoticallyNormalLLT a (seqMean a) (fun n ↦ Real.sqrt (seqVariance a n)) :=
  isAsymptoticallyNormalLLT_of_splits (hneg.mono fun _ h ↦ h.splits)
    (eventually_coeff_nonneg_of_isNonposRealRooted hneg) hvar

/-- Specialization of Bender's central limit theorem to polynomial sequences that are eventually
nonpositive real-rooted (`Polynomial.IsNonposRealRooted`) with variance $\sigma_n^2 \to +\infty$.
-/
theorem isAsymptoticallyNormalCLT_of_isNonposRealRooted {a : ℕ → ℕ → ℝ}
    (hneg : ∀ᶠ n in atTop, (polyOfCoeff a n).IsNonposRealRooted)
    (hvar : Tendsto (seqVariance a) atTop atTop) :
    IsAsymptoticallyNormalCLT a (seqMean a) (fun n ↦ Real.sqrt (seqVariance a n)) :=
  isAsymptoticallyNormalCLT_of_splits (hneg.mono fun _ h ↦ h.splits)
    (eventually_coeff_nonneg_of_isNonposRealRooted hneg) hvar

/-- Specialization of Bender's combined local and central limit theorem to polynomial sequences that
are eventually nonpositive real-rooted (`Polynomial.IsNonposRealRooted`) with variance
$\sigma_n^2 \to +\infty$. -/
theorem isAsymptoticallyNormal_of_isNonposRealRooted {a : ℕ → ℕ → ℝ}
    (hneg : ∀ᶠ n in atTop, (polyOfCoeff a n).IsNonposRealRooted)
    (hvar : Tendsto (seqVariance a) atTop atTop) :
    IsAsymptoticallyNormal a (seqMean a) (fun n ↦ Real.sqrt (seqVariance a n)) :=
  isAsymptoticallyNormal_of_splits (hneg.mono fun _ h ↦ h.splits)
    (eventually_coeff_nonneg_of_isNonposRealRooted hneg) hvar

/-- Matrix form of Bender's theorem for lower triangular arrays whose row polynomials are
eventually nonpositive real-rooted (`Polynomial.IsNonposRealRooted`) with variance
$\sigma_n^2 \to +\infty$. -/
theorem isAsymptoticallyNormalMatrix_of_isNonposRealRooted {a : ℕ → ℕ → ℝ}
    (htri : IsLowerTriangularMatrix a)
    (hneg : ∀ᶠ n in atTop, (polyOfCoeff a n).IsNonposRealRooted)
    (hvar : Tendsto (seqVariance a) atTop atTop) :
    IsAsymptoticallyNormalMatrix a (seqMean a) (fun n ↦ Real.sqrt (seqVariance a n)) :=
  isAsymptoticallyNormalMatrix_of_splits htri (hneg.mono fun _ h ↦ h.splits)
    (eventually_coeff_nonneg_of_isNonposRealRooted hneg) hvar

end BenderLocalLimitTheorem

section DeMoivreLaplace

/-- The row generating polynomial of Pascal's triangle $\binom{n}{k}$ equals
$2^n B_{n, 1/2}(X)$. -/
lemma polyOfCoeff_choose (n : ℕ) :
    polyOfCoeff (fun m k ↦ (Nat.choose m k : ℝ)) n =
      C ((2 : ℝ) ^ n) * binomialGenPoly n (1 / 2) := by
  ext k
  rw [coeff_polyOfCoeff, coeff_C_mul, coeff_binomialGenPoly]
  split_ifs with hk
  · have hpow : (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (n - k) = ((2 : ℝ) ^ n)⁻¹ := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hk, one_div,
        inv_pow]
    rw [mul_assoc, hpow, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)),
      mul_one]
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hk)]
    simp

private lemma isNonposRealRooted_polyOfCoeff_choose (n : ℕ) :
    (polyOfCoeff (fun m k ↦ (Nat.choose m k : ℝ)) n).IsNonposRealRooted := by
  have hfac : (bernoulliFactor (1 / 2 : ℝ)).IsNonposRealRooted := by
    rw [bernoulliFactor_def, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      show C (1 / 2 : ℝ) + C (1 / 2 : ℝ) * X = C (1 / 2 : ℝ) * (X + 1) by
        rw [mul_add, mul_one, add_comm]]
    exact isNonposRealRooted_mul (isNonposRealRooted_C_of_pos (by norm_num))
      isNonposRealRooted_X_add_one
  have hpow : ∀ m : ℕ, (binomialGenPoly m (1 / 2)).IsNonposRealRooted := by
    intro m
    induction m with
    | zero => simp [binomialGenPoly_def]
    | succ m ih =>
      rw [binomialGenPoly_def, pow_succ']
      exact isNonposRealRooted_mul hfac (by rwa [← binomialGenPoly_def])
  rw [polyOfCoeff_choose]
  exact isNonposRealRooted_mul (isNonposRealRooted_C_of_pos (pow_pos two_pos n)) (hpow n)

/-- The sequence mean of Pascal's triangle $\binom{n}{k}$ is $n / 2$. -/
lemma seqMean_choose (n : ℕ) :
    seqMean (fun m k ↦ (Nat.choose m k : ℝ)) n = (n : ℝ) / 2 := by
  rw [seqMean_def, polyOfCoeff_choose, polyMean_C_mul (pow_ne_zero n two_ne_zero),
    polyMean_binomialGenPoly]
  ring

/-- The sequence variance of Pascal's triangle $\binom{n}{k}$ is $n / 4$. -/
lemma seqVariance_choose (n : ℕ) :
    seqVariance (fun m k ↦ (Nat.choose m k : ℝ)) n = (n : ℝ) / 4 := by
  rw [seqVariance_def, polyOfCoeff_choose, polyVariance_C_mul (pow_ne_zero n two_ne_zero),
    polyVariance_binomialGenPoly]
  ring

/-- **De Moivre–Laplace asymptotic normality**: Pascal's triangle $a(n, k) = \binom{n}{k}$ is an
asymptotically normal lower triangular matrix with mean $n / 2$ and standard deviation
$\sqrt{n / 4}$. -/
theorem isAsymptoticallyNormalMatrix_choose :
    IsAsymptoticallyNormalMatrix (fun n k ↦ (Nat.choose n k : ℝ))
      (fun n ↦ (n : ℝ) / 2) (fun n ↦ Real.sqrt ((n : ℝ) / 4)) := by
  have htri : IsLowerTriangularMatrix (fun n k ↦ (Nat.choose n k : ℝ)) := by
    rw [isLowerTriangularMatrix_iff]
    intro _ _ hnk
    simp [Nat.choose_eq_zero_of_lt hnk]
  have hvar_eq : seqVariance (fun n k ↦ (Nat.choose n k : ℝ)) = fun n : ℕ ↦ (n : ℝ) / 4 :=
    funext seqVariance_choose
  have hvar : Tendsto (seqVariance (fun n k ↦ (Nat.choose n k : ℝ))) atTop atTop := by
    rw [hvar_eq]
    exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have hmat := isAsymptoticallyNormalMatrix_of_isNonposRealRooted htri
    (Eventually.of_forall isNonposRealRooted_polyOfCoeff_choose) hvar
  have hmean : seqMean (fun n k ↦ (Nat.choose n k : ℝ)) = fun n : ℕ ↦ (n : ℝ) / 2 :=
    funext seqMean_choose
  have hstd : (fun n : ℕ ↦ Real.sqrt (seqVariance (fun n k ↦ (Nat.choose n k : ℝ)) n)) =
      fun n : ℕ ↦ Real.sqrt ((n : ℝ) / 4) :=
    funext fun n ↦ congrArg Real.sqrt (seqVariance_choose n)
  rwa [hmean, hstd] at hmat

end DeMoivreLaplace

end ProbabilityTheory
