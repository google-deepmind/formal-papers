/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.ExpRationalOrder
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import PaperLib.NumericalAnalysis.Approximation.PadeGauss

/-!
# Mixed-Order Exponential Padé Approximants and Ehle's $A$-Stability Theorem

Factorially scaled $[L/M]$ exponential Padé polynomials `Polynomial.scaledPadeExpNum` and
`Polynomial.scaledPadeExpDenom`, convexly blended mixed-order Padé polynomials
`Polynomial.mixedPadeExpNum` and `Polynomial.mixedPadeExpDenom`, order-of-accuracy drop
characterizations ($L + M$ vs $2M$ at $\alpha = 1$), exact even energy identities along the
imaginary axis, and Ehle's theorem establishing $A$-stability throughout $1 \le M$,
$M - 2 \le L \le M$, and $\alpha \in [0, 1]$, together with the high-frequency limit $(-1)^M \alpha$
and sharpness counterexamples at $(L, M) = (0, 3)$. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Polynomial.scaledPadeExpNum`, `Polynomial.scaledPadeExpDenom`: factorially normalized $[L/M]$
  exponential Padé numerator and denominator polynomials in $\mathbb{Q}[X]$.
* `Polynomial.mixedPadeExpNum`, `Polynomial.mixedPadeExpDenom`: convexly blended mixed-order
  Padé numerator and denominator polynomials in $\mathbb{R}[X]$.

## Main results

* `Polynomial.isExpRationalOrder_mixedPadeExp`, `Polynomial.isExpRationalOrder_mixedPadeExp_one`,
  `Polynomial.not_isExpRationalOrder_mixedPadeExp_succ`: order-of-accuracy characterization ($L + M$
  generically vs. $2M$ at $\alpha = 1$) and sharpness of the order drop.
* `Polynomial.mixedPadeExpDenom_mul_comp_sub`,
  `Polynomial.norm_sq_aeval_imag_mixedPadeExpDenom_sub`: even polynomial energy identity and
  imaginary-axis dissipation identity $(1 - \alpha^2) y^{2M}$.
* `Polynomial.aeval_mixedPadeExpDenom_ne_zero`, `Polynomial.tendsto_mixedPadeExp_cobounded`,
  `Polynomial.isAStableAmplification_mixedPadeExp`: Ehle's $A$-stability theorem for mixed-order
  Padé approximants ($1 \le M$, $M - 2 \le L \le M$, $\alpha \in [0, 1]$), left-half-plane
  zero-freeness of $Q_{L,M;\alpha}$, and the high-frequency limit $(-1)^M \alpha$.
* `Polynomial.not_isAStableAmplification_mixedPadeExp_zero_three`,
  `Polynomial.exists_isAStableAmplification_mixedPadeExp`,
  `Polynomial.exists_not_isAStableAmplification_mixedPadeExp`: non-vacuity witness at
  $(L, M, \alpha) = (1, 2, 1 / 2)$ and sharpness counterexamples at $(L, M) = (0, 3)$.

## References

* B. L. Ehle, *$A$-Stable Methods and Padé Approximations to the Exponential*, SIAM J. Math. Anal.
  **4** (1973), 671–680, doi:10.1137/0504057.
* G. Wanner, E. Hairer, and S. P. Nørsett, *Order stars and stability theorems*, BIT Numerical
  Mathematics **18** (1978), 475–489, doi:10.1007/bf01932026.
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd rev. ed., Springer Series in Computational Mathematics
  **14**, Springer-Verlag, Berlin, 1996, doi:10.1007/978-3-642-05221-7, ISBN 978-3-540-60452-5.
* G. A. Baker Jr. and P. Graves-Morris, *Padé Approximants*, 2nd ed., Encyclopedia of Mathematics
  and its Applications **59**, Cambridge University Press, 1996, doi:10.1017/cbo9780511530074,
  ISBN 978-0-521-45007-2.
* Chongmin Song, Xiaoran Zhang, Sascha Eisenträger, Ankit Ankit, *High-order implicit time
  integration scheme with controllable numerical dissipation based on mixed-order Padé
  expansions*, arXiv:2206.04183 (2022) (source licensed under CC BY 4.0).

## Tags

Pade approximation, A-stability, Ehle theorem, exponential rational approximation, numerical ODEs
-/

public section

open scoped Nat Polynomial Topology

namespace Polynomial

open PaperLib.NumericalAnalysis.Approximation

/-! ### Scaled and Mixed-Order Exponential Padé Polynomials -/

section MixedPadeDefs

/-- Factorially normalized $[L/M]$ exponential Padé numerator
$P_{L/M}(X) = \frac{(M+L)!}{L!} p_{L,M}(X) \in \mathbb{Q}[X]$. -/
@[expose] noncomputable def scaledPadeExpNum (L M : ℕ) : ℚ[X] :=
  C (((M + L)! / L ! : ℕ) : ℚ) * padeExpNum L M

/-- Factorially normalized $[L/M]$ exponential Padé denominator
$Q_{L/M}(X) = \frac{(M+L)!}{L!} q_{L,M}(X) \in \mathbb{Q}[X]$. -/
@[expose] noncomputable def scaledPadeExpDenom (L M : ℕ) : ℚ[X] :=
  C (((M + L)! / L ! : ℕ) : ℚ) * padeExpDenom L M

/-- Definitional expansion of `Polynomial.scaledPadeExpNum`. -/
theorem scaledPadeExpNum_def (L M : ℕ) :
    scaledPadeExpNum L M = C (((M + L)! / L ! : ℕ) : ℚ) * padeExpNum L M := rfl

/-- Definitional expansion of `Polynomial.scaledPadeExpDenom`. -/
theorem scaledPadeExpDenom_def (L M : ℕ) :
    scaledPadeExpDenom L M = C (((M + L)! / L ! : ℕ) : ℚ) * padeExpDenom L M := rfl

private lemma cast_factorial_add_div_factorial (L M : ℕ) :
    (((M + L)! / L ! : ℕ) : ℚ) = ((M + L)! : ℚ) / (L ! : ℚ) := by
  rw [Nat.cast_div (Nat.factorial_dvd_factorial (Nat.le_add_left L M))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))]

private lemma cast_factorial_add_div_factorial_pos (L M : ℕ) :
    (0 : ℚ) < (((M + L)! / L ! : ℕ) : ℚ) := by
  rw [cast_factorial_add_div_factorial]
  positivity

private lemma cast_factorial_add_div_factorial_pos_real (L M : ℕ) :
    (0 : ℝ) < algebraMap ℚ ℝ (((M + L)! / L ! : ℕ) : ℚ) :=
  (Rat.cast_pos (K := ℝ)).mpr (cast_factorial_add_div_factorial_pos L M)

/-- Explicit coefficient formula for `Polynomial.scaledPadeExpNum`. -/
theorem coeff_scaledPadeExpNum (L M j : ℕ) :
    (scaledPadeExpNum L M).coeff j =
      if j ≤ L then ((M + L - j)! : ℚ) / ((j ! : ℚ) * ((L - j)! : ℚ)) else 0 := by
  rw [scaledPadeExpNum_def, coeff_C_mul, coeff_padeExpNum, padeExpOmega_def,
    cast_factorial_add_div_factorial]
  split_ifs with hj
  · have hch : (L.choose j : ℚ) * (j ! : ℚ) * ((L - j)! : ℚ) = (L ! : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
    have hjf : (j ! : ℚ) ≠ 0 := by positivity
    have hLjf : ((L - j)! : ℚ) ≠ 0 := by positivity
    have hLf : (L ! : ℚ) ≠ 0 := by positivity
    have hMLf : ((M + L)! : ℚ) ≠ 0 := by positivity
    field_simp [hLf, hMLf, hjf, hLjf]
    rw [← hch]
  · simp

/-- Explicit coefficient formula for `Polynomial.scaledPadeExpDenom`. -/
theorem coeff_scaledPadeExpDenom (L M j : ℕ) :
    (scaledPadeExpDenom L M).coeff j =
      if j ≤ M then
        (-1 : ℚ) ^ j * ((M ! : ℚ) / (L ! : ℚ)) *
          (((M + L - j)! : ℚ) / ((j ! : ℚ) * ((M - j)! : ℚ)))
      else 0 := by
  rw [scaledPadeExpDenom_def, coeff_C_mul, coeff_padeExpDenom, padeExpOmega_def,
    cast_factorial_add_div_factorial]
  split_ifs with hj
  · have hch : (M.choose j : ℚ) * (j ! : ℚ) * ((M - j)! : ℚ) = (M ! : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
    have hjf : (j ! : ℚ) ≠ 0 := by positivity
    have hMjf : ((M - j)! : ℚ) ≠ 0 := by positivity
    have hLf : (L ! : ℚ) ≠ 0 := by positivity
    have hLMf : ((L + M)! : ℚ) ≠ 0 := by positivity
    rw [show M + L - j = L + M - j by omega, show M + L = L + M by omega]
    field_simp [hLMf, hLf, hjf, hMjf]
    rw [← hch]
  · simp

/-- Evaluation of `Polynomial.scaledPadeExpNum L M` at `0`. -/
@[simp] theorem eval_zero_scaledPadeExpNum (L M : ℕ) :
    (scaledPadeExpNum L M).eval 0 = (((M + L)! / L ! : ℕ) : ℚ) := by
  rw [scaledPadeExpNum_def, eval_mul, eval_C, eval_zero_padeExpNum, mul_one]

/-- Evaluation of `Polynomial.scaledPadeExpDenom L M` at `0`. -/
@[simp] theorem eval_zero_scaledPadeExpDenom (L M : ℕ) :
    (scaledPadeExpDenom L M).eval 0 = (((M + L)! / L ! : ℕ) : ℚ) := by
  rw [scaledPadeExpDenom_def, eval_mul, eval_C, eval_zero_padeExpDenom, mul_one]

/-- Top degree-$M$ coefficient of `Polynomial.scaledPadeExpDenom L M`, equal to $(-1)^M$. -/
@[simp] theorem coeff_M_scaledPadeExpDenom (L M : ℕ) :
    (scaledPadeExpDenom L M).coeff M = (-1 : ℚ) ^ M := by
  rw [coeff_scaledPadeExpDenom, ite_eq_left le_rfl]
  have hLf : (L ! : ℚ) ≠ 0 := by positivity
  have hMf : (M ! : ℚ) ≠ 0 := by positivity
  rw [Nat.sub_self, Nat.add_sub_cancel_left, Nat.factorial_zero, Nat.cast_one, mul_one]
  field_simp [hLf, hMf]

/-- Degree of `Polynomial.scaledPadeExpNum L M`, equal to `L`. -/
@[simp] theorem natDegree_scaledPadeExpNum (L M : ℕ) : (scaledPadeExpNum L M).natDegree = L := by
  rw [scaledPadeExpNum_def, natDegree_C_mul (cast_factorial_add_div_factorial_pos L M).ne',
    natDegree_padeExpNum]

/-- Degree of `Polynomial.scaledPadeExpDenom L M`, equal to `M`. -/
@[simp] theorem natDegree_scaledPadeExpDenom (L M : ℕ) :
    (scaledPadeExpDenom L M).natDegree = M := by
  rw [scaledPadeExpDenom_def, natDegree_C_mul (cast_factorial_add_div_factorial_pos L M).ne',
    natDegree_padeExpDenom]

/-- Diagonal reflection symmetry $Q_{M,M}(-X) = P_{M,M}(X)$ in $\mathbb{Q}[X]$. -/
theorem scaledPadeExpDenom_diag_comp_neg_X (M : ℕ) :
    (scaledPadeExpDenom M M).comp (-X) = scaledPadeExpNum M M := by
  rw [scaledPadeExpDenom_def, mul_comp, C_comp, padeExpDenom_comp_neg_X, scaledPadeExpNum_def]

/-- Diagonal reflection symmetry $P_{M,M}(-X) = Q_{M,M}(X)$ in $\mathbb{Q}[X]$. -/
theorem scaledPadeExpNum_diag_comp_neg_X (M : ℕ) :
    (scaledPadeExpNum M M).comp (-X) = scaledPadeExpDenom M M := by
  rw [scaledPadeExpNum_def, mul_comp, C_comp, padeExpNum_comp_neg_X, scaledPadeExpDenom_def]

/-- Mixed-order Padé numerator polynomial
$P_{L,M;\alpha}(X) = \alpha P_{M/M}(X) + (1 - \alpha) P_{L/M}(X) \in \mathbb{R}[X]$. -/
@[expose] noncomputable def mixedPadeExpNum (L M : ℕ) (α : ℝ) : ℝ[X] :=
  C α * (scaledPadeExpNum M M).map (algebraMap ℚ ℝ) +
    C (1 - α) * (scaledPadeExpNum L M).map (algebraMap ℚ ℝ)

/-- Mixed-order Padé denominator polynomial
$Q_{L,M;\alpha}(X) = \alpha Q_{M/M}(X) + (1 - \alpha) Q_{L/M}(X) \in \mathbb{R}[X]$. -/
@[expose] noncomputable def mixedPadeExpDenom (L M : ℕ) (α : ℝ) : ℝ[X] :=
  C α * (scaledPadeExpDenom M M).map (algebraMap ℚ ℝ) +
    C (1 - α) * (scaledPadeExpDenom L M).map (algebraMap ℚ ℝ)

/-- Definitional expansion of `Polynomial.mixedPadeExpNum`. -/
theorem mixedPadeExpNum_def (L M : ℕ) (α : ℝ) :
    mixedPadeExpNum L M α =
      C α * (scaledPadeExpNum M M).map (algebraMap ℚ ℝ) +
        C (1 - α) * (scaledPadeExpNum L M).map (algebraMap ℚ ℝ) := rfl

/-- Definitional expansion of `Polynomial.mixedPadeExpDenom`. -/
theorem mixedPadeExpDenom_def (L M : ℕ) (α : ℝ) :
    mixedPadeExpDenom L M α =
      C α * (scaledPadeExpDenom M M).map (algebraMap ℚ ℝ) +
        C (1 - α) * (scaledPadeExpDenom L M).map (algebraMap ℚ ℝ) := rfl

/-- Specialization of `Polynomial.mixedPadeExpNum` at $\alpha = 1$. -/
@[simp] theorem mixedPadeExpNum_one (L M : ℕ) :
    mixedPadeExpNum L M 1 = (scaledPadeExpNum M M).map (algebraMap ℚ ℝ) := by
  simp [mixedPadeExpNum_def]

/-- Specialization of `Polynomial.mixedPadeExpDenom` at $\alpha = 1$. -/
@[simp] theorem mixedPadeExpDenom_one (L M : ℕ) :
    mixedPadeExpDenom L M 1 = (scaledPadeExpDenom M M).map (algebraMap ℚ ℝ) := by
  simp [mixedPadeExpDenom_def]

/-- Specialization of `Polynomial.mixedPadeExpNum` at $\alpha = 0$. -/
@[simp] theorem mixedPadeExpNum_zero (L M : ℕ) :
    mixedPadeExpNum L M 0 = (scaledPadeExpNum L M).map (algebraMap ℚ ℝ) := by
  simp [mixedPadeExpNum_def]

/-- Specialization of `Polynomial.mixedPadeExpDenom` at $\alpha = 0$. -/
@[simp] theorem mixedPadeExpDenom_zero (L M : ℕ) :
    mixedPadeExpDenom L M 0 = (scaledPadeExpDenom L M).map (algebraMap ℚ ℝ) := by
  simp [mixedPadeExpDenom_def]

/-- Diagonal specialization $L = M$ of `Polynomial.mixedPadeExpNum`. -/
@[simp] theorem mixedPadeExpNum_diag (M : ℕ) (α : ℝ) :
    mixedPadeExpNum M M α = (scaledPadeExpNum M M).map (algebraMap ℚ ℝ) := by
  rw [mixedPadeExpNum_def, ← add_mul, ← C_add, add_sub_cancel, map_one, one_mul]

/-- Diagonal specialization $L = M$ of `Polynomial.mixedPadeExpDenom`. -/
@[simp] theorem mixedPadeExpDenom_diag (M : ℕ) (α : ℝ) :
    mixedPadeExpDenom M M α = (scaledPadeExpDenom M M).map (algebraMap ℚ ℝ) := by
  rw [mixedPadeExpDenom_def, ← add_mul, ← C_add, add_sub_cancel, map_one, one_mul]

/-- Coefficient formula for `Polynomial.mixedPadeExpNum` as an $\alpha$-weighted combination of
diagonal $[M/M]$ and $[L/M]$ scaled Padé numerator coefficients. -/
theorem coeff_mixedPadeExpNum (L M : ℕ) (α : ℝ) (j : ℕ) :
    (mixedPadeExpNum L M α).coeff j =
      α * ((scaledPadeExpNum M M).coeff j : ℝ) +
        (1 - α) * ((scaledPadeExpNum L M).coeff j : ℝ) := by
  simp only [mixedPadeExpNum_def, coeff_add, coeff_C_mul, coeff_map]
  rfl

/-- Coefficient formula for `Polynomial.mixedPadeExpDenom` as an $\alpha$-weighted combination of
diagonal $[M/M]$ and $[L/M]$ scaled Padé denominator coefficients. -/
theorem coeff_mixedPadeExpDenom (L M : ℕ) (α : ℝ) (j : ℕ) :
    (mixedPadeExpDenom L M α).coeff j =
      α * ((scaledPadeExpDenom M M).coeff j : ℝ) +
        (1 - α) * ((scaledPadeExpDenom L M).coeff j : ℝ) := by
  simp only [mixedPadeExpDenom_def, coeff_add, coeff_C_mul, coeff_map]
  rfl

/-- Top degree-$M$ coefficient of `Polynomial.mixedPadeExpDenom L M α`, equal to $(-1)^M$. -/
@[simp] theorem coeff_M_mixedPadeExpDenom (L M : ℕ) (α : ℝ) :
    (mixedPadeExpDenom L M α).coeff M = (-1 : ℝ) ^ M := by
  rw [coeff_mixedPadeExpDenom, coeff_M_scaledPadeExpDenom, coeff_M_scaledPadeExpDenom]
  push_cast
  ring

/-- Degree of `Polynomial.mixedPadeExpDenom L M α`, identically equal to `M`. -/
@[simp] theorem natDegree_mixedPadeExpDenom (L M : ℕ) (α : ℝ) :
    (mixedPadeExpDenom L M α).natDegree = M := by
  have hle : (mixedPadeExpDenom L M α).natDegree ≤ M := by
    rw [mixedPadeExpDenom_def]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
      refine (natDegree_C_mul_le _ _).trans ?_ <;>
      simp [natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
  refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
  rw [coeff_M_mixedPadeExpDenom]
  exact pow_ne_zero M (by norm_num)

/-- When $L < M$, the degree-$M$ coefficient of `Polynomial.mixedPadeExpNum L M α` equals $\alpha$.
-/
theorem coeff_M_mixedPadeExpNum_of_lt {L M : ℕ} (hLM : L < M) (α : ℝ) :
    (mixedPadeExpNum L M α).coeff M = α := by
  rw [coeff_mixedPadeExpNum, coeff_scaledPadeExpNum, ite_eq_left le_rfl,
    coeff_scaledPadeExpNum, ite_eq_right (not_le_of_gt hLM)]
  rw [Nat.sub_self, Nat.factorial_zero, Nat.add_sub_cancel]
  simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)]

/-- Whenever $L \le M$, `Polynomial.mixedPadeExpNum L M α` has degree at most $M$. -/
theorem natDegree_mixedPadeExpNum_le {L M : ℕ} (hLM : L ≤ M) (α : ℝ) :
    (mixedPadeExpNum L M α).natDegree ≤ M := by
  rw [mixedPadeExpNum_def]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
    refine (natDegree_C_mul_le _ _).trans ?_ <;>
    simp [natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective, hLM]

/-- When $L < M$ and $\alpha \neq 0$, `Polynomial.mixedPadeExpNum L M α` has exact degree $M$. -/
theorem natDegree_mixedPadeExpNum_of_lt {L M : ℕ} (hLM : L < M) {α : ℝ} (hα : α ≠ 0) :
    (mixedPadeExpNum L M α).natDegree = M := by
  refine le_antisymm (natDegree_mixedPadeExpNum_le hLM.le α) (le_natDegree_of_ne_zero ?_)
  rwa [coeff_M_mixedPadeExpNum_of_lt hLM α]

/-- Value at $0$ of `Polynomial.mixedPadeExpNum L M α`, equal to
$\alpha \frac{(2M)!}{M!} + (1 - \alpha) \frac{(M + L)!}{L!}$. -/
theorem eval_zero_mixedPadeExpNum (L M : ℕ) (α : ℝ) :
    (mixedPadeExpNum L M α).eval 0 =
      α * (((2 * M)! / M ! : ℕ) : ℝ) + (1 - α) * (((M + L)! / L ! : ℕ) : ℝ) := by
  rw [mixedPadeExpNum_def, eval_add, eval_mul, eval_mul, eval_C, eval_C,
    ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map, coeff_map,
    coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_zero_scaledPadeExpNum,
    eval_zero_scaledPadeExpNum]
  push_cast
  rw [two_mul]

/-- Value at $0$ of `Polynomial.mixedPadeExpDenom L M α`, equal to
$\alpha \frac{(2M)!}{M!} + (1 - \alpha) \frac{(M + L)!}{L!}$. -/
theorem eval_zero_mixedPadeExpDenom (L M : ℕ) (α : ℝ) :
    (mixedPadeExpDenom L M α).eval 0 =
      α * (((2 * M)! / M ! : ℕ) : ℝ) + (1 - α) * (((M + L)! / L ! : ℕ) : ℝ) := by
  rw [mixedPadeExpDenom_def, eval_add, eval_mul, eval_mul, eval_C, eval_C,
    ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map, coeff_map,
    coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_zero_scaledPadeExpDenom,
    eval_zero_scaledPadeExpDenom]
  push_cast
  rw [two_mul]

/-- Positivity of $Q_{L,M;\alpha}(0)$ for every convex parameter $\alpha \in [0, 1]$. -/
theorem eval_zero_mixedPadeExpDenom_pos (L M : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 < (mixedPadeExpDenom L M α).eval 0 := by
  rw [eval_zero_mixedPadeExpDenom]
  have h1 : (0 : ℝ) < (((2 * M)! / M ! : ℕ) : ℝ) := by
    rw [two_mul]
    exact_mod_cast cast_factorial_add_div_factorial_pos M M
  have h2 : (0 : ℝ) < (((M + L)! / L ! : ℕ) : ℝ) := by
    exact_mod_cast cast_factorial_add_div_factorial_pos L M
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  by_cases hαz : α = 0
  · subst hαz; simpa using h2
  · have hpos1 : 0 < α * (((2 * M)! / M ! : ℕ) : ℝ) :=
      mul_pos (lt_of_le_of_ne hα0 (Ne.symm hαz)) h1
    have hnonneg2 : 0 ≤ (1 - α) * (((M + L)! / L ! : ℕ) : ℝ) := mul_nonneg h1α h2.le
    linarith

private lemma isExpRationalOrder_scaledPadeExp (k m : ℕ) :
    IsExpRationalOrder ((scaledPadeExpNum k m).map (algebraMap ℚ ℝ))
      ((scaledPadeExpDenom k m).map (algebraMap ℚ ℝ)) (k + m) := by
  simp only [scaledPadeExpNum_def, scaledPadeExpDenom_def, Polynomial.map_mul, Polynomial.map_C]
  rw [isExpRationalOrder_C_mul (cast_factorial_add_div_factorial_pos_real k m).ne']
  exact isExpRationalOrder_padeExp k m

private lemma mixedPadeExp_powerSeries_split (L M : ℕ) (α : ℝ) :
    ((mixedPadeExpDenom L M α : PowerSeries ℝ) * PowerSeries.exp ℝ -
        (mixedPadeExpNum L M α : PowerSeries ℝ)) =
      (C α : PowerSeries ℝ) *
        ((((scaledPadeExpDenom M M).map (algebraMap ℚ ℝ) : PowerSeries ℝ) * PowerSeries.exp ℝ -
          ((scaledPadeExpNum M M).map (algebraMap ℚ ℝ) : PowerSeries ℝ))) +
      (C (1 - α) : PowerSeries ℝ) *
        ((((scaledPadeExpDenom L M).map (algebraMap ℚ ℝ) : PowerSeries ℝ) * PowerSeries.exp ℝ -
          ((scaledPadeExpNum L M).map (algebraMap ℚ ℝ) : PowerSeries ℝ))) := by
  simp only [mixedPadeExpDenom_def, mixedPadeExpNum_def, Polynomial.coe_add, Polynomial.coe_mul]
  ring

/-- Order of exponential approximation for `mixedPadeExpNum`/`mixedPadeExpDenom`:
at least $L + M$ whenever $L \le M$ and $Q_{L,M;\alpha}(0) \neq 0$, and $2M$ when $\alpha = 1$. -/
theorem isExpRationalOrder_mixedPadeExp {L M : ℕ} (hLM : L ≤ M) {α : ℝ}
    (h0 : (mixedPadeExpDenom L M α).eval 0 ≠ 0) :
    IsExpRationalOrder (mixedPadeExpNum L M α) (mixedPadeExpDenom L M α) (L + M) := by
  have hMM := (isExpRationalOrder_iff _ _ _).mp (isExpRationalOrder_scaledPadeExp M M)
  have hLM_ord := (isExpRationalOrder_iff _ _ _).mp (isExpRationalOrder_scaledPadeExp L M)
  refine (isExpRationalOrder_iff _ _ _).mpr ⟨h0, fun n hn ↦ ?_⟩
  rw [mixedPadeExp_powerSeries_split, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.sum_eq_zero fun ij hij ↦ by
      have hij_le := (Nat.le_add_left ij.2 ij.1).trans
        ((Finset.mem_antidiagonal.mp hij).le.trans hn)
      rw [hMM.2 ij.2 (hij_le.trans (by omega)), mul_zero],
    Finset.sum_eq_zero fun ij hij ↦ by
      have hij_le := (Nat.le_add_left ij.2 ij.1).trans
        ((Finset.mem_antidiagonal.mp hij).le.trans hn)
      rw [hLM_ord.2 ij.2 hij_le, mul_zero], add_zero]

/-- Exact diagonal order $2M$ when $\alpha = 1$. -/
theorem isExpRationalOrder_mixedPadeExp_one (L M : ℕ) :
    IsExpRationalOrder (mixedPadeExpNum L M 1) (mixedPadeExpDenom L M 1) (2 * M) := by
  rw [mixedPadeExpNum_one, mixedPadeExpDenom_one, two_mul]
  exact isExpRationalOrder_scaledPadeExp M M

/-- Sharpness of the mixed-order accuracy drop: whenever $L < M$ and $\alpha \neq 1$,
the mixed Padé approximant fails exponential order $L + M + 1$. -/
theorem not_isExpRationalOrder_mixedPadeExp_succ {L M : ℕ} (hLM : L < M) {α : ℝ} (hα : α ≠ 1) :
    ¬ IsExpRationalOrder (mixedPadeExpNum L M α) (mixedPadeExpDenom L M α) (L + M + 1) := by
  intro hsucc
  have hMM := (isExpRationalOrder_iff _ _ _).mp (isExpRationalOrder_scaledPadeExp M M)
  have hLM_ord := (isExpRationalOrder_iff _ _ _).mp (isExpRationalOrder_scaledPadeExp L M)
  have hc0 : PowerSeries.coeff (L + M + 1)
      (((scaledPadeExpDenom M M).map (algebraMap ℚ ℝ) : PowerSeries ℝ) * PowerSeries.exp ℝ -
        ((scaledPadeExpNum M M).map (algebraMap ℚ ℝ) : PowerSeries ℝ)) = 0 :=
    hMM.2 (L + M + 1) (by omega)
  have hcoeff := ((isExpRationalOrder_iff _ _ _).mp hsucc).2 (L + M + 1) le_rfl
  rw [mixedPadeExp_powerSeries_split, map_add] at hcoeff
  have hc_term1 : PowerSeries.coeff (L + M + 1) ((C α : PowerSeries ℝ) *
      (((scaledPadeExpDenom M M).map (algebraMap ℚ ℝ) : PowerSeries ℝ) * PowerSeries.exp ℝ -
        ((scaledPadeExpNum M M).map (algebraMap ℚ ℝ) : PowerSeries ℝ))) = 0 := by
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_eq_zero fun ij hij ↦ by
      have hij_eq := Finset.mem_antidiagonal.mp hij
      by_cases hi : ij.1 = 0
      · rw [hi, zero_add] at hij_eq
        rw [hij_eq, hc0, mul_zero]
      · rw [Polynomial.coeff_coe, coeff_C, ite_eq_right hi, zero_mul]
  have hc_term2 : PowerSeries.coeff (L + M + 1) ((C (1 - α) : PowerSeries ℝ) *
      (((scaledPadeExpDenom L M).map (algebraMap ℚ ℝ) : PowerSeries ℝ) * PowerSeries.exp ℝ -
        ((scaledPadeExpNum L M).map (algebraMap ℚ ℝ) : PowerSeries ℝ))) =
      (1 - α) * PowerSeries.coeff (L + M + 1)
        (((scaledPadeExpDenom L M).map (algebraMap ℚ ℝ) : PowerSeries ℝ) * PowerSeries.exp ℝ -
          ((scaledPadeExpNum L M).map (algebraMap ℚ ℝ) : PowerSeries ℝ)) := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, L + M + 1)]
    · rw [Polynomial.coeff_coe, coeff_C_zero]
    · intro ij hij hne
      have hij_eq := Finset.mem_antidiagonal.mp hij
      have hi : ij.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
      rw [Polynomial.coeff_coe, coeff_C, ite_eq_right hi, zero_mul]
    · intro hmem
      exact (hmem (Finset.mem_antidiagonal.mpr (zero_add _))).elim
  rw [hc_term1, zero_add, hc_term2, mul_eq_zero] at hcoeff
  have hres : PowerSeries.coeff (L + M + 1)
      (((scaledPadeExpDenom L M).map (algebraMap ℚ ℝ) : PowerSeries ℝ) * PowerSeries.exp ℝ -
        ((scaledPadeExpNum L M).map (algebraMap ℚ ℝ) : PowerSeries ℝ)) = 0 :=
    hcoeff.resolve_left (sub_ne_zero.mpr hα.symm)
  have hbad : IsExpRationalOrder ((scaledPadeExpNum L M).map (algebraMap ℚ ℝ))
      ((scaledPadeExpDenom L M).map (algebraMap ℚ ℝ)) (L + M + 1) := by
    refine (isExpRationalOrder_iff _ _ _).mpr ⟨hLM_ord.1, fun n hn ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · exact hres
    · exact hLM_ord.2 n (Nat.lt_succ_iff.mp hlt)
  have hbar := hbad.le_add_natDegree
  rw [natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
    natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
    natDegree_scaledPadeExpNum, natDegree_scaledPadeExpDenom] at hbar
  omega

end MixedPadeDefs

/-! ### Even Energy Identity on the Imaginary Axis -/

section EnergyIdentity

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (P : R[X]) (n : ℕ) :
    (P.comp (-X)).coeff n = (-1 : R) ^ n * P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, coeff_add, hp, hq]; ring
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    have hpow : (-X : R[X]) ^ k = C ((-1 : R) ^ k) * X ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow, show (-1 : R[X]) = C (-1) by simp, ← C_pow]
    rw [hpow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with hkn
    · subst hkn; ring
    · simp

private lemma coe_comp_neg_X_powerSeries (P : ℝ[X]) :
    ((P.comp (-X) : ℝ[X]) : PowerSeries ℝ) = PowerSeries.rescale (-1) (P : PowerSeries ℝ) := by
  ext n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_rescale, Polynomial.coeff_coe, coeff_comp_neg_X]

private lemma star_aeval_realPoly_mul_I (R : ℝ[X]) (y : ℝ) :
    starRingEnd ℂ (aeval (y * Complex.I) R) = aeval (y * Complex.I) (R.comp (-X)) := by
  symm
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, map_add, hp, hq]
  | monomial k a =>
    simp only [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, map_mul, map_pow,
      aeval_C, aeval_neg, aeval_X, Complex.coe_algebraMap, Complex.conj_ofReal, Complex.conj_I,
      mul_neg]

/-- **Even polynomial energy identity for mixed-order Padé approximants**: for $1 \le M$ and
$M - 2 \le L < M$, whenever $Q_{L,M;\alpha}(0) \neq 0$,
$$Q_{L,M;\alpha}(X) Q_{L,M;\alpha}(-X) - P_{L,M;\alpha}(X) P_{L,M;\alpha}(-X)
  = (-1)^M (1 - \alpha^2) X^{2M}.$$ -/
theorem mixedPadeExpDenom_mul_comp_sub {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L < M)
    {α : ℝ} (h0 : (mixedPadeExpDenom L M α).eval 0 ≠ 0) :
    mixedPadeExpDenom L M α * (mixedPadeExpDenom L M α).comp (-X) -
      mixedPadeExpNum L M α * (mixedPadeExpNum L M α).comp (-X) =
      C ((-1 : ℝ) ^ M * (1 - α ^ 2)) * X ^ (2 * M) := by
  let P := mixedPadeExpNum L M α
  let Q := mixedPadeExpDenom L M α
  let D : ℝ[X] := Q * Q.comp (-X) - P * P.comp (-X)
  -- Step 1: Symmetry D(-X) = D(X) kills all odd-degree coefficients.
  have hDeven : D.comp (-X) = D := by
    dsimp [D]
    rw [sub_comp, mul_comp, mul_comp, Polynomial.comp_neg_X_comp_neg_X,
      Polynomial.comp_neg_X_comp_neg_X, mul_comm (Q.comp (-X)) Q, mul_comm (P.comp (-X)) P]
  have hDodd : ∀ k : ℕ, D.coeff (2 * k + 1) = 0 := fun k ↦ by
    have hc := congrArg (fun R : ℝ[X] ↦ R.coeff (2 * k + 1)) hDeven
    rw [coeff_comp_neg_X, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hc
    linarith
  -- Step 2: Bound the degree of D by 2 * M.
  have hDdeg : D.natDegree ≤ 2 * M := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, natDegree_mixedPadeExpDenom]
      omega
    · have hPdeg' : P.natDegree ≤ M := natDegree_mixedPadeExpNum_le hLM.le α
      refine natDegree_mul_le.trans ?_
      rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
      omega
  -- Step 3: Use formal exponential order L + M in PowerSeries ℝ to kill degrees < 2 * M - 1.
  have hord := (isExpRationalOrder_iff P Q (L + M)).mp (isExpRationalOrder_mixedPadeExp hLM.le h0)
  have hD_lt : ∀ n < 2 * M - 1, D.coeff n = 0 := fun n hn ↦ by
    let E : PowerSeries ℝ := PowerSeries.exp ℝ
    let Eneg : PowerSeries ℝ := PowerSeries.rescale (-1) E
    let F : PowerSeries ℝ := (Q : PowerSeries ℝ) * E - (P : PowerSeries ℝ)
    let Fneg : PowerSeries ℝ := (Q.comp (-X) : ℝ[X]) * Eneg - (P.comp (-X) : ℝ[X])
    have hE_mul : E * Eneg = 1 := by
      simpa [E, Eneg, PowerSeries.rescale_one, PowerSeries.rescale_zero,
        PowerSeries.constantCoeff_exp] using PowerSeries.exp_mul_exp_eq_exp_add (A := ℝ) 1 (-1)
    have hFneg_eq : Fneg = PowerSeries.rescale (-1) F := by
      simp [Fneg, F, Eneg, map_sub, map_mul, coe_comp_neg_X_powerSeries]
    have hD_ps : (D : PowerSeries ℝ) =
        ((Q : PowerSeries ℝ) * E) * Fneg + (P.comp (-X) : ℝ[X]) * F := by
      dsimp [D]
      rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul]
      calc
        (Q : PowerSeries ℝ) * (Q.comp (-X) : ℝ[X]) - (P : PowerSeries ℝ) * (P.comp (-X) : ℝ[X])
            = (Q : PowerSeries ℝ) * (Q.comp (-X) : ℝ[X]) * (E * Eneg) -
                (P : PowerSeries ℝ) * (P.comp (-X) : ℝ[X]) := by rw [hE_mul, mul_one]
        _ = ((Q : PowerSeries ℝ) * E) * Fneg + (P.comp (-X) : ℝ[X]) * F := by
              dsimp [Fneg, F]; ring
    have hF_zero : ∀ j ≤ L + M, PowerSeries.coeff j F = 0 := hord.2
    have hFneg_zero : ∀ j ≤ L + M, PowerSeries.coeff j Fneg = 0 := fun j hj ↦ by
      rw [hFneg_eq, PowerSeries.coeff_rescale, hF_zero j hj, mul_zero]
    rw [← Polynomial.coeff_coe, hD_ps, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.sum_eq_zero fun ij hij ↦ by
        have hij_le := (Nat.le_add_left ij.2 ij.1).trans (Finset.mem_antidiagonal.mp hij).le
        rw [hFneg_zero ij.2 (by omega), mul_zero],
      Finset.sum_eq_zero fun ij hij ↦ by
        have hij_le := (Nat.le_add_left ij.2 ij.1).trans (Finset.mem_antidiagonal.mp hij).le
        rw [hF_zero ij.2 (by omega), mul_zero], add_zero]
  -- Step 4: Kill coefficient 2 * M - 1 by parity, extract coefficient 2 * M, and conclude.
  have hD_2M_sub_1 : D.coeff (2 * M - 1) = 0 := by
    rw [show 2 * M - 1 = 2 * (M - 1) + 1 by omega]
    exact hDodd (M - 1)
  have hD_top : D.coeff (2 * M) = (-1 : ℝ) ^ M * (1 - α ^ 2) := by
    have hQtop : (Q * Q.comp (-X)).coeff (2 * M) = (-1 : ℝ) ^ M := by
      have hQdeg : Q.natDegree ≤ M := (natDegree_mixedPadeExpDenom L M α).le
      have hQcdeg : (Q.comp (-X)).natDegree ≤ M := by
        simpa [natDegree_comp] using hQdeg
      rw [show 2 * M = M + M by omega, coeff_mul_add_eq_of_natDegree_le hQdeg hQcdeg,
        coeff_comp_neg_X, coeff_M_mixedPadeExpDenom, ← mul_pow]
      ring
    have hPtop : (P * P.comp (-X)).coeff (2 * M) = (-1 : ℝ) ^ M * α ^ 2 := by
      have hPdeg : P.natDegree ≤ M := natDegree_mixedPadeExpNum_le hLM.le α
      have hPcdeg : (P.comp (-X)).natDegree ≤ M := by
        simpa [natDegree_comp] using hPdeg
      rw [show 2 * M = M + M by omega, coeff_mul_add_eq_of_natDegree_le hPdeg hPcdeg,
        coeff_comp_neg_X, coeff_M_mixedPadeExpNum_of_lt hLM α]
      ring
    dsimp only [D]
    rw [coeff_sub, hQtop, hPtop]
    ring
  ext n
  rw [coeff_C_mul_X_pow]
  split_ifs with hn
  · subst hn; exact hD_top
  · rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hle : n ≤ 2 * M - 1 := Nat.le_pred_of_lt hlt
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq]; exact hD_2M_sub_1
      · exact hD_lt n hlt'
    · exact coeff_eq_zero_of_natDegree_lt (hDdeg.trans_lt hgt)

/-- Closed-form imaginary-axis dissipation formula: for $1 \le M$, $M - 2 \le L < M$,
$Q_{L,M;\alpha}(0) \neq 0$, and $y \in \mathbb{R}$,
$$\|Q_{L,M;\alpha}(i y)\|^2 - \|P_{L,M;\alpha}(i y)\|^2 = (1 - \alpha^2) y^{2M}.$$ -/
theorem norm_sq_aeval_imag_mixedPadeExpDenom_sub {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L)
    (hLM : L < M) {α : ℝ} (h0 : (mixedPadeExpDenom L M α).eval 0 ≠ 0) (y : ℝ) :
    ‖aeval (y * Complex.I) (mixedPadeExpDenom L M α)‖ ^ 2 -
        ‖aeval (y * Complex.I) (mixedPadeExpNum L M α)‖ ^ 2 =
      (1 - α ^ 2) * y ^ (2 * M) := by
  have hev := congrArg (aeval (y * Complex.I)) (mixedPadeExpDenom_mul_comp_sub hM hML hLM h0)
  rw [map_sub, map_mul, map_mul, ← star_aeval_realPoly_mul_I, ← star_aeval_realPoly_mul_I,
    Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap] at hev
  have hI2M : (y * Complex.I) ^ (2 * M) = ((y ^ (2 * M) : ℝ) : ℂ) * (-1 : ℂ) ^ M := by
    rw [mul_pow, pow_mul Complex.I 2 M, Complex.I_sq]
    push_cast
    rfl
  have hcast :
      (((‖aeval (y * Complex.I) (mixedPadeExpDenom L M α)‖ ^ 2 -
          ‖aeval (y * Complex.I) (mixedPadeExpNum L M α)‖ ^ 2 : ℝ) : ℂ)) =
        (((1 - α ^ 2) * y ^ (2 * M) : ℝ) : ℂ) := by
    calc
      (((‖aeval (y * Complex.I) (mixedPadeExpDenom L M α)‖ ^ 2 -
            ‖aeval (y * Complex.I) (mixedPadeExpNum L M α)‖ ^ 2 : ℝ) : ℂ))
          = (‖aeval (y * Complex.I) (mixedPadeExpDenom L M α)‖ ^ 2 : ℂ) -
              (‖aeval (y * Complex.I) (mixedPadeExpNum L M α)‖ ^ 2 : ℂ) := by push_cast; rfl
      _ = ((-1 : ℂ) ^ M * (1 - (α : ℂ) ^ 2)) * (y * Complex.I) ^ (2 * M) := by
            simpa using hev
      _ = ((1 - (α : ℂ) ^ 2) * ((y ^ (2 * M) : ℝ) : ℂ)) * ((-1 : ℂ) ^ M * (-1 : ℂ) ^ M) := by
            rw [hI2M]; ring
      _ = (((1 - α ^ 2) * y ^ (2 * M) : ℝ) : ℂ) := by
            rw [← mul_pow]; norm_num
  exact Complex.ofReal_injective hcast

end EnergyIdentity

/-! ### Ehle / Mixed-Order Padé $A$-Stability ($1 \le M$, $M - 2 \le L \le M$) -/

section MixedPadeAStable

private lemma poly_aeval_ne_zero_of_norm_gt {M : ℕ} (hM : 1 ≤ M) {Q : ℝ[X]}
    (hQdeg : Q.natDegree ≤ M) {K : ℝ} (hK : ∀ j < M, |Q.coeff j| ≤ K)
    {z : ℂ} (hz : 1 + (M : ℝ) * K / |Q.coeff M| < ‖z‖) (hcM : Q.coeff M ≠ 0) :
    aeval z Q ≠ 0 := by
  have hcMpos : 0 < |Q.coeff M| := abs_pos.mpr hcM
  have hKnn : 0 ≤ K := (abs_nonneg (Q.coeff 0)).trans (hK 0 hM)
  have hz1 : 1 < ‖z‖ := by
    have : 0 ≤ (M : ℝ) * K / |Q.coeff M| := by positivity
    linarith
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans hz1
  have hlead : aeval z Q = (Q.coeff M : ℂ) * z ^ M +
      ∑ j ∈ Finset.range M, (Q.coeff j : ℂ) * z ^ j := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hQdeg), Finset.sum_range_succ]
    simp only [Algebra.smul_def, Complex.coe_algebraMap]
    ring
  have htail : ‖∑ j ∈ Finset.range M, (Q.coeff j : ℂ) * z ^ j‖ ≤
      (M : ℝ) * K * ‖z‖ ^ (M - 1) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.range M, ‖(Q.coeff j : ℂ) * z ^ j‖
          = ∑ j ∈ Finset.range M, |Q.coeff j| * ‖z‖ ^ j := by
            refine Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      _ ≤ ∑ _ ∈ Finset.range M, K * ‖z‖ ^ (M - 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjM : j ≤ M - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
            exact mul_le_mul (hK j (Finset.mem_range.mp hj))
              (pow_le_pow_right₀ hz1.le hjM) (pow_nonneg hzpos.le _) hKnn
      _ = (M : ℝ) * K * ‖z‖ ^ (M - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hdom : (M : ℝ) * K * ‖z‖ ^ (M - 1) < ‖(Q.coeff M : ℂ) * z ^ M‖ := by
    have hlt1 : (M : ℝ) * K < |Q.coeff M| * ‖z‖ := by
      have h1 : (M : ℝ) * K / |Q.coeff M| < ‖z‖ := by linarith
      exact ((div_lt_iff₀ hcMpos).mp h1).trans_eq (mul_comm _ _)
    have hpow_pos : 0 < ‖z‖ ^ (M - 1) := pow_pos hzpos _
    have hnorm_eq : ‖(Q.coeff M : ℂ) * z ^ M‖ = |Q.coeff M| * (‖z‖ ^ (M - 1) * ‖z‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      congr 1
      conv_lhs => rw [show M = M - 1 + 1 by omega, pow_add, pow_one]
    calc
      (M : ℝ) * K * ‖z‖ ^ (M - 1) < (|Q.coeff M| * ‖z‖) * ‖z‖ ^ (M - 1) :=
        mul_lt_mul_of_pos_right hlt1 hpow_pos
      _ = ‖(Q.coeff M : ℂ) * z ^ M‖ := by rw [hnorm_eq]; ring
  rw [hlead]
  intro h0
  have hneg : (Q.coeff M : ℂ) * z ^ M = -∑ j ∈ Finset.range M, (Q.coeff j : ℂ) * z ^ j :=
    eq_neg_of_add_eq_zero_left h0
  have heq : ‖(Q.coeff M : ℂ) * z ^ M‖ =
      ‖∑ j ∈ Finset.range M, (Q.coeff j : ℂ) * z ^ j‖ := by
    rw [hneg, norm_neg]
  linarith [htail, hdom]

private lemma mixedPadeExpDenom_uniform_root_bound {L M : ℕ} (hM : 1 ≤ M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, B < ‖z‖ →
      aeval z (mixedPadeExpDenom L M α) ≠ 0 := by
  let f : ℕ → ℝ := fun j ↦
    |((scaledPadeExpDenom M M).coeff j : ℝ)| + |((scaledPadeExpDenom L M).coeff j : ℝ)|
  let K : ℝ := ∑ j ∈ Finset.range M, f j
  have hKnn : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨1 + (M : ℝ) * K,
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg M) hKnn), fun α hα z hz ↦ ?_⟩
  have hK_bound : ∀ j < M, |(mixedPadeExpDenom L M α).coeff j| ≤ K := fun j hj ↦ by
    rw [coeff_mixedPadeExpDenom]
    have h1 : |α * ((scaledPadeExpDenom M M).coeff j : ℝ)| ≤
        |((scaledPadeExpDenom M M).coeff j : ℝ)| := by
      rw [abs_mul, abs_of_nonneg hα.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hα.2
    have h2 : |(1 - α) * ((scaledPadeExpDenom L M).coeff j : ℝ)| ≤
        |((scaledPadeExpDenom L M).coeff j : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hα.2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hα.1])
    have hle : |(mixedPadeExpDenom L M α).coeff j| ≤ f j := by
      rw [coeff_mixedPadeExpDenom]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hle' := hle.trans (Finset.single_le_sum (f := f)
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_range.mpr hj))
    simpa [coeff_mixedPadeExpDenom] using hle'
  have hcMabs : |(mixedPadeExpDenom L M α).coeff M| = 1 := by
    rw [coeff_M_mixedPadeExpDenom, abs_pow, abs_neg, abs_one, one_pow]
  refine poly_aeval_ne_zero_of_norm_gt hM (natDegree_mixedPadeExpDenom L M α).le hK_bound ?_ ?_
  · rwa [hcMabs, div_one]
  · rw [coeff_M_mixedPadeExpDenom]
    exact pow_ne_zero M (by norm_num)

private lemma aeval_scaledPadeExpDenom_diag_ne_zero (M : ℕ) {z : ℂ} (hz : z.re ≤ 0) :
    aeval z ((scaledPadeExpDenom M M).map (algebraMap ℚ ℝ)) ≠ 0 := by
  rw [scaledPadeExpDenom_def, Polynomial.map_mul, Polynomial.map_C, aeval_mul, aeval_C,
    aeval_map_algebraMap]
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (cast_factorial_add_div_factorial_pos_real M M).ne')
    (aeval_padeExpDenom_diag_ne_zero M hz)

private noncomputable def mixedPadeExpDenomDiff (L M : ℕ) : ℝ[X] :=
  ((scaledPadeExpDenom M M) - scaledPadeExpDenom L M).map (algebraMap ℚ ℝ)

private lemma aeval_mixedPadeExpDenom_sub (L M : ℕ) (a b : ℝ) (w : ℂ) :
    aeval w (mixedPadeExpDenom L M b) - aeval w (mixedPadeExpDenom L M a) =
      ((b - a : ℝ) : ℂ) * aeval w (mixedPadeExpDenomDiff L M) := by
  simp only [mixedPadeExpDenom_def, mixedPadeExpDenomDiff, Polynomial.map_sub, map_add, map_mul,
    map_sub, aeval_C, Complex.coe_algebraMap]
  push_cast
  ring

private lemma norm_aeval_mixedPadeExpDenom_sub_lt {L M : ℕ} {a b : ℝ} {w : ℂ} {B M₀ : ℝ}
    (hB : |b - a| < B / (M₀ + 1)) (hM₀ : 0 ≤ M₀)
    (hle : ‖aeval w (mixedPadeExpDenomDiff L M)‖ ≤ M₀) :
    ‖aeval w (mixedPadeExpDenom L M b) - aeval w (mixedPadeExpDenom L M a)‖ < B := by
  rw [aeval_mixedPadeExpDenom_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    |b - a| * ‖aeval w (mixedPadeExpDenomDiff L M)‖ ≤ |b - a| * M₀ :=
      mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ ≤ |b - a| * (M₀ + 1) := by gcongr; linarith
    _ < (B / (M₀ + 1)) * (M₀ + 1) := mul_lt_mul_of_pos_right hB (by positivity)
    _ = B := div_mul_cancel₀ B (by positivity)

/-- **Left-Half-Plane Zero-Freeness of Mixed-Order Padé Denominators**: for all $1 \le M$,
$M - 2 \le L \le M$, and $\alpha \in [0, 1]$, every complex root of $Q_{L,M;\alpha}(z)$ lies
strictly in the open right half-plane $\mathrm{Re}\,z > 0$. -/
theorem aeval_mixedPadeExpDenom_ne_zero {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L ≤ M)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {z : ℂ} (hz : z.re ≤ 0) :
    aeval z (mixedPadeExpDenom L M α) ≠ 0 := by
  -- Step 1: Handle diagonal L = M and establish the uniform root radius bound B.
  rcases eq_or_lt_of_le hLM with hEq | hlt
  · rw [hEq, mixedPadeExpDenom_diag]
    exact aeval_scaledPadeExpDenom_diag_ne_zero M hz
  obtain ⟨B, _, hB⟩ := mixedPadeExpDenom_uniform_root_bound (L := L) hM
  let S : Set (Set.Icc (0 : ℝ) 1) :=
    {a | ∀ w : ℂ, w.re ≤ 0 → aeval w (mixedPadeExpDenom L M a.val) ≠ 0}
  have h1_mem : (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ S :=
    fun _ hw ↦ by rw [mixedPadeExpDenom_one]; exact aeval_scaledPadeExpDenom_diag_ne_zero M hw
  let C : Set ℂ := {w : ℂ | w.re ≤ 0 ∧ ‖w‖ ≤ B}
  have hC_eq : C = {w : ℂ | w.re ≤ 0} ∩ Metric.closedBall (0 : ℂ) B := by
    ext w
    simp [C, Metric.mem_closedBall, dist_zero_right]
  have hC_compact : IsCompact C :=
    (isCompact_closedBall (0 : ℂ) B).of_isClosed_subset
      (hC_eq ▸ (isClosed_le Complex.continuous_re continuous_const).inter
        Metric.isClosed_closedBall)
      fun _ hw ↦ by simpa [C, Metric.mem_closedBall, dist_zero_right] using hw.2
  have hC_ne : C.Nonempty := ⟨0, by simp [C]; linarith⟩
  -- Step 2: Prove openness of the zero-free parameter set S ⊆ [0, 1].
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro ⟨a, ha⟩ haS
    obtain ⟨w₀, hw₀C, hw₀_min⟩ := hC_compact.exists_isMinOn hC_ne
      ((Polynomial.continuous_aeval (R := ℝ) (A := ℂ)
        (mixedPadeExpDenom L M a)).norm.continuousOn)
    set δ := ‖aeval w₀ (mixedPadeExpDenom L M a)‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (haS w₀ hw₀C.1)
    obtain ⟨w₁, _, hw₁_max⟩ := hC_compact.exists_isMaxOn hC_ne
      ((Polynomial.continuous_aeval (R := ℝ) (A := ℂ)
        (mixedPadeExpDenomDiff L M)).norm.continuousOn)
    set Md := ‖aeval w₁ (mixedPadeExpDenomDiff L M)‖
    refine ⟨δ / (Md + 1), div_pos hδ_pos (by positivity), fun ⟨b, hb⟩ hba w hw ↦ ?_⟩
    by_cases hnorm : B < ‖w‖
    · exact hB b hb w hnorm
    · have hwC : w ∈ C := ⟨hw, le_of_not_gt hnorm⟩
      have hdist : |b - a| < δ / (Md + 1) := by simpa [Subtype.dist_eq, Real.dist_eq] using hba
      have hsub_le := norm_aeval_mixedPadeExpDenom_sub_lt hdist (norm_nonneg _) (hw₁_max hwC)
      intro h0
      rw [h0, zero_sub, norm_neg] at hsub_le
      have hmin : δ ≤ ‖aeval w (mixedPadeExpDenom L M a)‖ := hw₀_min hwC
      linarith
  -- Step 3: Prove closedness of S via Hurwitz's theorem and the imaginary-axis energy identity.
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro s l hs ha_lim
    let Ω : Set ℂ := {w : ℂ | w.re < 0}
    have hΩ_open : IsOpen Ω := isOpen_lt Complex.continuous_re continuous_const
    have hΩ_conv : Convex ℝ Ω := by
      intro x hx y hy a b ha hb hab
      change (a • x + b • y).re < 0
      simp only [Complex.add_re, Complex.real_smul, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have hx' : x.re < 0 := hx
      have hy' : y.re < 0 := hy
      rcases lt_or_eq_of_le ha with ha_pos | rfl
      · nlinarith
      · have hb1 : b = 1 := by linarith
        rw [zero_mul, zero_add, hb1, one_mul]
        exact hy'
    have hconv : ∀ K ⊆ Ω, IsCompact K →
        TendstoUniformlyOn (fun n w ↦ aeval w (mixedPadeExpDenom L M (s n).val))
          (fun w ↦ aeval w (mixedPadeExpDenom L M l.val)) Filter.atTop K := by
      intro K _ hK
      have hD_bdd : ∃ C_d ≥ 0, ∀ w ∈ K, ‖aeval w (mixedPadeExpDenomDiff L M)‖ ≤ C_d := by
        rcases K.eq_empty_or_nonempty with rfl | hKne
        · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
        · obtain ⟨w₀, _, hw₀⟩ := hK.exists_isMaxOn hKne
            ((Polynomial.continuous_aeval (mixedPadeExpDenomDiff L M)).norm.continuousOn)
          exact ⟨‖aeval w₀ (mixedPadeExpDenomDiff L M)‖, norm_nonneg _, fun w hw ↦ hw₀ hw⟩
      obtain ⟨C_d, hCd_nn, hCd⟩ := hD_bdd
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (continuous_subtypeVal.continuousAt.tendsto.comp
        ha_lim) (ε / (C_d + 1)) (div_pos hε (by positivity))
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn w hw ↦ ?_⟩
      have hdist : |(s n).val - l.val| < ε / (C_d + 1) := by
        simpa [Real.dist_eq] using hN n hn
      rw [abs_sub_comm] at hdist
      rw [dist_eq_norm]
      exact norm_aeval_mixedPadeExpDenom_sub_lt hdist hCd_nn (hCd w hw)
    have hdiff_F : ∀ᶠ n in Filter.atTop, DifferentiableOn ℂ
        (fun w ↦ aeval w (mixedPadeExpDenom L M (s n).val)) Ω :=
      Filter.Eventually.of_forall fun n ↦
        ((mixedPadeExpDenom L M (s n).val).map
          (algebraMap ℝ ℂ)).differentiable.differentiableOn.congr
          fun w _ ↦ by simp [aeval_def, eval_map]
    have hfreq : ∃ᶠ n in Filter.atTop, ∀ w ∈ Ω,
        aeval w (mixedPadeExpDenom L M (s n).val) ≠ 0 :=
      Filter.Frequently.of_forall fun n w hw ↦ hs n w hw.le
    have hhur := Complex.hurwitz_of_tendstoUniformlyOn_isCompact hΩ_open hΩ_conv.isPreconnected
      hdiff_F hconv hfreq
    have hl_neg : ∀ w ∈ Ω, aeval w (mixedPadeExpDenom L M l.val) ≠ 0 := by
      refine hhur.resolve_right fun hzero ↦ ?_
      have htend : Filter.Tendsto (fun n : ℕ ↦
          aeval ((-((1 : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ) (mixedPadeExpDenom L M l.val))
          Filter.atTop (𝓝 (aeval 0 (mixedPadeExpDenom L M l.val))) := by
        have hinv_r : Filter.Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1)))
            Filter.atTop (𝓝 (0 : ℝ)) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
        have hinv : Filter.Tendsto (fun n : ℕ ↦ ((-((1 : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ))
            Filter.atTop (𝓝 0) := by
          simpa only [Function.comp_def, Complex.ofReal_zero] using
            Complex.continuous_ofReal.continuousAt.tendsto.comp hinv_r
        exact (Polynomial.continuous_aeval (R := ℝ) (A := ℂ)
          (mixedPadeExpDenom L M l.val)).continuousAt.tendsto.comp hinv
      have h0seq : ∀ n : ℕ,
          aeval ((-((1 : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ) (mixedPadeExpDenom L M l.val) = 0 :=
        fun n ↦ hzero _ (by
          change (((-((1 : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ)).re < 0
          rw [Complex.ofReal_re]
          exact neg_lt_zero.mpr (by positivity))
      have haev0 : aeval (0 : ℂ) (mixedPadeExpDenom L M l.val) = 0 :=
        tendsto_nhds_unique htend (Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n ↦
          (h0seq n).symm) tendsto_const_nhds)
      rw [aeval_def, eval₂_at_zero, map_eq_zero] at haev0
      exact (eval_zero_mixedPadeExpDenom_pos L M l.property.1 l.property.2).ne'
        ((coeff_zero_eq_eval_zero (mixedPadeExpDenom L M l.val)).symm.trans haev0)
    intro w hw
    rcases lt_or_eq_of_le hw with hlt' | heq
    · exact hl_neg w hlt'
    · by_cases hl1 : l.val = 1
      · rw [hl1, mixedPadeExpDenom_one]
        exact aeval_scaledPadeExpDenom_diag_ne_zero M hw
      · have hl1_lt : l.val < 1 := lt_of_le_of_ne l.property.2 hl1
        have hw_im : w = w.im * Complex.I := by apply Complex.ext <;> simp [heq]
        rw [hw_im]
        by_cases hy0 : w.im = 0
        · simp only [hy0, Complex.ofReal_zero, zero_mul]
          simpa [aeval_def, eval₂_at_zero, Complex.ofReal_eq_zero, coeff_zero_eq_eval_zero] using
            (eval_zero_mixedPadeExpDenom_pos L M l.property.1 l.property.2).ne'
        · have henergy := Polynomial.norm_sq_aeval_imag_mixedPadeExpDenom_sub hM hML hlt
            (eval_zero_mixedPadeExpDenom_pos L M l.property.1 l.property.2).ne' w.im
          have hpos : 0 < (1 - l.val ^ 2) * w.im ^ (2 * M) := by
            have h1l : 0 < 1 - l.val ^ 2 := by nlinarith [l.property.1, hl1_lt]
            have hyp : 0 < w.im ^ (2 * M) := by
              rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hy0) M
            exact mul_pos h1l hyp
          have hnorm_pos : 0 < ‖aeval (w.im * Complex.I) (mixedPadeExpDenom L M l.val)‖ ^ 2 := by
            linarith [sq_nonneg ‖aeval (w.im * Complex.I) (mixedPadeExpNum L M l.val)‖]
          intro hq0
          rw [hq0, norm_zero, sq, mul_zero] at hnorm_pos
          exact lt_irrefl 0 hnorm_pos
  -- Step 4: Conclude S = Set.univ by connectedness of [0, 1].
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨1, _⟩, h1_mem⟩
  have hmem : (⟨α, ⟨hα0, hα1⟩⟩ : Set.Icc (0 : ℝ) 1) ∈ S := hS_univ ▸ Set.mem_univ _
  exact hmem z hz

private lemma tendsto_eval_div_zpow (P : ℝ[X]) {M : ℕ} (hP : P.natDegree ≤ M) :
    Filter.Tendsto (fun z : ℂ ↦ aeval z P / z ^ M) (Bornology.cobounded ℂ) (𝓝 (P.coeff M : ℂ)) := by
  let Pc : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hPcdeg : Pc.natDegree ≤ M := natDegree_map_le.trans hP
  have hsum : ∀ z : ℂ, z ≠ 0 → Pc.eval z / z ^ M =
      ∑ j ∈ Finset.range (M + 1), Pc.coeff j * z⁻¹ ^ (M - j) := fun z hz ↦ by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hPcdeg), Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_div_assoc]
    congr 1
    rw [inv_pow, ← one_div, div_eq_div_iff (pow_ne_zero M hz) (pow_ne_zero (M - j) hz), one_mul,
      ← pow_add, show j + (M - j) = M by omega]
  have htend_sum : Filter.Tendsto (fun z : ℂ ↦ ∑ j ∈ Finset.range (M + 1),
      Pc.coeff j * z⁻¹ ^ (M - j)) (Bornology.cobounded ℂ)
      (𝓝 (∑ j ∈ Finset.range (M + 1), if j = M then Pc.coeff M else 0)) := by
    refine tendsto_finsetSum _ fun j hj_mem ↦ ?_
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    by_cases hj : j = M
    · subst hj; simp
    · have hpos : 0 < M - j := by omega
      simpa [hj, zero_pow hpos.ne'] using
        tendsto_const_nhds.mul ((Filter.tendsto_inv₀_cobounded (α := ℂ)).pow (M - j))
  have heq_target : (∑ j ∈ Finset.range (M + 1), if j = M then Pc.coeff M else 0) =
      (P.coeff M : ℂ) := by
    simp [Finset.sum_ite_eq', Pc]
  rw [heq_target] at htend_sum
  refine htend_sum.congr' ?_
  filter_upwards [(Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mpr
    ⟨1, trivial, fun _ hz ↦ hz⟩] with z hz
  have hz0 : z ≠ 0 := fun h0 ↦ by subst h0; norm_num at hz
  simpa [Pc, aeval_def, eval_map] using (hsum z hz0).symm

/-- **High-Frequency Asymptotic Limit**: whenever $L < M$, as $|z| \to \infty$ in $\mathbb{C}$
the mixed-order Padé rational function converges to $(-1)^M \alpha$. -/
theorem tendsto_mixedPadeExp_cobounded {L M : ℕ} (hLM : L < M) (α : ℝ) :
    Filter.Tendsto
      (fun z : ℂ ↦ aeval z (mixedPadeExpNum L M α) / aeval z (mixedPadeExpDenom L M α))
      (Bornology.cobounded ℂ) (𝓝 ((-1 : ℂ) ^ M * α)) := by
  have hNum := tendsto_eval_div_zpow (mixedPadeExpNum L M α) (natDegree_mixedPadeExpNum_le hLM.le α)
  have hDen :=
    tendsto_eval_div_zpow (mixedPadeExpDenom L M α) (natDegree_mixedPadeExpDenom L M α).le
  rw [coeff_M_mixedPadeExpNum_of_lt hLM α] at hNum
  rw [coeff_M_mixedPadeExpDenom] at hDen
  have hdiv := hNum.div hDen (by push_cast; exact pow_ne_zero M (neg_ne_zero.mpr one_ne_zero))
  have hlim : (α : ℂ) / (((-1 : ℝ) ^ M : ℝ) : ℂ) = (-1 : ℂ) ^ M * α := by
    push_cast
    rw [div_eq_iff (pow_ne_zero M (neg_ne_zero.mpr one_ne_zero)), mul_right_comm, ← mul_pow]
    norm_num
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [(Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mpr
    ⟨1, trivial, fun _ hz ↦ hz⟩] with z hz
  have hz0 : z ≠ 0 := fun h0 ↦ by subst h0; norm_num at hz
  have hzpow : z ^ M ≠ 0 := pow_ne_zero M hz0
  exact div_div_div_cancel_right₀ hzpow _ _

private lemma isAStableAmplification_scaled_diag (M : ℕ) :
    Dahlquist.IsAStableAmplification
      (fun z : ℂ ↦ aeval z ((scaledPadeExpNum M M).map (algebraMap ℚ ℝ)) /
        aeval z ((scaledPadeExpDenom M M).map (algebraMap ℚ ℝ))) := by
  intro z hz
  simp only [scaledPadeExpNum_def, scaledPadeExpDenom_def, Polynomial.map_mul, Polynomial.map_C,
    aeval_mul, aeval_C, aeval_map_algebraMap]
  have hc0 : (algebraMap ℝ ℂ (algebraMap ℚ ℝ (((M + M)! / M ! : ℕ) : ℚ))) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (cast_factorial_add_div_factorial_pos_real M M).ne'
  rw [mul_div_mul_left _ _ hc0]
  exact isAStableAmplification_padeExp_diag M z hz

/-- **$A$-Stability of Mixed-Order Padé Approximants (Ehle's Theorem)**: for all $1 \le M$,
$M - 2 \le L \le M$, and $\alpha \in [0, 1]$, the rational amplification function
$R_{L,M;\alpha}(z) = P_{L,M;\alpha}(z) / Q_{L,M;\alpha}(z)$ is $A$-stable on
$\mathrm{Re}\,z \le 0$. -/
theorem isAStableAmplification_mixedPadeExp {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L)
    (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Dahlquist.IsAStableAmplification
      (fun z : ℂ ↦ aeval z (mixedPadeExpNum L M α) / aeval z (mixedPadeExpDenom L M α)) := by
  -- Step 1: Reduce diagonal L = M and endpoint α = 1 to diagonal Padé A-stability.
  rcases eq_or_lt_of_le hLM with hEq | hlt
  · intro z hz
    rw [hEq, mixedPadeExpNum_diag, mixedPadeExpDenom_diag]
    exact isAStableAmplification_scaled_diag M z hz
  by_cases hαeq1 : α = 1
  · subst hαeq1
    intro z hz
    simp only [mixedPadeExpNum_one, mixedPadeExpDenom_one]
    exact isAStableAmplification_scaled_diag M z hz
  -- Step 2: Bound |R_{L,M;α}| ≤ 1 on the imaginary axis and outside a disk of radius R₀.
  have hαlt1 : α < 1 := lt_of_le_of_ne hα1 hαeq1
  let Rfn : ℂ → ℂ := fun z ↦
    aeval z (mixedPadeExpNum L M α) / aeval z (mixedPadeExpDenom L M α)
  have himag : ∀ y : ℝ, ‖Rfn (y * Complex.I)‖ ≤ 1 := fun y ↦ by
    have hq0 : aeval (y * Complex.I) (mixedPadeExpDenom L M α) ≠ 0 :=
      aeval_mixedPadeExpDenom_ne_zero hM hML hLM hα0 hα1 (by simp)
    have henergy := norm_sq_aeval_imag_mixedPadeExpDenom_sub hM hML hlt
      (eval_zero_mixedPadeExpDenom_pos L M hα0 hα1).ne' y
    have hnonneg : 0 ≤ (1 - α ^ 2) * y ^ (2 * M) :=
      mul_nonneg (by nlinarith) (by rw [pow_mul]; positivity)
    have hsq : ‖aeval (y * Complex.I) (mixedPadeExpNum L M α)‖ ^ 2 ≤
        ‖aeval (y * Complex.I) (mixedPadeExpDenom L M α)‖ ^ 2 := by linarith
    have hle : ‖aeval (y * Complex.I) (mixedPadeExpNum L M α)‖ ≤
        ‖aeval (y * Complex.I) (mixedPadeExpDenom L M α)‖ :=
      (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
    dsimp [Rfn]
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hq0)).mpr hle
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖Rfn z‖ ≤ 1 := by
    have htend := tendsto_mixedPadeExp_cobounded hlt α
    have hball : Metric.ball ((-1 : ℂ) ^ M * α) (1 - α) ∈ 𝓝 ((-1 : ℂ) ^ M * α) :=
      Metric.ball_mem_nhds _ (sub_pos.mpr hαlt1)
    obtain ⟨R₁, -, hR₁⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).mem_iff.mp (htend hball)
    refine ⟨max R₁ 0, fun z hz ↦ ?_⟩
    have hmem : Rfn z ∈ Metric.ball ((-1 : ℂ) ^ M * α) (1 - α) :=
      hR₁ ((le_max_left R₁ 0).trans hz)
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    have hlim_norm : ‖(-1 : ℂ) ^ M * α‖ = α := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hα0]
    have htri : ‖Rfn z‖ ≤ ‖Rfn z - (-1 : ℂ) ^ M * α‖ + ‖(-1 : ℂ) ^ M * α‖ := by
      calc
        ‖Rfn z‖ = ‖(Rfn z - (-1 : ℂ) ^ M * α) + (-1 : ℂ) ^ M * α‖ := by ring_nf
        _ ≤ ‖Rfn z - (-1 : ℂ) ^ M * α‖ + ‖(-1 : ℂ) ^ M * α‖ := norm_add_le _ _
    linarith [hmem]
  -- Step 3: Apply the maximum modulus principle on the bounded left half-disk U.
  intro z₀ hz₀
  rcases lt_or_eq_of_le hz₀ with hz₀_lt | hz₀_eq
  · set B := max R₀ (‖z₀‖ + 1)
    let U : Set ℂ := {z : ℂ | z.re < 0 ∧ ‖z‖ < B}
    have hU_bdd : Bornology.IsBounded U :=
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := B)).subset
        fun z hz ↦ by simp [Metric.mem_ball, dist_zero_right, hz.2]
    have hU_eq : U = {z : ℂ | z.re < 0} ∩ Metric.ball (0 : ℂ) B := by
      ext z; simp [U, Metric.mem_ball, dist_zero_right]
    have hU_open : IsOpen U :=
      hU_eq ▸ (isOpen_lt Complex.continuous_re continuous_const).inter Metric.isOpen_ball
    let Cbar : Set ℂ := {z : ℂ | z.re ≤ 0 ∧ ‖z‖ ≤ B}
    have hCbar_eq : Cbar = {z : ℂ | z.re ≤ 0} ∩ Metric.closedBall (0 : ℂ) B := by
      ext z; simp [Cbar, Metric.mem_closedBall, dist_zero_right]
    have hcl_sub : closure U ⊆ Cbar :=
      (hCbar_eq ▸ (isClosed_le Complex.continuous_re continuous_const).inter
        Metric.isClosed_closedBall).closure_subset_iff.mpr
        fun z (hz : z.re < 0 ∧ ‖z‖ < B) ↦ ⟨hz.1.le, hz.2.le⟩
    have hdiff : DiffContOnCl ℂ Rfn U := by
      have hNdiff : Differentiable ℂ (fun z : ℂ ↦ aeval z (mixedPadeExpNum L M α)) := fun z ↦ by
        simpa only [aeval_def, eval_map] using
          ((mixedPadeExpNum L M α).map (algebraMap ℝ ℂ)).differentiable z
      have hDdiff : Differentiable ℂ (fun z : ℂ ↦ aeval z (mixedPadeExpDenom L M α)) := fun z ↦ by
        simpa only [aeval_def, eval_map] using
          ((mixedPadeExpDenom L M α).map (algebraMap ℝ ℂ)).differentiable z
      refine ⟨fun z hz ↦ (hNdiff.differentiableAt.div hDdiff.differentiableAt
          (aeval_mixedPadeExpDenom_ne_zero hM hML hLM hα0 hα1
            (hcl_sub (subset_closure hz)).1)).differentiableWithinAt, ?_⟩
      exact hNdiff.continuous.continuousOn.div hDdiff.continuous.continuousOn
        fun z hz ↦ aeval_mixedPadeExpDenom_ne_zero hM hML hLM hα0 hα1 (hcl_sub hz).1
    have hfrontier : ∀ z ∈ frontier U, ‖Rfn z‖ ≤ 1 := fun z hz ↦ by
      rw [hU_open.frontier_eq] at hz
      have hcz := hcl_sub hz.1
      by_cases hre0 : z.re = 0
      · have hz_im : z = z.im * Complex.I := by apply Complex.ext <;> simp [hre0]
        rw [hz_im]
        exact himag z.im
      · have hnorm_ge : B ≤ ‖z‖ := by
          by_contra! hlt_norm
          exact hz.2 ⟨lt_of_le_of_ne hcz.1 hre0, hlt_norm⟩
        exact hR₀ z ((le_max_left R₀ (‖z₀‖ + 1)).trans hnorm_ge)
    have hz₀_mem : z₀ ∈ closure U := subset_closure ⟨hz₀_lt, by
      have : ‖z₀‖ < ‖z₀‖ + 1 := lt_add_one _
      exact this.trans_le (le_max_right _ _)⟩
    exact Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hdiff hfrontier hz₀_mem
  · have hz_im : z₀ = z₀.im * Complex.I := by apply Complex.ext <;> simp [hz₀_eq]
    rw [hz_im]
    exact himag z₀.im

/-- Sharpness of the Ehle bound $M - 2 \le L$: for $(L, M) = (0, 3)$ and every convex blending
parameter $\alpha \in [0, 1)$, the mixed-order Padé rational function fails $A$-stability at
$z = i$, satisfying $|Q_{0,3;\alpha}(i)|^2 < |P_{0,3;\alpha}(i)|^2$. -/
theorem not_isAStableAmplification_mixedPadeExp_zero_three {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ¬ Dahlquist.IsAStableAmplification
        (fun z : ℂ ↦ aeval z (mixedPadeExpNum 0 3 α) / aeval z (mixedPadeExpDenom 0 3 α)) := by
  intro hA
  have h1 := hA Complex.I (by simp)
  -- Step 1: Evaluate numerator and denominator at z = i.
  have hP_eval : aeval Complex.I (mixedPadeExpNum 0 3 α) =
      ((6 + 102 * α : ℝ) : ℂ) + ((59 * α : ℝ) : ℂ) * Complex.I := by
    have hcoeff3 : ∀ j : ℕ, (scaledPadeExpNum 3 3).coeff j =
        if j = 0 then 120 else if j = 1 then 60 else if j = 2 then 12 else
        if j = 3 then 1 else 0 := fun j ↦ by
      rw [coeff_scaledPadeExpNum]
      rcases j with _ | _ | _ | _ | j <;> simp [Nat.factorial] <;> norm_num
    have hcoeff0 : ∀ j : ℕ, (scaledPadeExpNum 0 3).coeff j = if j = 0 then 6 else 0 := fun j ↦ by
      rw [coeff_scaledPadeExpNum]
      cases j <;> simp [Nat.factorial]
    have hd3 : (scaledPadeExpNum 3 3).natDegree < 4 := by simp [natDegree_scaledPadeExpNum]
    have hd0 : (scaledPadeExpNum 0 3).natDegree < 1 := by simp [natDegree_scaledPadeExpNum]
    rw [mixedPadeExpNum_def, map_add, map_mul, map_mul, aeval_C, aeval_C, aeval_map_algebraMap,
      aeval_map_algebraMap, aeval_eq_sum_range' hd3, aeval_eq_sum_range' hd0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Algebra.smul_def,
      Complex.coe_algebraMap, pow_zero, pow_one, mul_one, hcoeff3, hcoeff0]
    norm_num [Complex.I_sq]
    ring
  have hQ_eval : aeval Complex.I (mixedPadeExpDenom 0 3 α) =
      ((3 + 105 * α : ℝ) : ℂ) - ((5 + 54 * α : ℝ) : ℂ) * Complex.I := by
    have hcoeff3 : ∀ j : ℕ, (scaledPadeExpDenom 3 3).coeff j =
        if j = 0 then 120 else if j = 1 then -60 else if j = 2 then 12 else
        if j = 3 then -1 else 0 := fun j ↦ by
      rw [coeff_scaledPadeExpDenom]
      rcases j with _ | _ | _ | _ | j <;> simp [Nat.factorial] <;> norm_num
    have hcoeff0 : ∀ j : ℕ, (scaledPadeExpDenom 0 3).coeff j =
        if j = 0 then 6 else if j = 1 then -6 else if j = 2 then 3 else
        if j = 3 then -1 else 0 := fun j ↦ by
      rw [coeff_scaledPadeExpDenom]
      rcases j with _ | _ | _ | _ | j <;> simp [Nat.factorial] <;> norm_num
    have hd3 : (scaledPadeExpDenom 3 3).natDegree < 4 := by simp [natDegree_scaledPadeExpDenom]
    have hd0 : (scaledPadeExpDenom 0 3).natDegree < 4 := by simp [natDegree_scaledPadeExpDenom]
    rw [mixedPadeExpDenom_def, map_add, map_mul, map_mul, aeval_C, aeval_C, aeval_map_algebraMap,
      aeval_map_algebraMap, aeval_eq_sum_range' hd3, aeval_eq_sum_range' hd0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Algebra.smul_def,
      Complex.coe_algebraMap, pow_zero, pow_one, mul_one, hcoeff3, hcoeff0]
    norm_num [Complex.I_sq]
    ring
  -- Step 2: Compare squared moduli |P(i)|^2 - |Q(i)|^2 = 2 (1 - α) (1 + 28 α) > 0.
  have hPnormSq : ‖aeval Complex.I (mixedPadeExpNum 0 3 α)‖ ^ 2 =
      (6 + 102 * α) ^ 2 + (59 * α) ^ 2 := by
    rw [hP_eval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  have hQnormSq : ‖aeval Complex.I (mixedPadeExpDenom 0 3 α)‖ ^ 2 =
      (3 + 105 * α) ^ 2 + (5 + 54 * α) ^ 2 := by
    rw [hQ_eval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    ring
  have hQ_pos : 0 < ‖aeval Complex.I (mixedPadeExpDenom 0 3 α)‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hsq0 := hQnormSq
    rw [h0, norm_zero, sq, mul_zero] at hsq0
    nlinarith [sq_nonneg (3 + 105 * α), sq_nonneg (5 + 54 * α)]
  have hdiff : ‖aeval Complex.I (mixedPadeExpNum 0 3 α)‖ ^ 2 -
      ‖aeval Complex.I (mixedPadeExpDenom 0 3 α)‖ ^ 2 = 2 * (1 - α) * (1 + 28 * α) := by
    rw [hPnormSq, hQnormSq]; ring
  have hlt : ‖aeval Complex.I (mixedPadeExpDenom 0 3 α)‖ ^ 2 <
      ‖aeval Complex.I (mixedPadeExpNum 0 3 α)‖ ^ 2 := by
    have : 0 < 2 * (1 - α) * (1 + 28 * α) := by positivity
    linarith
  rw [norm_div, div_le_one hQ_pos] at h1
  nlinarith [norm_nonneg (aeval Complex.I (mixedPadeExpNum 0 3 α)), hQ_pos]

/-- Non-vacuity witness for mixed-order Padé $A$-stability: $(L, M, \alpha) = (1, 2, 1 / 2)$. -/
theorem exists_isAStableAmplification_mixedPadeExp :
    ∃ L M : ℕ, ∃ α : ℝ, 1 ≤ M ∧ M - 2 ≤ L ∧ L < M ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧
      Dahlquist.IsAStableAmplification
        (fun z : ℂ ↦ aeval z (mixedPadeExpNum L M α) / aeval z (mixedPadeExpDenom L M α)) :=
  ⟨1, 2, 1 / 2, by decide, by decide, by decide, ⟨by norm_num, by norm_num⟩,
    isAStableAmplification_mixedPadeExp (by decide) (by decide) (by decide) (by norm_num)
      (by norm_num)⟩

/-- Non-tautology witness showing that the $M - 2 \le L$ hypothesis cannot be dropped. -/
theorem exists_not_isAStableAmplification_mixedPadeExp :
    ∃ L M : ℕ, ∃ α ∈ Set.Ico (0 : ℝ) 1,
      ¬ Dahlquist.IsAStableAmplification
        (fun z : ℂ ↦ aeval z (mixedPadeExpNum L M α) / aeval z (mixedPadeExpDenom L M α)) :=
  ⟨0, 3, 0, ⟨le_rfl, zero_lt_one⟩,
    not_isAStableAmplification_mixedPadeExp_zero_three le_rfl zero_lt_one⟩

end MixedPadeAStable

end Polynomial
