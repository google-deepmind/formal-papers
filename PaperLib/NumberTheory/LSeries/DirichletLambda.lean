module

public import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
public import PaperLib.NumberTheory.LSeries.HurwitzLerchZeta

import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# The Dirichlet Lambda Function and Hurwitz–Lerch Half-Shift Specializations

This module defines the Dirichlet lambda function
$$\lambda(s) = (1 - 2^{-s})\,\zeta(s)$$
on $\mathbb{C}$, establishes its odd-denominator Dirichlet series expansion
$$\lambda(s) = \sum_{j=0}^{\infty} \frac{1}{(2j + 1)^s}$$
on the half-plane $\mathrm{Re}(s) > 1$ together with its real-axis properties, and proves the
Hurwitz–Lerch half-shift ($a = 1/2$) specializations
$$\Phi(-1, s, 1/2) = 2^s \beta(s), \qquad
  \Phi(1, s, 1/2) = 2^s \lambda(s) = (2^s - 1)\,\zeta(s)$$
and their binary unification for $\varepsilon \in \{0, 1\}$.

## Main declarations

- `DirichletLambda.dirichletLambda`, `DirichletLambda.dirichletLambda_def`,
  `DirichletLambda.two_cpow_mul_dirichletLambda`: definition of $\lambda(s) = (1 - 2^{-s})\zeta(s)$
  and the rescaled relation $2^s \lambda(s) = (2^s - 1)\zeta(s)$.
- `DirichletLambda.dirichletLambdaTerm`, `DirichletLambda.dirichletLambdaTerm_def`,
  `DirichletLambda.dirichletLambdaTerm_zero`, `DirichletLambda.summable_dirichletLambdaTerm`,
  `DirichletLambda.hasSum_dirichletLambda`, `DirichletLambda.tsum_dirichletLambda`:
  odd-reciprocal series terms $1 / (2j + 1)^s$ and unconditional convergence to $\lambda(s)$ for
  $\mathrm{Re}(s) > 1$.
- `DirichletLambda.dirichletLambda_ofReal_im`, `DirichletLambda.dirichletLambda_ofReal_re`,
  `DirichletLambda.dirichletLambda_pos_of_one_lt`: real-valuedness on $\mathbb{R}$ and strict
  positivity on $(1, \infty)$.
- `DirichletLambda.forall_add_one_half_ne_zero`, `DirichletLambda.hurwitzLerchZeta_neg_one_half`,
  `DirichletLambda.hurwitzLerchZeta_one_half_eq_dirichletLambda`,
  `DirichletLambda.hurwitzLerchZeta_one_half`,
  `DirichletLambda.hurwitzLerchZeta_neg_one_half_ofReal_re`,
  `DirichletLambda.hurwitzLerchZeta_neg_one_half_ofReal_im`,
  `DirichletLambda.hurwitzLerchZeta_one_half_ofReal_re`,
  `DirichletLambda.hurwitzLerchZeta_one_half_ofReal_im`,
  `DirichletLambda.hurwitzLerchZeta_binary_zero`, `DirichletLambda.hurwitzLerchZeta_binary_one`,
  `DirichletLambda.hurwitzLerchZeta_binary_nat_re`,
  `DirichletLambda.hurwitzLerchZeta_binary_nat_im`: half-shift specializations of
  `hurwitzLerchZeta` at $a = 1/2$ to `PaperLib.DirichletBeta.dirichletBeta` and `riemannZeta`,
  their real-axis real and imaginary parts for $\sigma > 1$, and binary parameter evaluations.

## References

* Luc Ramsès Talla Waffo, *Dirichlet Beta Analogues, Sign Alternation, and Lerch Unification of
  Hyperbolic and Logarithmic Tangent Integrals*, arXiv:2608.27717 (2026) (source licensed under
  CC BY 4.0).
-/

public section

namespace DirichletLambda

open Complex

section DefinitionAndSeries

/-- The Dirichlet lambda function $\lambda(s) = (1 - 2^{-s})\,\zeta(s)$. -/
noncomputable def dirichletLambda (s : ℂ) : ℂ :=
  (1 - (2 : ℂ) ^ (-s)) * riemannZeta s

/-- Definitional formula for `dirichletLambda`. -/
theorem dirichletLambda_def (s : ℂ) :
    dirichletLambda s = (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
  rfl

/-- Rescaled relation $2^s \lambda(s) = (2^s - 1)\,\zeta(s)$. -/
theorem two_cpow_mul_dirichletLambda (s : ℂ) :
    (2 : ℂ) ^ s * dirichletLambda s = ((2 : ℂ) ^ s - 1) * riemannZeta s := by
  have h2 : (2 : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (.inl two_ne_zero)
  rw [dirichletLambda_def, ← mul_assoc, mul_sub, mul_one, cpow_neg, mul_inv_cancel₀ h2]

/-- The $j$-th odd-reciprocal term $1 / (2j + 1)^s$ of the Dirichlet lambda series. -/
noncomputable def dirichletLambdaTerm (s : ℂ) (j : ℕ) : ℂ :=
  1 / (2 * (j : ℂ) + 1) ^ s

/-- Explicit unfolding formula for `dirichletLambdaTerm`. -/
theorem dirichletLambdaTerm_def (s : ℂ) (j : ℕ) :
    dirichletLambdaTerm s j = 1 / (2 * (j : ℂ) + 1) ^ s := by
  rfl

/-- At index $j = 0$, the initial Dirichlet lambda term equals $1$. -/
@[simp, grind =]
theorem dirichletLambdaTerm_zero (s : ℂ) : dirichletLambdaTerm s 0 = 1 := by
  simp [dirichletLambdaTerm_def]

/-- On the half-plane $\mathrm{Re}(s) > 1$, the odd-reciprocal Dirichlet series
$\sum_{j=0}^{\infty} \frac{1}{(2j + 1)^s}$ has unconditional sum `dirichletLambda s`. -/
theorem hasSum_dirichletLambda {s : ℂ} (hs : 1 < s.re) :
    HasSum (dirichletLambdaTerm s) (dirichletLambda s) := by
  rw [dirichletLambda_def]
  refine (TauCeti.hasSum_two_mul_add_one_cpow_neg_riemannZeta hs).congr_fun fun j ↦ ?_
  rw [dirichletLambdaTerm_def, cpow_neg, one_div]

/-- On the half-plane $\mathrm{Re}(s) > 1$, the odd-reciprocal series `dirichletLambdaTerm s` is
summable (converges absolutely). -/
theorem summable_dirichletLambdaTerm {s : ℂ} (hs : 1 < s.re) :
    Summable (dirichletLambdaTerm s) :=
  (hasSum_dirichletLambda hs).summable

/-- On the half-plane $\mathrm{Re}(s) > 1$,
$\sum_{j=0}^{\infty} \frac{1}{(2j + 1)^s} = \lambda(s)$. -/
theorem tsum_dirichletLambda {s : ℂ} (hs : 1 < s.re) :
    (∑' j : ℕ, 1 / (2 * (j : ℂ) + 1) ^ s) = dirichletLambda s := by
  simpa [dirichletLambdaTerm_def] using (hasSum_dirichletLambda hs).tsum_eq

private lemma riemannZeta_ofReal_im (σ : ℝ) : (riemannZeta (σ : ℂ)).im = 0 := by
  simpa using (congrArg Complex.im (TauCeti.ofReal_riemannZeta_ofReal_re σ)).symm

private lemma one_sub_two_cpow_neg_ofReal (σ : ℝ) :
    (1 : ℂ) - (2 : ℂ) ^ (-(σ : ℂ)) = (((1 - (2 : ℝ) ^ (-σ) : ℝ) : ℂ)) := by
  rw [ofReal_sub, ofReal_one, ← ofReal_neg, ofReal_cpow zero_le_two, ofReal_ofNat]

/-- For every real number $\sigma \in \mathbb{R}$, $\lambda(\sigma)$ has zero imaginary part. -/
theorem dirichletLambda_ofReal_im (σ : ℝ) : (dirichletLambda (σ : ℂ)).im = 0 := by
  rw [dirichletLambda_def, one_sub_two_cpow_neg_ofReal, im_ofReal_mul, riemannZeta_ofReal_im,
    mul_zero]

/-- For every real number $\sigma \in \mathbb{R}$,
$\mathrm{Re}\,\lambda(\sigma) = (1 - 2^{-\sigma})\,\mathrm{Re}\,\zeta(\sigma)$. -/
theorem dirichletLambda_ofReal_re (σ : ℝ) :
    (dirichletLambda (σ : ℂ)).re = (1 - (2 : ℝ) ^ (-σ)) * (riemannZeta (σ : ℂ)).re := by
  rw [dirichletLambda_def, one_sub_two_cpow_neg_ofReal, re_ofReal_mul]

/-- For every real number $\sigma > 1$, $\mathrm{Re}\,\lambda(\sigma) > 0$. -/
theorem dirichletLambda_pos_of_one_lt {σ : ℝ} (hσ : 1 < σ) :
    0 < (dirichletLambda (σ : ℂ)).re := by
  rw [dirichletLambda_ofReal_re]
  have hpow : (2 : ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  exact mul_pos (sub_pos.mpr hpow) (riemannZeta_re_pos_of_one_lt hσ)

end DefinitionAndSeries

section HurwitzLerchHalfShift

/-- For every $n \in \mathbb{N}$, $(n : \mathbb{C}) + 1 / 2 \neq 0$. -/
theorem forall_add_one_half_ne_zero (n : ℕ) : (n : ℂ) + (1 / 2 : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, natCast_re, one_div, inv_re, re_ofNat, normSq_ofNat, zero_re] at hre
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private lemma two_mul_add_one_cpow_eq (s : ℂ) (n : ℕ) :
    (2 * (n : ℂ) + 1) ^ s = ((n : ℂ) + (1 / 2 : ℂ)) ^ s * (2 : ℂ) ^ s := by
  have ha : (0 : ℝ) ≤ (n : ℝ) + 1 / 2 := by positivity
  have hmul : (2 * (n : ℂ) + 1 : ℂ) = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * (2 : ℂ) := by
    push_cast
    ring
  rw [hmul, ofReal_mul_cpow ha]
  push_cast
  rfl

private lemma div_add_one_half_cpow (z s : ℂ) (n : ℕ) :
    z ^ n / ((n : ℂ) + (1 / 2 : ℂ)) ^ s = (2 : ℂ) ^ s * (z ^ n / (2 * (n : ℂ) + 1) ^ s) := by
  have h2 : (2 : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (.inl two_ne_zero)
  have hn : ((n : ℂ) + (1 / 2 : ℂ)) ^ s ≠ 0 :=
    cpow_ne_zero_iff.mpr (.inl (forall_add_one_half_ne_zero n))
  rw [two_mul_add_one_cpow_eq]
  field_simp [h2, hn]

/-- Half-shift specialization of `hurwitzLerchZeta` at $z = -1, a = 1 / 2$: for
$\mathrm{Re}(s) > 1$, $\Phi(-1, s, 1 / 2) = 2^s \beta(s)$. -/
theorem hurwitzLerchZeta_neg_one_half {s : ℂ} (hs : 1 < s.re) :
    hurwitzLerchZeta (-1) s (1 / 2) = (2 : ℂ) ^ s * PaperLib.DirichletBeta.dirichletBeta s := by
  rw [hurwitzLerchZeta_of_forall_add_ne_zero (-1) s forall_add_one_half_ne_zero,
    ← PaperLib.DirichletBeta.tsum_dirichletBeta hs, ← tsum_mul_left]
  exact tsum_congr fun n ↦ div_add_one_half_cpow (-1) s n

/-- Half-shift specialization of `hurwitzLerchZeta` at $z = 1, a = 1 / 2$ in terms of
`dirichletLambda`: for $\mathrm{Re}(s) > 1$, $\Phi(1, s, 1 / 2) = 2^s \lambda(s)$. -/
theorem hurwitzLerchZeta_one_half_eq_dirichletLambda {s : ℂ} (hs : 1 < s.re) :
    hurwitzLerchZeta 1 s (1 / 2) = (2 : ℂ) ^ s * dirichletLambda s := by
  rw [hurwitzLerchZeta_of_forall_add_ne_zero 1 s forall_add_one_half_ne_zero,
    ← tsum_dirichletLambda hs, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simpa only [one_pow] using div_add_one_half_cpow 1 s n

/-- Half-shift specialization of `hurwitzLerchZeta` at $z = 1, a = 1 / 2$ in terms of
`riemannZeta`: for $\mathrm{Re}(s) > 1$, $\Phi(1, s, 1 / 2) = (2^s - 1)\,\zeta(s)$. -/
theorem hurwitzLerchZeta_one_half {s : ℂ} (hs : 1 < s.re) :
    hurwitzLerchZeta 1 s (1 / 2) = ((2 : ℂ) ^ s - 1) * riemannZeta s := by
  rw [hurwitzLerchZeta_one_half_eq_dirichletLambda hs, two_cpow_mul_dirichletLambda]

/-- Binary parameter unification at $\varepsilon = 0$: for $\mathrm{Re}(s) > 1$,
$\Phi(2 \cdot 0 - 1, s, 1 / 2) = 2^s \beta(s)$. -/
theorem hurwitzLerchZeta_binary_zero {s : ℂ} (hs : 1 < s.re) :
    hurwitzLerchZeta (2 * (0 : ℂ) - 1) s (1 / 2) =
      (2 : ℂ) ^ s * PaperLib.DirichletBeta.dirichletBeta s := by
  rw [show (2 * (0 : ℂ) - 1 : ℂ) = -1 by ring, hurwitzLerchZeta_neg_one_half hs]

/-- Binary parameter unification at $\varepsilon = 1$: for $\mathrm{Re}(s) > 1$,
$\Phi(2 \cdot 1 - 1, s, 1 / 2) = (2^s - 1)\,\zeta(s)$. -/
theorem hurwitzLerchZeta_binary_one {s : ℂ} (hs : 1 < s.re) :
    hurwitzLerchZeta (2 * (1 : ℂ) - 1) s (1 / 2) = ((2 : ℂ) ^ s - 1) * riemannZeta s := by
  rw [show (2 * (1 : ℂ) - 1 : ℂ) = 1 by ring, hurwitzLerchZeta_one_half hs]

/-- Real part of the binary Hurwitz–Lerch half-shift evaluation
$\Phi(2\varepsilon - 1, 2p + \varepsilon, 1 / 2)$ for integer $p \ge 1$ and
$\varepsilon \in \{0, 1\}$. -/
theorem hurwitzLerchZeta_binary_nat_re {p ε : ℕ} (hp : 1 ≤ p) (hε : ε = 0 ∨ ε = 1) :
    (hurwitzLerchZeta (2 * (ε : ℂ) - 1) (2 * (p : ℂ) + (ε : ℂ)) (1 / 2)).re =
      if ε = 0 then (2 : ℝ) ^ (2 * p) * (PaperLib.DirichletBeta.dirichletBeta (2 * (p : ℂ))).re
      else ((2 : ℝ) ^ (2 * p + 1) - 1) * (riemannZeta (2 * (p : ℂ) + 1)).re := by
  rcases hε with rfl | rfl
  · have hs : 1 < (2 * (p : ℂ)).re := by
      have hpR : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
      simp only [mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero]
      linarith
    have hpow : (2 : ℂ) ^ (2 * (p : ℂ)) = ((((2 : ℝ) ^ (2 * p) : ℝ) : ℂ)) := by
      rw [show (2 * (p : ℂ) : ℂ) = ((2 * p : ℕ) : ℂ) by push_cast; rfl, cpow_natCast]
      push_cast
      rfl
    simp only [Nat.cast_zero, add_zero, ↓reduceIte, hurwitzLerchZeta_binary_zero hs, hpow,
      re_ofReal_mul]
  · have hs : 1 < (2 * (p : ℂ) + 1).re := by
      have hpR : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
      simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
        one_re]
      linarith
    have hpow : (2 : ℂ) ^ (2 * (p : ℂ) + 1) - 1 =
        ((((2 : ℝ) ^ (2 * p + 1) - 1 : ℝ) : ℂ)) := by
      rw [show (2 * (p : ℂ) + 1 : ℂ) = ((2 * p + 1 : ℕ) : ℂ) by push_cast; rfl, cpow_natCast]
      push_cast
      rfl
    simp only [Nat.cast_one, one_ne_zero, ↓reduceIte, hurwitzLerchZeta_binary_one hs, hpow,
      re_ofReal_mul]

/-- Vanishing imaginary part of the binary Hurwitz–Lerch half-shift evaluation
$\Phi(2\varepsilon - 1, 2p + \varepsilon, 1 / 2)$ for integer $p \ge 1$ and
$\varepsilon \in \{0, 1\}$. -/
theorem hurwitzLerchZeta_binary_nat_im {p ε : ℕ} (hp : 1 ≤ p) (hε : ε = 0 ∨ ε = 1) :
    (hurwitzLerchZeta (2 * (ε : ℂ) - 1) (2 * (p : ℂ) + (ε : ℂ)) (1 / 2)).im = 0 := by
  rcases hε with rfl | rfl
  · have hs : 1 < (2 * (p : ℂ)).re := by
      have hpR : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
      simp only [mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero]
      linarith
    have hpow : (2 : ℂ) ^ (2 * (p : ℂ)) = ((((2 : ℝ) ^ (2 * p) : ℝ) : ℂ)) := by
      rw [show (2 * (p : ℂ) : ℂ) = ((2 * p : ℕ) : ℂ) by push_cast; rfl, cpow_natCast]
      push_cast
      rfl
    have him : (PaperLib.DirichletBeta.dirichletBeta (2 * (p : ℂ))).im = 0 := by
      simpa using PaperLib.DirichletBeta.dirichletBeta_ofReal_im (2 * (p : ℝ))
    rw [Nat.cast_zero, add_zero, hurwitzLerchZeta_binary_zero hs, hpow, im_ofReal_mul, him,
      mul_zero]
  · have hs : 1 < (2 * (p : ℂ) + 1).re := by
      have hpR : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
      simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
        one_re]
      linarith
    have hpow : (2 : ℂ) ^ (2 * (p : ℂ) + 1) - 1 =
        ((((2 : ℝ) ^ (2 * p + 1) - 1 : ℝ) : ℂ)) := by
      rw [show (2 * (p : ℂ) + 1 : ℂ) = ((2 * p + 1 : ℕ) : ℂ) by push_cast; rfl, cpow_natCast]
      push_cast
      rfl
    have him : (riemannZeta (2 * (p : ℂ) + 1)).im = 0 := by
      simpa using riemannZeta_ofReal_im (2 * (p : ℝ) + 1)
    rw [Nat.cast_one, hurwitzLerchZeta_binary_one hs, hpow, im_ofReal_mul, him, mul_zero]

end HurwitzLerchHalfShift

end DirichletLambda
