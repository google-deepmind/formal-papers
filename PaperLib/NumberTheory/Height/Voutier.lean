/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.NumberTheory.Height.Absolute

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import PaperLib.NumberTheory.MahlerMeasure.CantorStraus
import PaperLib.NumberTheory.Prime.ChebyshevEffective
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Voutier's Effective Lower Bound on the Mahler Measure and Weil Height

For an algebraic number $x$ of degree $d = [\mathbb{Q}(x) : \mathbb{Q}] \ge 3$ over $\mathbb{Q}$
that is not a root of unity, Voutier (1996) strengthened Dobrowolski's quantitative Lehmer bound to
the completely explicit inequality
$$\log M(x) > \frac{1}{4} \left(\frac{\log \log d}{\log d}\right)^3,$$
where $M(x)$ is the Mahler measure of the primitive minimal polynomial of $x$ over $\mathbb{Z}$.
Because $\frac{1}{4} (\log \log 2 / \log 2)^3 < 0 < \log M(x)$ in degree $d = 2$ as well, the same
lower bound holds uniformly for all degrees $d \ge 2$. Dividing by $d$ via
$\log M(x) = d \cdot h(x)$ yields the corresponding effective lower bound for the absolute
logarithmic Weil height $h(x)$, and evaluating on complex roots transfers the inequality to monic
irreducible non-cyclotomic polynomials in $\mathbb{Z}[X]$.

All results in this file are proved unconditionally under standard Lean axioms by combining the
Cantor–Straus confluent Vandermonde method and Capelli degree-drop reduction
(`PaperLib.NumberTheory.MahlerMeasure.CantorStraus`) with effective Chebyshev prime-interval bounds
(`PaperLib.NumberTheory.Prime.ChebyshevEffective`) in the asymptotic regime $\log d \ge 180$ and
an explicit verified family of $18$ prime-interval certificates covering $1 < \log d < 180$.

## Main declarations

* `NumberField.voutierBound`, `NumberField.voutierBound_def`, `NumberField.voutierBound_zero`,
  `NumberField.voutierBound_one`, `NumberField.voutierBound_two_neg`,
  `NumberField.voutierBound_pos`, `NumberField.voutierBound_le_inv_four_mul_exp_three`:
  the explicit Voutier lower-bound expression
  $\mathrm{voutierBound}(d) = \frac{1}{4} (\log \log d / \log d)^3$, its sign for $d = 2$ and
  $d \ge 3$, and its global upper bound $1 / (4 e^3)$.
* `NumberField.voutier_log_mahlerMeasure_gt_of_two_le_leadingCoeff`,
  `NumberField.voutier_log_mahlerMeasure_gt_of_natDegree_eq_two`:
  elementary special cases for non-monic algebraic numbers ($a_0 \ge 2$) and quadratic algebraic
  numbers ($d = 2$).
* `NumberField.exists_rootOfUnity_log_mahlerMeasure_lt_voutierBound`:
  hypothesis-sharpness witness showing that a primitive $5$-th root of unity
  $\zeta_5 \in \mathbb{C}$ satisfies $d = 4 \ge 3$ and
  $\log M(\zeta_5) = 0 < \mathrm{voutierBound}(4)$.
* `NumberField.voutier_log_mahlerMeasure_gt`:
  Corollary 2 of Voutier (1996) for algebraic elements of degree $d \ge 3$ over $\mathbb{Q}$ in any
  characteristic-zero field, proved unconditionally under standard Lean axioms.
* `NumberField.voutier_log_mahlerMeasure_gt_of_two_le`,
  `NumberField.voutier_mahlerMeasure_gt_exp`,
  `NumberField.voutier_absLogHeight₁_gt`,
  `NumberField.voutier_absMulHeight₁_gt_exp`,
  `NumberField.voutier_int_poly_log_mahlerMeasure_gt`,
  `NumberField.voutier_int_poly_log_mahlerMeasure_gt_of_irreducible_map_rat`:
  consequences for all degrees $d \ge 2$, absolute logarithmic and multiplicative Weil heights, and
  monic irreducible non-cyclotomic integer polynomials.

## References

* Piyush Kumar Jha, R. Thangadurai, *On Lehmer's Problem*, arXiv:2610.33631 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace NumberField

/-! ### Elementary analytic bounds -/

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h2 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-(1 / 6 : ℝ)) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) h1 6
  rw [← Real.exp_natCast_mul] at h2
  have hmul : (6 : ℕ) * -(1 / 6 : ℝ) = -1 := by norm_num
  rw [hmul, Real.exp_neg] at h2
  have h3 : (3 : ℝ)⁻¹ < (Real.exp 1)⁻¹ := by
    simpa only [one_div] using lt_of_lt_of_le (by norm_num : (1 / 3 : ℝ) < (5 / 6) ^ 6) h2
  exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1)).mp h3

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 := Real.log_le_log (by norm_num) h1
  rw [Real.log_exp, one_div, Real.log_inv] at h2
  linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) two_lt_exp_one
  rwa [Real.log_exp] at h

private lemma inv_four_mul_exp_three_lt_log_two : 1 / (4 * Real.exp 3) < Real.log 2 := by
  have hexp3 : (8 : ℝ) < Real.exp 3 := by
    have hpow : (2 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ two_lt_exp_one (by norm_num) (by decide)
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow
    exact hpow
  have hlt : 1 / (4 * Real.exp 3) < 1 / 32 := by
    refine one_div_lt_one_div_of_lt (by norm_num) ?_
    linarith
  exact lt_of_lt_of_le (hlt.trans (by norm_num : (1 / 32 : ℝ) < 1 / 2)) half_le_log_two

private lemma inv_four_mul_exp_three_lt_log_three_halves :
    1 / (4 * Real.exp 3) < Real.log (3 / 2 : ℝ) := by
  have hlog : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
    have h2 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hexp3 : (8 : ℝ) < Real.exp 3 := by
    have hpow : (2 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ two_lt_exp_one (by norm_num) (by decide)
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow
    exact hpow
  have hlt : 1 / (4 * Real.exp 3) < 1 / 32 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  linarith

private lemma log_two_gt_693147 : (693147 / 1000000 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma log_two_lt_693148 : Real.log 2 < 693148 / 1000000 := by
  linarith [Real.log_two_lt_d9]

private lemma inv_four_mul_exp_three_lt_100_div_8034 :
    1 / (4 * Real.exp 3) < 100 / 8034 := by
  have he : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (271828 / 100000 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
    pow_lt_pow_left₀ he (by norm_num) (by decide)
  rw [← Real.exp_natCast_mul] at hpow
  have hexp3 : (8034 / 100 : ℝ) < 4 * Real.exp 3 := by
    norm_num at hpow
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma log_div_self_antitone {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hlogx_ge : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at h
  set t : ℝ := y / x
  have ht_ge : 1 ≤ t := (one_le_div hx_pos).mpr hxy
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge
  have hyt : y = t * x := by simp [t, div_mul_cancel₀ _ hx_pos.ne']
  have hlogt : Real.log t ≤ (t - 1) * Real.log x := by
    calc Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
      _ = (t - 1) * 1 := by ring
      _ ≤ (t - 1) * Real.log x :=
          mul_le_mul_of_nonneg_left hlogx_ge (sub_nonneg.mpr ht_ge)
  have hlogy : Real.log y ≤ t * Real.log x := by
    rw [hyt, Real.log_mul ht_pos.ne' hx_pos.ne']
    linarith
  rw [div_le_div_iff₀ hy_pos hx_pos]
  calc Real.log y * x ≤ (t * Real.log x) * x := mul_le_mul_of_nonneg_right hlogy hx_pos.le
    _ = Real.log x * (t * x) := by ring
    _ = Real.log x * y := by rw [← hyt]

private lemma self_div_log_mono {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hlogx_pos : 0 < Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hx
    rw [Real.log_exp] at h; linarith
  have hlogy_pos : 0 < Real.log y := hlogx_pos.trans_le (Real.log_le_log hx_pos hxy)
  have h := log_div_self_antitone hx hxy
  rw [div_le_div_iff₀ hy_pos hx_pos] at h
  rw [div_le_div_iff₀ hlogx_pos hlogy_pos]
  linarith

/-! ### Voutier's bound function and unconditional properties -/

/-- Voutier's effective lower-bound function on algebraic degrees $d \in \mathbb{N}$:
$$\mathrm{voutierBound}(d) = \frac{1}{4}\left(\frac{\log \log d}{\log d}\right)^3.$$ -/
noncomputable def voutierBound (d : ℕ) : ℝ :=
  (1 / 4 : ℝ) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3

/-- Unfolding equation for `NumberField.voutierBound`. -/
theorem voutierBound_def (d : ℕ) :
    voutierBound d = (1 / 4 : ℝ) * (Real.log (Real.log (d : ℝ)) / Real.log (d : ℝ)) ^ 3 := by
  rfl

/-- At $d = 0$, `NumberField.voutierBound` evaluates to $0$. -/
@[simp]
theorem voutierBound_zero : voutierBound 0 = 0 := by
  simp [voutierBound]

/-- At $d = 1$, `NumberField.voutierBound` evaluates to $0$. -/
@[simp]
theorem voutierBound_one : voutierBound 1 = 0 := by
  simp [voutierBound]

/-- For every degree $d \ge 3$, `NumberField.voutierBound d` is strictly positive. -/
theorem voutierBound_pos {d : ℕ} (hd : 3 ≤ d) : 0 < voutierBound d := by
  rw [voutierBound_def]
  have hd_cast : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hexp_lt : Real.exp 1 < (d : ℝ) := lt_of_lt_of_le exp_one_lt_three hd_cast
  have hlog_gt_one : 1 < Real.log (d : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp_lt
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log (d : ℝ) := zero_lt_one.trans hlog_gt_one
  have hloglog_pos : 0 < Real.log (Real.log (d : ℝ)) := Real.log_pos hlog_gt_one
  positivity

/-- At $d = 2$, `NumberField.voutierBound 2` is strictly negative because $0 < \log 2 < 1$. -/
theorem voutierBound_two_neg : voutierBound 2 < 0 := by
  rw [voutierBound_def]
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log (2 : ℝ) < 1 := by simpa using log_two_lt_one
  have hloglog2_neg : Real.log (Real.log (2 : ℝ)) < 0 :=
    Real.log_neg hlog2_pos hlog2_lt_one
  have hdiv_neg : Real.log (Real.log (2 : ℝ)) / Real.log (2 : ℝ) < 0 :=
    div_neg_of_neg_of_pos hloglog2_neg hlog2_pos
  have hpow_neg : (Real.log (Real.log (2 : ℝ)) / Real.log (2 : ℝ)) ^ 3 < 0 :=
    Odd.pow_neg (by decide) hdiv_neg
  linarith

/-- Global upper bound $\mathrm{voutierBound}(d) \le \frac{1}{4 e^3}$ for all $d \in \mathbb{N}$,
attained along the real envelope $\frac{1}{4}(\log u / u)^3$ at $u = e$. -/
theorem voutierBound_le_inv_four_mul_exp_three (d : ℕ) :
    voutierBound d ≤ 1 / (4 * Real.exp 3) := by
  have hrhs_nonneg : (0 : ℝ) ≤ 1 / (4 * Real.exp 3) := by positivity
  rcases lt_or_ge d 3 with hd | hd
  · interval_cases d
    · simpa using hrhs_nonneg
    · simpa using hrhs_nonneg
    · exact voutierBound_two_neg.le.trans hrhs_nonneg
  · rw [voutierBound_def]
    set u : ℝ := Real.log (d : ℝ)
    have hd_cast : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hu_gt_one : 1 < u := by
      have h := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le exp_one_lt_three hd_cast)
      rwa [Real.log_exp] at h
    have hu_pos : 0 < u := zero_lt_one.trans hu_gt_one
    have hlog_u_nonneg : 0 ≤ Real.log u := (Real.log_pos hu_gt_one).le
    have hlog_div : Real.log u ≤ u / Real.exp 1 := by
      have h1 : Real.log (u / Real.exp 1) ≤ u / Real.exp 1 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hu_pos (Real.exp_pos 1))
      rw [Real.log_div hu_pos.ne' (Real.exp_ne_zero 1), Real.log_exp] at h1
      linarith
    have hquot : Real.log u / u ≤ (Real.exp 1)⁻¹ := by
      rw [div_le_iff₀ hu_pos]
      calc
        Real.log u ≤ u / Real.exp 1 := hlog_div
        _ = (Real.exp 1)⁻¹ * u := by ring
    have hpow : (Real.log u / u) ^ 3 ≤ ((Real.exp 1)⁻¹) ^ 3 :=
      pow_le_pow_left₀ (div_nonneg hlog_u_nonneg hu_pos.le) hquot 3
    have hexp3 : ((Real.exp 1)⁻¹) ^ 3 = (Real.exp 3)⁻¹ := by
      rw [inv_pow, ← Real.exp_natCast_mul]
      norm_num
    rw [hexp3] at hpow
    calc
      (1 / 4 : ℝ) * (Real.log u / u) ^ 3 ≤ (1 / 4 : ℝ) * (Real.exp 3)⁻¹ :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 1 / (4 * Real.exp 3) := by ring

/-! ### Unconditional base cases and hypothesis sharpness -/

/-- **Unconditional non-monic base case.** Whenever the primitive minimal polynomial of $x$ over
$\mathbb{Z}$ has leading coefficient $a_0 \ge 2$, the Mahler measure satisfies $M(x) \ge a_0 \ge 2$,
so $\mathrm{voutierBound}(d) \le \frac{1}{4 e^3} < \log 2 \le \log M(x)$ holds unconditionally for
every $d \in \mathbb{N}$ under standard Lean axioms. -/
theorem voutier_log_mahlerMeasure_gt_of_two_le_leadingCoeff {F : Type*} [Field F] [CharZero F]
    {x : F} (hlead : 2 ≤ (TauCeti.primitiveMinpoly x).leadingCoeff) (d : ℕ) :
    voutierBound d < Real.log (TauCeti.mahlerMeasure x) := by
  have hlead_real : (2 : ℝ) ≤ ((TauCeti.primitiveMinpoly x).leadingCoeff : ℝ) := by
    exact_mod_cast hlead
  have hmahler_ge_two : (2 : ℝ) ≤ TauCeti.mahlerMeasure x :=
    hlead_real.trans (TauCeti.leadingCoeff_le_mahlerMeasure x)
  have hlog_ge : Real.log 2 ≤ Real.log (TauCeti.mahlerMeasure x) :=
    Real.log_le_log (by norm_num) hmahler_ge_two
  exact (voutierBound_le_inv_four_mul_exp_three d).trans_lt
    (inv_four_mul_exp_three_lt_log_two.trans_le hlog_ge)

/-- **Unconditional quadratic base case ($d = 2$).** Every algebraic element $x$ of degree $2$ over
$\mathbb{Q}$ that is not a root of unity satisfies $M(x) > 1$ by Kronecker's theorem, whence
$\mathrm{voutierBound}(2) < 0 < \log M(x)$ under standard Lean axioms. -/
theorem voutier_log_mahlerMeasure_gt_of_natDegree_eq_two {F : Type*} [Field F] [CharZero F]
    {x : F} (hx : IsAlgebraic ℚ x) (hd : (minpoly ℚ x).natDegree = 2)
    (hnot : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) :
    voutierBound 2 < Real.log (TauCeti.mahlerMeasure x) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [minpoly.zero, natDegree_X] at hd
    omega
  have hm_ne_one : TauCeti.mahlerMeasure x ≠ 1 := by
    intro hm
    rcases (TauCeti.mahlerMeasure_eq_one_iff hx).mp hm with rfl | ⟨n, hn, hxn⟩
    · exact hx0 rfl
    · exact hnot n hn hxn
  have hm_gt_one : 1 < TauCeti.mahlerMeasure x :=
    lt_of_le_of_ne (TauCeti.one_le_mahlerMeasure x) hm_ne_one.symm
  exact voutierBound_two_neg.trans (Real.log_pos hm_gt_one)

/-- **Sharpness of the non-root-of-unity hypothesis.** The primitive $5$-th root of unity
$\zeta_5 = \exp(2 \pi i / 5) \in \mathbb{C}$ is algebraic of degree $4 \ge 3$ over $\mathbb{Q}$,
yet $\log M(\zeta_5) = 0 < \mathrm{voutierBound}(4)$, showing that the exclusion of roots of unity
in Voutier's theorem cannot be omitted. -/
theorem exists_rootOfUnity_log_mahlerMeasure_lt_voutierBound :
    ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ 3 ≤ (minpoly ℚ ζ).natDegree ∧
      Real.log (TauCeti.mahlerMeasure ζ) < voutierBound (minpoly ℚ ζ).natDegree := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
  have hprim : IsPrimitiveRoot ζ 5 := by
    simpa [ζ, mul_div_assoc] using Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have hm_pos : 0 < (5 : ℕ) := by decide
  have hint_int : IsIntegral ℤ ζ := hprim.isIntegral hm_pos
  have hx : IsAlgebraic ℚ ζ := (hint_int.tower_top (R := ℤ) (A := ℚ)).isAlgebraic
  have hdeg : (minpoly ℚ ζ).natDegree = 4 := by
    rw [← TauCeti.natDegree_primitiveMinpoly ζ,
      TauCeti.primitiveMinpoly_eq_minpoly_int hint_int,
      ← cyclotomic_eq_minpoly hprim hm_pos, natDegree_cyclotomic]
    decide
  have hmahler : TauCeti.mahlerMeasure ζ = 1 :=
    (TauCeti.mahlerMeasure_eq_one_iff hx).mpr (Or.inr ⟨5, hm_pos, hprim.pow_eq_one⟩)
  refine ⟨ζ, hx, by omega, ?_⟩
  rw [hmahler, Real.log_one, hdeg]
  exact voutierBound_pos (by decide)

/-! ### Antitone envelope and degree-one base case -/

/-- Antitone envelope dominating `voutierBound`: flat at $1/(4e^3)$ for $d \le 15$ and equal to
`voutierBound d` for $d \ge 16$ (where $\log d > e$). -/
private noncomputable def voutierEnvelope (d : ℕ) : ℝ :=
  if d ≤ 15 then 1 / (4 * Real.exp 3) else voutierBound d

private lemma voutierBound_le_voutierEnvelope (d : ℕ) :
    voutierBound d ≤ voutierEnvelope d := by
  unfold voutierEnvelope
  split_ifs
  · exact voutierBound_le_inv_four_mul_exp_three d
  · exact le_rfl

private lemma voutierEnvelope_le_inv_four_mul_exp_three (d : ℕ) :
    voutierEnvelope d ≤ 1 / (4 * Real.exp 3) := by
  unfold voutierEnvelope
  split_ifs
  · exact le_rfl
  · exact voutierBound_le_inv_four_mul_exp_three d

private lemma exp_one_lt_log_sixteen : Real.exp 1 < Real.log (16 : ℝ) := by
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  rw [h16]
  linarith [Real.exp_one_lt_d9, log_two_gt_693147]

private lemma voutierEnvelope_antitone {d₁ d₂ : ℕ} (hd₁ : 3 ≤ d₁)
    (hle : d₁ ≤ d₂) : voutierEnvelope d₂ ≤ voutierEnvelope d₁ := by
  by_cases h1 : d₁ ≤ 15
  · simpa [voutierEnvelope, h1] using voutierEnvelope_le_inv_four_mul_exp_three d₂
  · have h2 : ¬ d₂ ≤ 15 := by omega
    simp only [voutierEnvelope, h1, h2, ↓reduceIte, voutierBound_def]
    have hd1_16 : (16 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast (by omega : 16 ≤ d₁)
    have hlog1 : Real.exp 1 ≤ Real.log (d₁ : ℝ) :=
      exp_one_lt_log_sixteen.le.trans (Real.log_le_log (by norm_num) hd1_16)
    have hlog12 : Real.log (d₁ : ℝ) ≤ Real.log (d₂ : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hle)
    have hq := log_div_self_antitone hlog1 hlog12
    have hlog2_pos : 0 < Real.log (d₂ : ℝ) := (Real.exp_pos 1).trans_le (hlog1.trans hlog12)
    have hloglog2_nonneg : 0 ≤ Real.log (Real.log (d₂ : ℝ)) :=
      Real.log_nonneg ((by linarith [two_lt_exp_one] : (1 : ℝ) ≤ Real.exp 1).trans
        (hlog1.trans hlog12))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hloglog2_nonneg hlog2_pos.le) hq 3) (by norm_num)

private lemma log_mahlerMeasure_ge_log_two_of_natDegree_eq_one {y : ℂ} (hy : IsAlgebraic ℚ y)
    (hy0 : y ≠ 0) (hd : (minpoly ℚ y).natDegree = 1)
    (hnot : ∀ n : ℕ, 0 < n → y ^ n ≠ 1) :
    Real.log 2 ≤ Real.log (TauCeti.mahlerMeasure y) := by
  refine Real.log_le_log (by norm_num) ?_
  set P : ℤ[X] := TauCeti.primitiveMinpoly y
  have hlc_pos : 0 < P.leadingCoeff := TauCeti.leadingCoeff_primitiveMinpoly_pos y
  by_cases hlc2 : 2 ≤ P.leadingCoeff
  · exact (by exact_mod_cast hlc2 : (2 : ℝ) ≤ (P.leadingCoeff : ℝ)).trans
      (TauCeti.leadingCoeff_le_mahlerMeasure y)
  have hlc1 : P.leadingCoeff = 1 := by omega
  have hdegP : P.natDegree = 1 := by rw [TauCeti.natDegree_primitiveMinpoly, hd]
  have hP_eq : P = X + C (P.coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp only [coeff_add, coeff_X, coeff_C, ↓reduceIte]
      simpa [leadingCoeff, hdegP] using hlc1
    · simp only [coeff_add, coeff_X, coeff_C]
      have hgt : P.natDegree < n + 2 := by omega
      simp [coeff_eq_zero_of_natDegree_lt hgt]
  have hPy : aeval y P = 0 := TauCeti.aeval_primitiveMinpoly hy
  rw [hP_eq] at hPy
  set c : ℤ := P.coeff 0
  have hPy' : y + (c : ℂ) = 0 := by simpa [c] using hPy
  have hy_eq : y = -(c : ℂ) := eq_neg_of_add_eq_zero_left hPy'
  have hc0 : c ≠ 0 := fun hc => hy0 (by rw [hc] at hy_eq; simpa using hy_eq)
  have hc_m1 : c ≠ -1 := fun hc => hnot 1 one_pos (by rw [hc] at hy_eq; simp [hy_eq])
  have hc_1 : c ≠ 1 := fun hc => hnot 2 (by decide) (by rw [hc] at hy_eq; simp [hy_eq])
  have hc_abs : (2 : ℝ) ≤ ‖y‖ := by
    rw [hy_eq, norm_neg, Complex.norm_intCast]
    have h2 : (2 : ℤ) ≤ |c| := by
      rcases le_or_gt 0 c with hc | hc
      · rw [abs_of_nonneg hc]; omega
      · rw [abs_of_neg hc]; omega
    exact_mod_cast h2
  have hmap : P.map (Int.castRingHom ℂ) = X - C y := by
    rw [hP_eq, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eq_intCast, hy_eq,
      map_neg, sub_neg_eq_add]
  rw [TauCeti.mahlerMeasure_def, hmap, Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  simp only [leadingCoeff_X_sub_C, norm_one, one_mul, roots_X_sub_C, Multiset.map_singleton,
    Multiset.prod_singleton]
  exact hc_abs.trans (le_max_right 1 ‖y‖)

/-! ### Asymptotic regime ($\log d \ge 180$) -/

private lemma log_180_bounds :
    (519 / 100 : ℝ) ≤ Real.log (180 : ℝ) ∧ Real.log (180 : ℝ) ≤ 520 / 100 := by
  have hpow_lt : (180 : ℝ) ^ (4 : ℕ) < (2 : ℝ) ^ (30 : ℕ) := by norm_num
  have hlog_lt : 4 * Real.log (180 : ℝ) < 30 * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) hpow_lt
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hratio_pos : (0 : ℝ) < (2 : ℝ) ^ (30 : ℕ) / (180 : ℝ) ^ (4 : ℕ) := by positivity
  have hlog_diff : 30 * Real.log 2 - 4 * Real.log (180 : ℝ) ≤ 23 / 1000 := by
    have h := Real.log_le_sub_one_of_pos hratio_pos
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    norm_num at h ⊢
    linarith
  have h1 := log_two_gt_693147
  have h2 := log_two_lt_693148
  constructor <;> linarith

private lemma asymptotic_regime_bound {α : ℂ} (hα_int : IsIntegral ℤ α) (hα0 : α ≠ 0)
    (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    (hL_ge : 180 ≤ Real.log ((minpoly ℚ α).natDegree : ℝ))
    (hstep : ∀ Pset : Finset ℕ, Pset.Nonempty → (∀ p ∈ Pset, p.Prime) →
      (∀ p ∈ Pset, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) ∨
        voutierEnvelope (minpoly ℚ α).natDegree < Real.log (TauCeti.mahlerMeasure α)) :
    voutierEnvelope (minpoly ℚ α).natDegree < Real.log (TauCeti.mahlerMeasure α) := by
  set d : ℕ := (minpoly ℚ α).natDegree
  set L : ℝ := Real.log (d : ℝ)
  have hd_gt_15 : 15 < d := by
    by_contra hle
    push Not at hle
    have h15 : Real.log (d : ℝ) ≤ Real.log (16 : ℝ) := by
      rcases eq_or_ne d 0 with hd0 | hd0
      · rw [hd0, Nat.cast_zero, Real.log_zero]; positivity
      · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0))
          (by exact_mod_cast (by omega : d ≤ 16))
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith [log_two_lt_one]
  have hd_pos : 0 < d := by omega
  have hL_pos : 0 < L := by linarith
  have hlog180 := log_180_bounds
  have hlogL_ge : (519 / 100 : ℝ) ≤ Real.log L :=
    hlog180.1.trans (Real.log_le_log (by norm_num) hL_ge)
  have hlogL_pos : 0 < Real.log L := by linarith
  have hL_div_logL : (450 / 13 : ℝ) ≤ L / Real.log L := by
    have h1 : (450 / 13 : ℝ) ≤ 180 / Real.log (180 : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hexp_le : Real.exp 1 ≤ (180 : ℝ) := by linarith [exp_one_lt_three]
    exact h1.trans (self_div_log_mono hexp_le hL_ge)
  have hlogL_div_L : Real.log L / L ≤ 13 / 450 := by
    rw [div_le_div_iff₀ hL_pos (by norm_num)]
    rw [div_le_div_iff₀ (by norm_num) hlogL_pos] at hL_div_logL
    linarith
  set Q : ℝ := (5 / 2 : ℝ) * L ^ 2 / Real.log L
  have hQ_ge : 15500 ≤ Q := by
    have h1 : (5 / 2 : ℝ) * 180 * (450 / 13) ≤ (5 / 2 : ℝ) * L * (L / Real.log L) :=
      mul_le_mul (by linarith) hL_div_logL (by norm_num) (by linarith)
    have h2 : (5 / 2 : ℝ) * L * (L / Real.log L) = Q := by simp [Q]; ring
    linarith
  have hQ_pos : 0 < Q := by linarith
  have hlogQ_eq : Real.log Q = Real.log (5 / 2 : ℝ) + 2 * Real.log L - Real.log (Real.log L) := by
    have h1 : (5 / 2 : ℝ) * L ^ 2 ≠ 0 := by positivity
    rw [show Q = ((5 / 2 : ℝ) * L ^ 2) / Real.log L from rfl,
      Real.log_div h1 hlogL_pos.ne',
      Real.log_mul (by norm_num) (pow_ne_zero 2 hL_pos.ne'), Real.log_pow]
    norm_num
  have hlogQ_le : Real.log Q ≤ 2 * Real.log L := by
    have h1 : Real.log (5 / 2 : ℝ) ≤ Real.log (Real.log L) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlogQ_ge : (37 / 20 : ℝ) * Real.log L ≤ Real.log Q := by
    have hu_pos : 0 < 3 * Real.log L / 20 := by positivity
    have h1 : Real.log (3 * Real.log L / 20) ≤ 3 * Real.log L / 20 - 1 :=
      Real.log_le_sub_one_of_pos hu_pos
    have h2 : Real.log (8 / 3 : ℝ) < 1 := by
      have he : (8 / 3 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h := Real.log_lt_log (by norm_num) he
      rwa [Real.log_exp] at h
    have hsplit : Real.log (Real.log L) - Real.log (5 / 2 : ℝ) =
        Real.log (3 * Real.log L / 20) + Real.log (8 / 3 : ℝ) := by
      rw [← Real.log_div hlogL_pos.ne' (by norm_num), ← Real.log_mul hu_pos.ne' (by norm_num)]
      congr 1; ring
    linarith
  have hlogQ_pos : 0 < Real.log Q := by linarith
  have hcheb := PaperLib.prime_interval_chebyshev_bounds hQ_ge
  set Pset : Finset ℕ := (Finset.Icc (1 : ℕ) ⌊Q⌋₊).filter
    (fun p : ℕ => p.Prime ∧ (7 / 8 : ℝ) ^ 36 * Q < (p : ℝ))
  have hP_ne : Pset.Nonempty := hcheb.1
  have hP_prime : ∀ p ∈ Pset, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  rcases hstep Pset hP_ne hP_prime with hdeg_eq | hdone
  · set S0 : ℝ := ∑ p ∈ Pset, Real.log (p : ℝ)
    set k : ℕ := Pset.card
    set S1 : ℝ := ∑ p ∈ Pset, (p : ℝ)
    have hS0_ge : (88 / 100 : ℝ) * Q ≤ S0 := hcheb.2.1
    have hk_le : (k : ℝ) ≤ (132 / 100 : ℝ) * (Q / Real.log Q) := hcheb.2.2.1
    have hS1_le : S1 ≤ (80 / 100 : ℝ) * (Q ^ 2 / Real.log Q) := hcheb.2.2.2
    set m : ℕ := ⌊4 * L / Real.log Q⌋₊
    have h4L_ge : (900 / 13 : ℝ) ≤ 4 * L / Real.log Q := by
      have h1 : 4 * L / (2 * Real.log L) ≤ 4 * L / Real.log Q :=
        div_le_div_of_nonneg_left (by positivity) hlogQ_pos hlogQ_le
      have h2 : 4 * L / (2 * Real.log L) = 2 * (L / Real.log L) := by ring
      linarith
    have hm_ge_69 : 69 ≤ m := Nat.le_floor (by linarith)
    have hm_pos : 1 ≤ m := by omega
    have hm_le : (m : ℝ) ≤ 4 * L / Real.log Q := Nat.floor_le (by positivity)
    have hm_gt : 4 * L / Real.log Q - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have hm_ge : (394 / 100 : ℝ) * (L / Real.log Q) ≤ (m : ℝ) := by
      have h4 : 4 * L / Real.log Q = 4 * (L / Real.log Q) := by ring
      linarith
    have hL_div_Q : L / Q ≤ 13 / 1125 := by
      have h1 : L / Q = (2 / 5 : ℝ) * (Real.log L / L) := by simp only [Q]; field_simp
      linarith
    have hm_le_Q : (m : ℝ) ≤ (47 / 1000 : ℝ) * (Q / Real.log Q) := by
      have h1 : 4 * L / Real.log Q = (4 * (L / Q)) * (Q / Real.log Q) := by field_simp
      exact hm_le.trans (by rw [h1]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hm_le_Q2 : (m : ℝ) ≤ (1 / 1000 : ℝ) * (Q ^ 2 / Real.log Q) := by
      have h1 : (47 / 1000 : ℝ) * (Q / Real.log Q) =
          (47 / (1000 * Q)) * (Q ^ 2 / Real.log Q) := by field_simp
      have h2 : 47 / (1000 * Q) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact hm_le_Q.trans (by rw [h1]; exact mul_le_mul_of_nonneg_right h2 (by positivity))
    have hmk_le : (m : ℝ) + (k : ℝ) ≤ (1367 / 1000 : ℝ) * (Q / Real.log Q) := by linarith
    have hmS1_le : (m : ℝ) + S1 ≤ (801 / 1000 : ℝ) * (Q ^ 2 / Real.log Q) := by linarith
    have hmk_le_L2 : (m : ℝ) + (k : ℝ) ≤ L ^ 2 := by
      have hQ_div_logQ : Q / Real.log Q ≤ (50 / 37 : ℝ) * (L ^ 2 / Real.log L ^ 2) := by
        have h1 : Q / Real.log Q ≤ Q / ((37 / 20 : ℝ) * Real.log L) :=
          div_le_div_of_nonneg_left hQ_pos.le (by positivity) hlogQ_ge
        have h2 : Q / ((37 / 20 : ℝ) * Real.log L) =
            (50 / 37 : ℝ) * (L ^ 2 / Real.log L ^ 2) := by simp only [Q]; field_simp; ring
        linarith
      have hlogL2 : (519 / 100 : ℝ) ^ 2 ≤ Real.log L ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hlogL_ge 2
      have h3 : L ^ 2 / Real.log L ^ 2 ≤ L ^ 2 / (519 / 100 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg L) (by positivity) hlogL2
      have h4 : (1367 / 1000 : ℝ) * (50 / 37 : ℝ) / (519 / 100 : ℝ) ^ 2 ≤ 1 := by norm_num
      calc (m : ℝ) + (k : ℝ)
          ≤ (1367 / 1000 : ℝ) * ((50 / 37 : ℝ) * (L ^ 2 / Real.log L ^ 2)) :=
            hmk_le.trans (mul_le_mul_of_nonneg_left hQ_div_logQ (by norm_num))
        _ ≤ (1367 / 1000 : ℝ) * ((50 / 37 : ℝ) * (L ^ 2 / (519 / 100 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by norm_num)
        _ = ((1367 / 1000 : ℝ) * (50 / 37 : ℝ) / (519 / 100 : ℝ) ^ 2) * L ^ 2 := by ring
        _ ≤ 1 * L ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg L)
        _ = L ^ 2 := one_mul _
    set N : ℕ := d * (m + k)
    have hmk_pos : (0 : ℝ) < (m : ℝ) + (k : ℝ) := by positivity
    have hlogN_le : Real.log (N : ℝ) ≤ (106 / 100 : ℝ) * L := by
      have hN_cast : (N : ℝ) = (d : ℝ) * ((m : ℝ) + (k : ℝ)) := by simp [N]
      rw [hN_cast, Real.log_mul (Nat.cast_pos.mpr hd_pos).ne' hmk_pos.ne']
      have hlog_mk : Real.log ((m : ℝ) + (k : ℝ)) ≤ 2 * Real.log L := by
        simpa [Real.log_pow] using Real.log_le_log hmk_pos hmk_le_L2
      have h1 : Real.log L ≤ (13 / 450 : ℝ) * L := (div_le_iff₀ hL_pos).mp hlogL_div_L
      linarith
    have hcs := PaperLib.cantorStraus_log_mahlerMeasure_ineq hα_int hα0 hnot hm_pos
      hP_ne hP_prime hdeg_eq
    dsimp only at hcs
    have hfact_nn : 0 ≤ (∑ t ∈ Finset.range m, Real.log (t.factorial : ℝ)) +
        Real.log (m.factorial : ℝ) / 2 := by
      have h1 : 0 ≤ ∑ t ∈ Finset.range m, Real.log (t.factorial : ℝ) :=
        Finset.sum_nonneg fun t _ => Real.log_nonneg (by exact_mod_cast Nat.factorial_pos t)
      have h2 : 0 ≤ Real.log (m.factorial : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.factorial_pos m)
      linarith
    have hcs' : (m : ℝ) * S0 - (((m : ℝ) ^ 2 + (k : ℝ)) / 2) * Real.log (N : ℝ) ≤
        ((m : ℝ) + (k : ℝ)) * ((m : ℝ) + S1) * Real.log (TauCeti.mahlerMeasure α) := by
      linarith
    have hmS0_ge : (394 * 88 / 10000 : ℝ) * (L * Q / Real.log Q) ≤ (m : ℝ) * S0 := by
      calc (394 * 88 / 10000 : ℝ) * (L * Q / Real.log Q)
          = ((394 / 100 : ℝ) * (L / Real.log Q)) * ((88 / 100 : ℝ) * Q) := by ring
        _ ≤ (m : ℝ) * S0 := mul_le_mul hm_ge hS0_ge (by positivity) (by positivity)
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.mul_pos hd_pos (by omega : 0 < m + k))
    have hratio : Real.log L / Real.log Q ≤ 20 / 37 := by
      rw [div_le_div_iff₀ hlogQ_pos (by norm_num)]; linarith
    have hm2_logN : ((m : ℝ) ^ 2 / 2) * Real.log (N : ℝ) ≤
        (8 * (106 / 100 : ℝ) * (8 / 37 : ℝ)) * (L * Q / Real.log Q) := by
      have hm2 : (m : ℝ) ^ 2 ≤ (4 * L / Real.log Q) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
      have hmain : ((4 * L / Real.log Q) ^ 2 / 2) * ((106 / 100 : ℝ) * L) =
          (8 * (106 / 100 : ℝ)) * ((2 / 5 : ℝ) * (Real.log L / Real.log Q)) *
            (L * Q / Real.log Q) := by simp only [Q]; field_simp; ring
      have h1 := mul_le_mul (by linarith : (m : ℝ) ^ 2 / 2 ≤ (4 * L / Real.log Q) ^ 2 / 2)
        hlogN_le hlogN_nn (by positivity)
      rw [hmain] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hk_logN : ((k : ℝ) / 2) * Real.log (N : ℝ) ≤
        (132 * 106 / 20000 : ℝ) * (L * Q / Real.log Q) := by
      have h1 := mul_le_mul (by linarith : (k : ℝ) / 2 ≤ (66 / 100 : ℝ) * (Q / Real.log Q))
        hlogN_le hlogN_nn (by positivity)
      have h2 : ((66 / 100 : ℝ) * (Q / Real.log Q)) * ((106 / 100 : ℝ) * L) =
          (132 * 106 / 20000 : ℝ) * (L * Q / Real.log Q) := by ring
      linarith
    have hnum_ge : (86403 / 92500 : ℝ) * (L * Q / Real.log Q) ≤
        (m : ℝ) * S0 - (((m : ℝ) ^ 2 + (k : ℝ)) / 2) * Real.log (N : ℝ) := by
      have hsplit : (((m : ℝ) ^ 2 + (k : ℝ)) / 2) * Real.log (N : ℝ) =
          ((m : ℝ) ^ 2 / 2) * Real.log (N : ℝ) + ((k : ℝ) / 2) * Real.log (N : ℝ) := by ring
      rw [hsplit]; linarith
    have hden_le : ((m : ℝ) + (k : ℝ)) * ((m : ℝ) + S1) ≤
        (1094967 / 1000000 : ℝ) * (Q ^ 3 / Real.log Q ^ 2) := by
      have h1 := mul_le_mul hmk_le hmS1_le (by positivity) (by positivity)
      have h2 : ((1367 / 1000 : ℝ) * (Q / Real.log Q)) *
          ((801 / 1000 : ℝ) * (Q ^ 2 / Real.log Q)) =
          (1094967 / 1000000 : ℝ) * (Q ^ 3 / Real.log Q ^ 2) := by ring
      linarith
    have hden_pos : 0 < ((m : ℝ) + (k : ℝ)) * ((m : ℝ) + S1) := by
      have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun p _ => Nat.cast_nonneg p
      positivity
    have henv_eq : voutierEnvelope d = (1 / 4 : ℝ) * (Real.log L / L) ^ 3 := by
      simp only [voutierEnvelope, show ¬ d ≤ 15 by omega, ↓reduceIte, voutierBound_def, L]
    rw [henv_eq]
    have hbound_pos : 0 < (Real.log L / L) ^ 3 := by positivity
    have hprod_lt : ((1 / 4 : ℝ) * (Real.log L / L) ^ 3) *
        (((m : ℝ) + (k : ℝ)) * ((m : ℝ) + S1)) <
        (86403 / 92500 : ℝ) * (L * Q / Real.log Q) := by
      have ha : (1 / 4 : ℝ) * (Real.log L / L) ^ 3 <
          (460816 / 1824945 : ℝ) * (Real.log L / L) ^ 3 :=
        mul_lt_mul_of_pos_right (by norm_num) hbound_pos
      have h1 := lt_of_lt_of_le (mul_lt_mul_of_pos_right ha hden_pos)
        (mul_le_mul_of_nonneg_left hden_le (by positivity))
      have h3 : (Real.log L / L) ^ 3 * (Q ^ 3 / Real.log Q ^ 2) =
          (25 / 4 : ℝ) * (Real.log L / Real.log Q) * (L * Q / Real.log Q) := by
        simp only [Q]; field_simp; ring
      have h2 : ((460816 / 1824945 : ℝ) * (Real.log L / L) ^ 3) *
          ((1094967 / 1000000 : ℝ) * (Q ^ 3 / Real.log Q ^ 2)) ≤
          (86403 / 92500 : ℝ) * (L * Q / Real.log Q) := by
        calc ((460816 / 1824945 : ℝ) * (Real.log L / L) ^ 3) *
              ((1094967 / 1000000 : ℝ) * (Q ^ 3 / Real.log Q ^ 2))
            = (460816 / 1824945 : ℝ) * (1094967 / 1000000 : ℝ) *
                ((25 / 4 : ℝ) * (Real.log L / Real.log Q) * (L * Q / Real.log Q)) := by
              rw [← h3]; ring
          _ ≤ (460816 / 1824945 : ℝ) * (1094967 / 1000000 : ℝ) *
                ((25 / 4 : ℝ) * (20 / 37 : ℝ) * (L * Q / Real.log Q)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by norm_num)
          _ = (86403 / 92500 : ℝ) * (L * Q / Real.log Q) := by ring
      exact h1.trans_le h2
    exact lt_of_mul_lt_mul_right (by linarith) hden_pos.le
  · exact hdone

/-! ### Finite-regime verified certificates ($1 < \log d < 180$) -/

private def primeChunks : List (List ℕ) := [
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
   103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
   199, 211, 223, 227, 229, 233, 239, 241],
  [251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
   367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
   479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563],
  [569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673,
   677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811,
   821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883],
  [887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019,
   1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109,
   1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229,
   1231, 1237],
  [1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361,
   1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471,
   1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571,
   1579, 1583, 1597, 1601, 1607],
  [1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721,
   1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847,
   1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973,
   1979, 1987, 1993, 1997, 1999],
  [2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111,
   2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239,
   2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347,
   2351, 2357, 2371, 2377, 2381],
  [2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503,
   2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647,
   2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729,
   2731, 2741, 2749, 2753, 2767],
  [2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887,
   2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019,
   3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
   3169, 3181, 3187, 3191, 3203],
  [3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323,
   3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457,
   3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557,
   3559, 3571, 3581, 3583, 3593],
  [3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709,
   3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847,
   3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947,
   3967, 3989, 4001, 4003, 4007],
  [4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129,
   4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253,
   4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391,
   4397, 4409, 4421, 4423, 4441],
  [4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561,
   4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679,
   4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813,
   4817, 4831, 4861, 4871, 4877],
  [4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993,
   4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107,
   5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261,
   5273, 5279, 5281, 5297, 5303],
  [5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437,
   5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557,
   5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683,
   5689, 5693, 5701, 5711, 5717],
  [5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849,
   5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987,
   6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121,
   6131, 6133, 6143, 6151, 6163],
  [6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287,
   6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389,
   6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491]
]

private def checkOddDivs (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else if n % d == 0 then false
    else checkOddDivs n (d + 2) fuel

private def isPrimeTrial (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else checkOddDivs n 3 45

private def listStrictInc (prev : ℕ) : List ℕ → Option ℕ
  | [] => some prev
  | x :: xs => if prev < x then listStrictInc x xs else none

private def chunksStrictInc (prev : ℕ) : List (List ℕ) → Bool
  | [] => true
  | c :: cs =>
    match listStrictInc prev c with
    | none => false
    | some nxt => chunksStrictInc nxt cs

private def factProd : ℕ → ℕ
  | 0 => 1
  | m + 1 => (m + 1) * (Nat.factorial m) ^ 2 * factProd m

private structure Cert where
  loNum : ℕ
  hiNum : ℕ
  a : ℕ
  b : ℕ
  m : ℕ
  eMK8 : ℕ
  eLo32 : ℕ
  useFact : Bool

private def inRange (a b p : ℕ) : Bool :=
  decide (a ≤ p) && decide (p ≤ b)

private def chunkStats (a b : ℕ) (c : List ℕ) : ℕ × ℕ × ℕ :=
  c.foldl (fun (acc : ℕ × ℕ × ℕ) p =>
    if inRange a b p then (acc.1 + 1, acc.2.1 + p, acc.2.2 + (p ^ 8).log2)
    else acc) (0, 0, 0)

private def rangeStatsOf (chunks : List (List ℕ)) (a b : ℕ) : ℕ × ℕ × ℕ :=
  chunks.foldl (fun (acc : ℕ × ℕ × ℕ) c =>
    let st := chunkStats a b c
    (acc.1 + st.1, acc.2.1 + st.2.1, acc.2.2 + st.2.2)) (0, 0, 0)

private def rangeStats (a b : ℕ) : ℕ × ℕ × ℕ :=
  rangeStatsOf primeChunks a b

private def checkCert (c : Cert) : Bool :=
  let st := rangeStats c.a c.b
  let k := st.1
  let s1 := st.2.1
  let l8 := st.2.2
  let f2 := if c.useFact then (factProd c.m).log2 else 0
  let posTerm := (2 * c.m * l8 + 8 * f2) * 693147
  let negTerm := (c.m * c.m + k) * (c.hiNum * 2000000 + c.eMK8 * 693148)
  let denom := (c.m + k) * (c.m + s1)
  decide (1 ≤ c.m) && decide (1 ≤ k) && decide (4 ≤ c.loNum) &&
    decide (c.loNum ≤ c.hiNum) && decide ((c.m + k) ^ 8 ≤ 2 ^ c.eMK8) &&
    if c.eLo32 == 0 then
      decide (8034 * negTerm + 1600000000 * denom < 8034 * posTerm)
    else
      let A := 128000000000000 * c.loNum ^ 3
      let B := (c.eLo32 * 693148) ^ 3
      decide (15 ≤ c.loNum) && decide (c.loNum ^ 32 ≤ 4 ^ 32 * 2 ^ c.eLo32) &&
        decide (A * negTerm + B * denom < A * posTerm)

private def certs : List Cert := [
  ⟨4, 15, 11, 59, 6, 34, 0, true⟩,
  ⟨15, 17, 11, 73, 8, 38, 62, true⟩,
  ⟨17, 19, 7, 73, 8, 38, 67, true⟩,
  ⟨19, 21, 7, 89, 9, 40, 72, true⟩,
  ⟨21, 23, 11, 89, 8, 39, 77, true⟩,
  ⟨23, 25, 11, 89, 8, 39, 81, true⟩,
  ⟨25, 28, 11, 109, 9, 41, 85, true⟩,
  ⟨28, 33, 11, 109, 8, 41, 90, true⟩,
  ⟨33, 40, 11, 139, 9, 43, 98, true⟩,
  ⟨40, 48, 11, 181, 10, 45, 107, true⟩,
  ⟨48, 60, 11, 241, 12, 48, 115, true⟩,
  ⟨60, 80, 17, 317, 12, 50, 126, true⟩,
  ⟨80, 108, 17, 577, 16, 55, 139, false⟩,
  ⟨108, 152, 29, 1031, 21, 61, 153, false⟩,
  ⟨152, 224, 29, 1847, 28, 66, 168, false⟩,
  ⟨224, 344, 29, 3307, 34, 72, 186, false⟩,
  ⟨344, 544, 53, 6491, 44, 79, 206, false⟩,
  ⟨544, 724, 53, 6491, 34, 78, 227, false⟩
]

private def certsChain : List Cert → ℕ → Bool
  | [], cur => cur == 724
  | c :: cs, cur => (c.loNum == cur) && certsChain cs c.hiNum

private theorem primeChunks_all_prime :
    primeChunks.all (fun c => c.all isPrimeTrial) = true := by decide

private theorem primeChunks_strictInc :
    chunksStrictInc 0 primeChunks = true := by decide

private theorem allCerts_ok : certs.all checkCert = true := by decide

private theorem certsChain_ok : certsChain certs 4 = true := by decide

private lemma checkOddDivs_sound (n : ℕ) (hn : 2 ≤ n) (hn_odd : n % 2 = 1) :
    ∀ fuel d : ℕ, 3 ≤ d → d % 2 = 1 → (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) →
      checkOddDivs n d fuel = true → n.Prime
  | 0, _, _, _, _, h => by simp [checkOddDivs] at h
  | fuel + 1, d, hd, hd_odd, hno, h => by
    unfold checkOddDivs at h
    split_ifs at h with hsq hmod
    · by_contra hnp
      have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
      have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmin_lt : n.minFac < d := by nlinarith
      exact hno n.minFac hmin_ge hmin_lt (Nat.minFac_dvd n)
    · exact checkOddDivs_sound n hn hn_odd fuel (d + 2) (by omega) (by omega) (fun k hk1 hk2 => by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk2) with hlt | hk_eq
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | hk_eq'
          · exact hno k hk1 hlt'
          · intro hdvd
            have hrem : n % d = 0 := Nat.mod_eq_zero_of_dvd (hk_eq' ▸ hdvd)
            exact hmod (by simp [hrem])
        · intro hdvd
          have h2dvd : 2 ∣ d + 1 := by omega
          have h2n : 2 ∣ n := h2dvd.trans (hk_eq ▸ hdvd)
          omega) h

private lemma isPrimeTrial_sound {n : ℕ} (h : isPrimeTrial n = true) : n.Prime := by
  unfold isPrimeTrial at h
  split_ifs at h with hlt h2 heven
  · rw [beq_iff_eq.mp h2]; exact Nat.prime_two
  · have hn_odd : n % 2 = 1 := by
      have : n % 2 ≠ 0 := by simpa [beq_iff_eq] using heven
      omega
    refine checkOddDivs_sound n (by omega) hn_odd 45 3 (by decide) (by decide)
      (fun k hk1 hk2 => ?_) h
    have hk : k = 2 := by omega
    subst hk; intro hdvd; omega

private lemma primeChunks_flatten_prime : ∀ p ∈ primeChunks.flatten, p.Prime := by
  intro p hp
  obtain ⟨c, hc, hpc⟩ := List.mem_flatten.mp hp
  have hc_all := List.all_eq_true.mp primeChunks_all_prime c hc
  exact isPrimeTrial_sound (List.all_eq_true.mp hc_all p hpc)

private lemma listStrictInc_spec : ∀ (l : List ℕ) (prev nxt : ℕ),
    listStrictInc prev l = some nxt →
      (∀ x ∈ l, prev < x ∧ x ≤ nxt) ∧ l.Nodup ∧ prev ≤ nxt
  | [], prev, nxt, h => by
    simp only [listStrictInc, Option.some.injEq] at h; subst h
    exact ⟨by simp, List.nodup_nil, le_rfl⟩
  | x :: xs, prev, nxt, h => by
    simp only [listStrictInc] at h
    split_ifs at h with hlt
    obtain ⟨hmem, hnd, hle⟩ := listStrictInc_spec xs x nxt h
    refine ⟨fun y hy => ?_, List.nodup_cons.mpr ⟨fun hx => ?_, hnd⟩, hlt.le.trans hle⟩
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨hlt, hle⟩
      · exact ⟨hlt.trans (hmem y hy').1, (hmem y hy').2⟩
    · exact Nat.lt_irrefl x (hmem x hx).1

private lemma chunksStrictInc_spec : ∀ (cs : List (List ℕ)) (prev : ℕ),
    chunksStrictInc prev cs = true → (∀ x ∈ cs.flatten, prev < x) ∧ cs.flatten.Nodup
  | [], _, _ => ⟨by simp, List.nodup_nil⟩
  | c :: cs, prev, h => by
    simp only [chunksStrictInc] at h
    cases hinc : listStrictInc prev c with
    | none => simp [hinc] at h
    | some nxt =>
      simp only [hinc] at h
      obtain ⟨hc_mem, hc_nd, hle⟩ := listStrictInc_spec c prev nxt hinc
      obtain ⟨hcs_mem, hcs_nd⟩ := chunksStrictInc_spec cs nxt h
      rw [List.flatten_cons]
      refine ⟨fun x hx => ?_, List.nodup_append.mpr ⟨hc_nd, hcs_nd, ?_⟩⟩
      · rcases List.mem_append.mp hx with hxc | hxcs
        · exact (hc_mem x hxc).1
        · exact lt_of_le_of_lt hle (hcs_mem x hxcs)
      · intro x hx y hy hxy
        subst hxy; exact Nat.not_lt.mpr (hc_mem x hx).2 (hcs_mem x hy)

private lemma primeChunks_flatten_nodup : primeChunks.flatten.Nodup :=
  (chunksStrictInc_spec primeChunks 0 primeChunks_strictInc).2

private lemma foldl_add_triple {α : Type*} (f : α → ℕ × ℕ × ℕ) (l : List α)
    (init : ℕ × ℕ × ℕ) :
    l.foldl (fun (acc : ℕ × ℕ × ℕ) x =>
      let t := f x
      (acc.1 + t.1, acc.2.1 + t.2.1, acc.2.2 + t.2.2)) init =
      (init.1 + (l.map (fun x => (f x).1)).sum,
       init.2.1 + (l.map (fun x => (f x).2.1)).sum,
       init.2.2 + (l.map (fun x => (f x).2.2)).sum) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    exact Prod.ext (Nat.add_assoc _ _ _) (Prod.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _))

private lemma chunkStats_eq (a b : ℕ) (c : List ℕ) :
    chunkStats a b c =
      ((c.filter (inRange a b)).length, (c.filter (inRange a b)).sum,
       ((c.filter (inRange a b)).map (fun p => (p ^ 8).log2)).sum) := by
  suffices h : ∀ init : ℕ × ℕ × ℕ,
      c.foldl (fun (acc : ℕ × ℕ × ℕ) p =>
        if inRange a b p then (acc.1 + 1, acc.2.1 + p, acc.2.2 + (p ^ 8).log2) else acc) init =
      (init.1 + (c.filter (inRange a b)).length, init.2.1 + (c.filter (inRange a b)).sum,
       init.2.2 + ((c.filter (inRange a b)).map (fun p => (p ^ 8).log2)).sum) by
    simpa [chunkStats] using h (0, 0, 0)
  induction c with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, List.filter_cons]
    cases hx : inRange a b x
    · simpa using ih init
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (init.1 + 1, init.2.1 + x, init.2.2 + (x ^ 8).log2)

private def certPrimesOf (chunks : List (List ℕ)) (a b : ℕ) : Finset ℕ :=
  (chunks.flatten.filter (inRange a b)).toFinset

private def certPrimes (a b : ℕ) : Finset ℕ :=
  certPrimesOf primeChunks a b

private lemma rangeStatsOf_spec (chunks : List (List ℕ)) (hnd : chunks.flatten.Nodup)
    (a b : ℕ) :
    (rangeStatsOf chunks a b).1 = (certPrimesOf chunks a b).card ∧
      (rangeStatsOf chunks a b).2.1 = ∑ p ∈ certPrimesOf chunks a b, p ∧
      (rangeStatsOf chunks a b).2.2 = ∑ p ∈ certPrimesOf chunks a b, (p ^ 8).log2 := by
  let L : List ℕ := chunks.flatten.filter (inRange a b)
  have hL_nd : L.Nodup := hnd.filter (inRange a b)
  have hrange : rangeStatsOf chunks a b =
      (L.length, L.sum, (L.map (fun p => (p ^ 8).log2)).sum) := by
    unfold rangeStatsOf
    rw [foldl_add_triple (chunkStats a b) chunks (0, 0, 0)]
    simp only [Nat.zero_add, chunkStats_eq]
    have hflat : L = (chunks.map (fun c => c.filter (inRange a b))).flatten := by
      simp [L, List.filter_flatten]
    rw [hflat, List.length_flatten, List.sum_flatten, List.map_flatten, List.sum_flatten]
    simp only [List.map_map, Function.comp_def]
  rw [hrange]
  exact ⟨(List.toFinset_card_of_nodup hL_nd).symm,
    by have h := (List.sum_toFinset (fun p => p) hL_nd).symm; rw [List.map_id'] at h; exact h,
    (List.sum_toFinset (fun p => (p ^ 8).log2) hL_nd).symm⟩

private lemma rangeStats_spec (a b : ℕ) :
    (rangeStats a b).1 = (certPrimes a b).card ∧
      (rangeStats a b).2.1 = ∑ p ∈ certPrimes a b, p ∧
      (rangeStats a b).2.2 = ∑ p ∈ certPrimes a b, (p ^ 8).log2 :=
  rangeStatsOf_spec primeChunks primeChunks_flatten_nodup a b

private lemma factProd_eq (m : ℕ) :
    factProd m = m.factorial * ∏ t ∈ Finset.range m, t.factorial ^ 2 := by
  induction m with
  | zero => simp [factProd]
  | succ m ih => rw [factProd, ih, Finset.prod_range_succ, Nat.factorial_succ]; ring

private lemma factProd_pos (m : ℕ) : 0 < factProd m := by
  rw [factProd_eq]
  exact Nat.mul_pos (Nat.factorial_pos m)
    (Finset.prod_pos fun t _ => pow_pos (Nat.factorial_pos t) 2)

private lemma factProd_log2_le (m : ℕ) :
    ((factProd m).log2 : ℝ) * (693147 / 1000000 : ℝ) ≤
      Real.log (m.factorial : ℝ) +
        2 * ∑ t ∈ Finset.range m, Real.log (t.factorial : ℝ) := by
  have hle_real : (2 : ℝ) ^ (factProd m).log2 ≤ (factProd m : ℝ) := by
    exact_mod_cast Nat.log2_self_le (factProd_pos m).ne'
  have hlog := Real.log_le_log (by positivity) hle_real
  rw [Real.log_pow] at hlog
  have hlog_fp : Real.log (factProd m : ℝ) = Real.log (m.factorial : ℝ) +
      2 * ∑ t ∈ Finset.range m, Real.log (t.factorial : ℝ) := by
    rw [factProd_eq, Nat.cast_mul, Nat.cast_prod,
      Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
        (Finset.prod_pos fun t _ => by positivity).ne',
      Real.log_prod fun t _ => by positivity]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Nat.cast_pow, Real.log_pow]; ring
  rw [hlog_fp] at hlog
  exact (mul_le_mul_of_nonneg_left log_two_gt_693147.le (Nat.cast_nonneg _)).trans hlog

private lemma prime_log2_sum_le (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime) :
    ((∑ p ∈ Pset, (p ^ 8).log2 : ℕ) : ℝ) * (693147 / 1000000 : ℝ) ≤
      8 * ∑ p ∈ Pset, Real.log (p : ℝ) := by
  rw [Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hle_real : (2 : ℝ) ^ (p ^ 8).log2 ≤ (p : ℝ) ^ (8 : ℕ) := by
    exact_mod_cast Nat.log2_self_le (pow_ne_zero 8 (hP p hp).pos.ne')
  have hlog := Real.log_le_log (by positivity) hle_real
  rw [Real.log_pow, Real.log_pow] at hlog
  have h1 : (((p ^ 8).log2 : ℕ) : ℝ) * (693147 / 1000000 : ℝ) ≤
      (((p ^ 8).log2 : ℕ) : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left log_two_gt_693147.le (Nat.cast_nonneg _)
  exact h1.trans (by simpa only [Nat.cast_ofNat] using hlog)

private lemma certs_cover {L : ℝ} (hlo : 1 < L) (hhi : L < 180) :
    ∃ c ∈ certs, (c.loNum : ℝ) / 4 ≤ L ∧ L ≤ (c.hiNum : ℝ) / 4 := by
  suffices h : ∀ (cs : List Cert) (cur : ℕ), certsChain cs cur = true →
      (cur : ℝ) / 4 ≤ L →
      ∃ c ∈ cs, (c.loNum : ℝ) / 4 ≤ L ∧ L ≤ (c.hiNum : ℝ) / 4 by
    exact h certs 4 certsChain_ok (by norm_num; linarith)
  intro cs
  induction cs with
  | nil =>
    intro cur hch hcur
    simp only [certsChain, beq_iff_eq] at hch
    subst hch
    norm_num at hcur
    linarith
  | cons c cs ih =>
    intro cur hch hcur
    simp only [certsChain, Bool.and_eq_true, beq_iff_eq] at hch
    rcases le_or_gt L ((c.hiNum : ℝ) / 4) with hle | hgt
    · exact ⟨c, List.mem_cons_self, hch.1.symm ▸ hcur, hle⟩
    · obtain ⟨c', hc', h1, h2⟩ := ih c.hiNum hch.2 hgt.le
      exact ⟨c', List.mem_cons_of_mem c hc', h1, h2⟩

private lemma cert_sound {α : ℂ} (hα_int : IsIntegral ℤ α) (hα0 : α ≠ 0)
    (hnot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) {c : Cert} (hc : checkCert c = true)
    (hL_lo : (c.loNum : ℝ) / 4 ≤ Real.log ((minpoly ℚ α).natDegree : ℝ))
    (hL_hi : Real.log ((minpoly ℚ α).natDegree : ℝ) ≤ (c.hiNum : ℝ) / 4)
    (hstep : ∀ Pset : Finset ℕ, Pset.Nonempty → (∀ p ∈ Pset, p.Prime) →
      (∀ p ∈ Pset, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) ∨
        voutierEnvelope (minpoly ℚ α).natDegree < Real.log (TauCeti.mahlerMeasure α)) :
    voutierEnvelope (minpoly ℚ α).natDegree < Real.log (TauCeti.mahlerMeasure α) := by
  set d : ℕ := (minpoly ℚ α).natDegree
  set L : ℝ := Real.log (d : ℝ)
  set Pset : Finset ℕ := certPrimes c.a c.b
  have hstats := rangeStats_spec c.a c.b
  set k : ℕ := Pset.card
  set s1 : ℕ := ∑ p ∈ Pset, p
  set l8 : ℕ := ∑ p ∈ Pset, (p ^ 8).log2
  set f2 : ℕ := if c.useFact then (factProd c.m).log2 else 0
  set posTerm : ℕ := (2 * c.m * l8 + 8 * f2) * 693147
  set negTerm : ℕ := (c.m * c.m + k) * (c.hiNum * 2000000 + c.eMK8 * 693148)
  set denom : ℕ := (c.m + k) * (c.m + s1)
  unfold checkCert at hc
  simp only [hstats.1, hstats.2.1, hstats.2.2] at hc
  change (decide (1 ≤ c.m) && decide (1 ≤ k) && decide (4 ≤ c.loNum) &&
    decide (c.loNum ≤ c.hiNum) && decide ((c.m + k) ^ 8 ≤ 2 ^ c.eMK8) &&
    if c.eLo32 == 0 then
      decide (8034 * negTerm + 1600000000 * denom < 8034 * posTerm)
    else
      let A := 128000000000000 * c.loNum ^ 3
      let B := (c.eLo32 * 693148) ^ 3
      decide (15 ≤ c.loNum) && decide (c.loNum ^ 32 ≤ 4 ^ 32 * 2 ^ c.eLo32) &&
        decide (A * negTerm + B * denom < A * posTerm)) = true at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hm_ge, hk_ge⟩, hlo_ge4⟩, hlo_le_hi⟩, hmk_pow⟩, hbranch⟩ := hc
  have hP_ne : Pset.Nonempty := Finset.card_pos.mp (by omega)
  have hP_prime : ∀ p ∈ Pset, p.Prime := fun p hp => by
    have hmem : p ∈ primeChunks.flatten :=
      (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
    exact primeChunks_flatten_prime p hmem
  rcases hstep Pset hP_ne hP_prime with hdeg_eq | hdone
  · have hd_pos : 0 < d := minpoly.natDegree_pos (hα_int.tower_top (R := ℤ) (A := ℚ))
    have hcs := PaperLib.cantorStraus_log_mahlerMeasure_ineq hα_int hα0 hnot hm_ge
      hP_ne hP_prime hdeg_eq
    dsimp only at hcs
    -- Bound each term in Cantor–Straus
    have hS0 : (l8 : ℝ) * (693147 / 1000000 : ℝ) ≤ 8 * ∑ p ∈ Pset, Real.log (p : ℝ) :=
      prime_log2_sum_le Pset hP_prime
    have hF : (f2 : ℝ) * (693147 / 1000000 : ℝ) ≤
        Real.log (c.m.factorial : ℝ) +
          2 * ∑ t ∈ Finset.range c.m, Real.log (t.factorial : ℝ) := by
      dsimp only [f2]
      split_ifs
      · exact factProd_log2_le c.m
      · have h1 : 0 ≤ Real.log (c.m.factorial : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.factorial_pos c.m)
        have h2 : 0 ≤ ∑ t ∈ Finset.range c.m, Real.log (t.factorial : ℝ) :=
          Finset.sum_nonneg fun t _ => Real.log_nonneg (by exact_mod_cast Nat.factorial_pos t)
        simp only [Nat.cast_zero, zero_mul]; linarith
    have hmk_pos : (0 : ℝ) < (c.m : ℝ) + (k : ℝ) := by positivity
    have hlog_mk : Real.log ((c.m : ℝ) + (k : ℝ)) ≤ (c.eMK8 : ℝ) * 693148 / 8000000 := by
      have hpow : ((c.m : ℝ) + (k : ℝ)) ^ (8 : ℕ) ≤ (2 : ℝ) ^ c.eMK8 := by
        exact_mod_cast hmk_pow
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog
      have h3 : (c.eMK8 : ℝ) * Real.log 2 ≤ (c.eMK8 : ℝ) * (693148 / 1000000 : ℝ) :=
        mul_le_mul_of_nonneg_left log_two_lt_693148.le (Nat.cast_nonneg _)
      norm_num at hlog; linarith
    have hlogN : Real.log ((d * (c.m + k) : ℕ) : ℝ) ≤
        ((c.hiNum : ℝ) * 2000000 + (c.eMK8 : ℝ) * 693148) / 8000000 := by
      rw [Nat.cast_mul, Nat.cast_add, Real.log_mul (Nat.cast_pos.mpr hd_pos).ne' hmk_pos.ne']
      linarith
    have hden_cast : ((c.m : ℝ) + (k : ℝ)) * ((c.m : ℝ) + ∑ p ∈ Pset, (p : ℝ)) =
        (denom : ℝ) := by
      have hS1_cast : ∑ p ∈ Pset, (p : ℝ) = (s1 : ℝ) := by simp [s1]
      rw [hS1_cast]; simp [denom]
    have hden_pos : (0 : ℝ) < (denom : ℝ) := by
      rw [← hden_cast]
      have hS1_nn : 0 ≤ ∑ p ∈ Pset, (p : ℝ) :=
        Finset.sum_nonneg fun p _ => Nat.cast_nonneg p
      positivity
    have hcore : (posTerm : ℝ) - (negTerm : ℝ) ≤
        16000000 * (denom : ℝ) * Real.log (TauCeti.mahlerMeasure α) := by
      have hpos_cast : (posTerm : ℝ) =
          (2 * (c.m : ℝ) * (l8 : ℝ) + 8 * (f2 : ℝ)) * 693147 := by simp [posTerm]
      have hneg_cast : (negTerm : ℝ) = ((c.m : ℝ) ^ 2 + (k : ℝ)) *
          ((c.hiNum : ℝ) * 2000000 + (c.eMK8 : ℝ) * 693148) := by push_cast [negTerm]; ring
      have h1 : 2 * (c.m : ℝ) * ((l8 : ℝ) * 693147) ≤
          16000000 * ((c.m : ℝ) * ∑ p ∈ Pset, Real.log (p : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hS0 (by positivity : (0 : ℝ) ≤ 2000000 * (c.m : ℝ))
        linarith
      have h2 : 8 * (f2 : ℝ) * 693147 ≤
          16000000 * (∑ t ∈ Finset.range c.m, Real.log (t.factorial : ℝ) +
            Real.log (c.m.factorial : ℝ) / 2) := by linarith
      have h3 : 16000000 * ((((c.m : ℝ) ^ 2 + (k : ℝ)) / 2) *
            Real.log ((d * (c.m + k) : ℕ) : ℝ)) ≤ (negTerm : ℝ) := by
        rw [hneg_cast]
        have := mul_le_mul_of_nonneg_left hlogN
          (by positivity : (0 : ℝ) ≤ 8000000 * ((c.m : ℝ) ^ 2 + (k : ℝ)))
        linarith
      rw [hden_cast] at hcs; rw [hpos_cast]; linarith
    -- Split on eLo32 == 0 vs eLo32 ≠ 0
    by_cases heLo0 : c.eLo32 = 0
    · simp only [heLo0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hbranch
      have hnat_r : (8034 : ℝ) * (negTerm : ℝ) + 1600000000 * (denom : ℝ) <
          (8034 : ℝ) * (posTerm : ℝ) := by exact_mod_cast hbranch
      have hW_lt : voutierEnvelope d < 100 / 8034 :=
        (voutierEnvelope_le_inv_four_mul_exp_three d).trans_lt
          inv_four_mul_exp_three_lt_100_div_8034
      have hmul : (denom : ℝ) * (100 / 8034 : ℝ) <
          (denom : ℝ) * Real.log (TauCeti.mahlerMeasure α) := by linarith
      exact hW_lt.trans (lt_of_mul_lt_mul_left hmul hden_pos.le)
    · simp only [beq_eq_false_iff_ne.mpr heLo0, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at hbranch
      obtain ⟨⟨hlo15, hlo_pow⟩, hineq⟩ := hbranch
      have hlo_ge_154 : (15 / 4 : ℝ) ≤ (c.loNum : ℝ) / 4 := by
        have : (15 : ℝ) ≤ (c.loNum : ℝ) := by exact_mod_cast hlo15
        linarith
      have hexp_lt_lo : Real.exp 1 < (c.loNum : ℝ) / 4 := by
        linarith [exp_one_lt_three]
      have hd_gt_15 : 15 < d := by
        by_contra hle
        push Not at hle
        have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
          have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          rw [this, Real.log_pow]; norm_num
        have hle16 : Real.log (d : ℝ) ≤ Real.log (16 : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr hd_pos) (by exact_mod_cast (by omega : d ≤ 16))
        linarith [log_two_lt_693148]
      have hlog_lo_le : Real.log ((c.loNum : ℝ) / 4) ≤ (c.eLo32 : ℝ) * 693148 / 32000000 := by
        have hpow_r : ((c.loNum : ℝ) / 4) ^ (32 : ℕ) ≤ (2 : ℝ) ^ c.eLo32 := by
          have hcast : (c.loNum : ℝ) ^ 32 ≤ (4 : ℝ) ^ 32 * (2 : ℝ) ^ c.eLo32 := by
            exact_mod_cast hlo_pow
          rw [div_pow, div_le_iff₀ (by positivity)]
          linarith
        have hlog := Real.log_le_log (by positivity) hpow_r
        rw [Real.log_pow, Real.log_pow] at hlog
        have h2 : (c.eLo32 : ℝ) * Real.log 2 ≤ (c.eLo32 : ℝ) * (693148 / 1000000 : ℝ) :=
          mul_le_mul_of_nonneg_left log_two_lt_693148.le (Nat.cast_nonneg _)
        norm_num at hlog
        linarith
      have hlo_pos : (0 : ℝ) < (c.loNum : ℝ) := by exact_mod_cast (by omega : 0 < c.loNum)
      have hq : Real.log L / L ≤ (c.eLo32 : ℝ) * 693148 / (8000000 * (c.loNum : ℝ)) := by
        have h1 := log_div_self_antitone hexp_lt_lo.le hL_lo
        have h2 := div_le_div_of_nonneg_right hlog_lo_le
          (div_nonneg hlo_pos.le (by norm_num : (0 : ℝ) ≤ 4))
        have h3 : ((c.eLo32 : ℝ) * 693148 / 32000000) / ((c.loNum : ℝ) / 4) =
            (c.eLo32 : ℝ) * 693148 / (8000000 * (c.loNum : ℝ)) := by ring
        linarith
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith [two_lt_exp_one])
      have hL_pos : 0 < L := by linarith [Real.exp_pos 1]
      have hW_le : voutierEnvelope d ≤
          ((c.eLo32 : ℝ) * 693148) ^ 3 / (2048 * 10 ^ 18 * (c.loNum : ℝ) ^ 3) := by
        simp only [voutierEnvelope, show ¬ d ≤ 15 by omega, ↓reduceIte, voutierBound_def]
        have hpow := pow_le_pow_left₀ (div_nonneg hlogL_nn hL_pos.le) hq 3
        calc (1 / 4 : ℝ) * (Real.log L / L) ^ 3
            ≤ (1 / 4 : ℝ) * ((c.eLo32 : ℝ) * 693148 / (8000000 * (c.loNum : ℝ))) ^ 3 :=
              mul_le_mul_of_nonneg_left hpow (by norm_num)
          _ = ((c.eLo32 : ℝ) * 693148) ^ 3 / (2048 * 10 ^ 18 * (c.loNum : ℝ) ^ 3) := by ring
      have hineq_r : (128000000000000 * (c.loNum : ℝ) ^ 3) * (negTerm : ℝ) +
          ((c.eLo32 : ℝ) * 693148) ^ 3 * (denom : ℝ) <
          (128000000000000 * (c.loNum : ℝ) ^ 3) * (posTerm : ℝ) := by exact_mod_cast hineq
      have hscale : ((c.eLo32 : ℝ) * 693148) ^ 3 * (denom : ℝ) <
          (2048 * 10 ^ 18 * (c.loNum : ℝ) ^ 3) *
            ((denom : ℝ) * Real.log (TauCeti.mahlerMeasure α)) := by
        have h1 := mul_le_mul_of_nonneg_left hcore
          (by positivity : (0 : ℝ) ≤ 128000000000000 * (c.loNum : ℝ) ^ 3)
        have h2 : (128000000000000 * (c.loNum : ℝ) ^ 3) *
            (16000000 * (denom : ℝ) * Real.log (TauCeti.mahlerMeasure α)) =
            (2048 * 10 ^ 18 * (c.loNum : ℝ) ^ 3) *
              ((denom : ℝ) * Real.log (TauCeti.mahlerMeasure α)) := by ring
        linarith
      have hmul : (denom : ℝ) * (((c.eLo32 : ℝ) * 693148) ^ 3 /
            (2048 * 10 ^ 18 * (c.loNum : ℝ) ^ 3)) <
          (denom : ℝ) * Real.log (TauCeti.mahlerMeasure α) := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
      exact hW_le.trans_lt (lt_of_mul_lt_mul_left hmul hden_pos.le)
  · exact hdone

/-! ### Strong induction over $\mathbb{C}$ and Voutier's theorem -/

private lemma natDegree_minpoly_pow_le {α : ℂ} (hα : IsAlgebraic ℚ α) (p : ℕ) :
    (minpoly ℚ (α ^ p)).natDegree ≤ (minpoly ℚ α).natDegree := by
  have hα_int : IsIntegral ℚ α := hα.isIntegral
  have hαp_int : IsIntegral ℚ (α ^ p) := hα_int.pow p
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {α ^ p}
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {α}
  have hKL : K ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz; rcases Set.mem_singleton_iff.mp hz with rfl
    exact IntermediateField.pow_mem L (IntermediateField.mem_adjoin_simple_self ℚ α) p
  have hfinL : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hα_int
  have hle : Module.finrank ℚ K ≤ Module.finrank ℚ L :=
    Submodule.finrank_mono (show K.toSubalgebra.toSubmodule ≤ L.toSubalgebra.toSubmodule from hKL)
  rwa [IntermediateField.adjoin.finrank hαp_int, IntermediateField.adjoin.finrank hα_int] at hle

private theorem voutierEnvelope_lt_log_mahlerMeasure_complex :
    ∀ d : ℕ, 3 ≤ d → ∀ α : ℂ, IsAlgebraic ℚ α → (minpoly ℚ α).natDegree = d →
      (∀ n : ℕ, 0 < n → α ^ n ≠ 1) →
      voutierEnvelope d < Real.log (TauCeti.mahlerMeasure α) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd α hα hdeg hnot
    by_cases hlead : 2 ≤ (TauCeti.primitiveMinpoly α).leadingCoeff
    · have h2 : (2 : ℝ) ≤ TauCeti.mahlerMeasure α :=
        le_trans (by exact_mod_cast hlead) (TauCeti.leadingCoeff_le_mahlerMeasure α)
      exact (voutierEnvelope_le_inv_four_mul_exp_three d).trans_lt
        (inv_four_mul_exp_three_lt_log_two.trans_le (Real.log_le_log (by norm_num) h2))
    have hlc_pos : 0 < (TauCeti.primitiveMinpoly α).leadingCoeff :=
      TauCeti.leadingCoeff_primitiveMinpoly_pos α
    have hmon : (TauCeti.primitiveMinpoly α).Monic := by
      change (TauCeti.primitiveMinpoly α).leadingCoeff = 1; omega
    have hα_int : IsIntegral ℤ α :=
      ⟨TauCeti.primitiveMinpoly α, hmon, TauCeti.aeval_primitiveMinpoly hα⟩
    have hα0 : α ≠ 0 := by rintro rfl; rw [minpoly.zero, natDegree_X] at hdeg; omega
    have hstep : ∀ Pset : Finset ℕ, Pset.Nonempty → (∀ p ∈ Pset, p.Prime) →
        (∀ p ∈ Pset, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree) ∨
          voutierEnvelope (minpoly ℚ α).natDegree < Real.log (TauCeti.mahlerMeasure α) := by
      intro Pset _ hP_prime
      by_cases hall : ∀ p ∈ Pset, (minpoly ℚ (α ^ p)).natDegree = (minpoly ℚ α).natDegree
      · exact Or.inl hall
      · right
        push Not at hall
        obtain ⟨p, hp, hne⟩ := hall
        have hlt : (minpoly ℚ (α ^ p)).natDegree < (minpoly ℚ α).natDegree :=
          lt_of_le_of_ne (natDegree_minpoly_pow_le hα p) hne
        obtain ⟨y, hy_alg, hy0, hy_not, hy_ge1, hy_lt, hy_le⟩ :=
          PaperLib.exists_lower_degree_mahlerMeasure_le_of_prime_pow_degree_lt hα (by omega)
            hnot (hP_prime p hp) hlt
        rw [hdeg] at hy_lt ⊢
        rcases lt_or_ge (minpoly ℚ y).natDegree 3 with hdy3 | hdy3
        · rcases (by omega : (minpoly ℚ y).natDegree = 1 ∨ (minpoly ℚ y).natDegree = 2) with
            hdy1 | hdy2
          · exact (voutierEnvelope_le_inv_four_mul_exp_three d).trans_lt
              (inv_four_mul_exp_three_lt_log_two.trans_le
                ((log_mahlerMeasure_ge_log_two_of_natDegree_eq_one hy_alg hy0 hdy1 hy_not).trans
                  hy_le))
          · exact (voutierEnvelope_le_inv_four_mul_exp_three d).trans_lt
              (inv_four_mul_exp_three_lt_log_three_halves.trans_le
                ((PaperLib.log_mahlerMeasure_ge_log_three_halves_of_natDegree_eq_two
                  hy_alg hdy2 hy_not).trans hy_le))
        · have hih := ih (minpoly ℚ y).natDegree hy_lt hdy3 y hy_alg rfl hy_not
          exact (voutierEnvelope_antitone hdy3 hy_lt.le).trans_lt (hih.trans_le hy_le)
    rw [← hdeg]
    rcases le_or_gt (180 : ℝ) (Real.log ((minpoly ℚ α).natDegree : ℝ)) with hL_ge | hL_lt
    · exact asymptotic_regime_bound hα_int hα0 hnot hL_ge hstep
    · have hL_gt1 : 1 < Real.log ((minpoly ℚ α).natDegree : ℝ) := by
        have hd3 : (3 : ℝ) ≤ ((minpoly ℚ α).natDegree : ℝ) := by
          exact_mod_cast (by omega : 3 ≤ (minpoly ℚ α).natDegree)
        have h := Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_three.trans_le hd3)
        rwa [Real.log_exp] at h
      obtain ⟨c, hc_mem, hlo, hhi⟩ := certs_cover hL_gt1 hL_lt
      exact cert_sound hα_int hα0 hnot (List.all_eq_true.mp allCerts_ok c hc_mem) hlo hhi hstep

/-! ### Voutier's effective Mahler-measure theorem and height corollaries -/

/-- **Voutier's effective lower bound on the Mahler measure** (P. Voutier, *Acta Arithmetica*
**74** (1996), no. 1, 81–95, p. 83). Let $F$ be a field of characteristic zero and let $x \in F$
be algebraic over $\mathbb{Q}$ of degree $d = \deg(\mathrm{minpoly}_{\mathbb{Q}}(x)) \ge 3$ such
that $x$ is not a root of unity. Then
$$\log M(x) > \frac{1}{4}\left(\frac{\log \log d}{\log d}\right)^3 = \mathrm{voutierBound}(d).$$ -/
theorem voutier_log_mahlerMeasure_gt {F : Type*} [Field F] [CharZero F] {x : F}
    (hx : IsAlgebraic ℚ x) (hd : 3 ≤ (minpoly ℚ x).natDegree)
    (hnot : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) :
    voutierBound (minpoly ℚ x).natDegree < Real.log (TauCeti.mahlerMeasure x) := by
  set P : ℤ[X] := TauCeti.primitiveMinpoly x
  by_cases hlead : 2 ≤ P.leadingCoeff
  · exact voutier_log_mahlerMeasure_gt_of_two_le_leadingCoeff hlead (minpoly ℚ x).natDegree
  have hlc_pos : 0 < P.leadingCoeff := TauCeti.leadingCoeff_primitiveMinpoly_pos x
  have hmon : P.Monic := by change P.leadingCoeff = 1; omega
  have hdegP : P.natDegree = (minpoly ℚ x).natDegree := TauCeti.natDegree_primitiveMinpoly x
  have hdeg_map : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) P
  have hdeg_ne : (P.map (Int.castRingHom ℂ)).degree ≠ 0 := by
    rw [degree_eq_natDegree (hmon.map _).ne_zero, hdeg_map]
    exact_mod_cast (by omega : P.natDegree ≠ 0)
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root _ hdeg_ne
  have hPα : aeval α P = 0 := by rwa [aeval_def, ← eval_map]
  have hα_int : IsIntegral ℤ α := ⟨P, hmon, hPα⟩
  have hα_alg : IsAlgebraic ℚ α := (hα_int.tower_top (R := ℤ) (A := ℚ)).isAlgebraic
  have hP_irr : Irreducible P := TauCeti.irreducible_primitiveMinpoly hx
  have hprim_eq : TauCeti.primitiveMinpoly α = P :=
    TauCeti.primitiveMinpoly_eq_of_irreducible hP_irr hlc_pos hPα
  have hdeg_eq : (minpoly ℚ α).natDegree = (minpoly ℚ x).natDegree := by
    rw [← TauCeti.natDegree_primitiveMinpoly α, hprim_eq, hdegP]
  have hmahler_eq : TauCeti.mahlerMeasure α = TauCeti.mahlerMeasure x := by
    rw [TauCeti.mahlerMeasure_def, hprim_eq, TauCeti.mahlerMeasure_def]
  have hα_not : ∀ n : ℕ, 0 < n → α ^ n ≠ 1 := by
    intro n hn hαn
    have hroot : aeval α (X ^ n - 1 : ℤ[X]) = 0 := by simp [hαn]
    have hdvd : P ∣ (X ^ n - 1 : ℤ[X]) := by
      rw [← hprim_eq]; exact (TauCeti.primitiveMinpoly_dvd_iff hα_alg).mpr hroot
    rcases hdvd with ⟨Q, hQ⟩
    have hx_root : aeval x (X ^ n - 1 : ℤ[X]) = 0 := by
      rw [hQ, map_mul, TauCeti.aeval_primitiveMinpoly hx, zero_mul]
    simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at hx_root
    exact hnot n hn hx_root
  have hmain := voutierEnvelope_lt_log_mahlerMeasure_complex (minpoly ℚ x).natDegree hd α
    hα_alg hdeg_eq hα_not
  rw [hmahler_eq] at hmain
  exact (voutierBound_le_voutierEnvelope _).trans_lt hmain

/-- **Voutier's bound for all degrees $d \ge 2$.** Combining the unconditional quadratic case
$d = 2$ with `NumberField.voutier_log_mahlerMeasure_gt` for $d \ge 3$ yields
$\mathrm{voutierBound}(d) < \log M(x)$ for every algebraic non-root-of-unity $x$ of degree
$d \ge 2$ over $\mathbb{Q}$. -/
theorem voutier_log_mahlerMeasure_gt_of_two_le {F : Type*} [Field F] [CharZero F] {x : F}
    (hx : IsAlgebraic ℚ x) (hd : 2 ≤ (minpoly ℚ x).natDegree)
    (hnot : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) :
    voutierBound (minpoly ℚ x).natDegree < Real.log (TauCeti.mahlerMeasure x) := by
  rcases eq_or_lt_of_le hd with hd2 | hd3
  · rw [← hd2]
    exact voutier_log_mahlerMeasure_gt_of_natDegree_eq_two hx hd2.symm hnot
  · exact voutier_log_mahlerMeasure_gt hx hd3 hnot

/-- Multiplicative form of Voutier's Mahler-measure lower bound for algebraic elements of degree
$d \ge 2$ over $\mathbb{Q}$ that are not roots of unity:
$\exp(\mathrm{voutierBound}(d)) < M(x)$. -/
theorem voutier_mahlerMeasure_gt_exp {F : Type*} [Field F] [CharZero F] {x : F}
    (hx : IsAlgebraic ℚ x) (hd : 2 ≤ (minpoly ℚ x).natDegree)
    (hnot : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) :
    Real.exp (voutierBound (minpoly ℚ x).natDegree) < TauCeti.mahlerMeasure x := by
  have hm_pos : 0 < TauCeti.mahlerMeasure x :=
    zero_lt_one.trans_le (TauCeti.one_le_mahlerMeasure x)
  rw [← Real.lt_log_iff_exp_lt hm_pos]
  exact voutier_log_mahlerMeasure_gt_of_two_le hx hd hnot

/-- **Voutier's effective lower bound for the absolute logarithmic Weil height.** For any algebraic
element $x$ of degree $d \ge 2$ over $\mathbb{Q}$ in a field of characteristic zero that is not a
root of unity,
$$\frac{\mathrm{voutierBound}(d)}{d} < h(x).$$ -/
theorem voutier_absLogHeight₁_gt {F : Type*} [Field F] [CharZero F] {x : F}
    (hx : IsAlgebraic ℚ x) (hd : 2 ≤ (minpoly ℚ x).natDegree)
    (hnot : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) :
    voutierBound (minpoly ℚ x).natDegree / (minpoly ℚ x).natDegree < absLogHeight₁ x := by
  have hd_pos : (0 : ℝ) < ((minpoly ℚ x).natDegree : ℝ) := by
    exact_mod_cast (by omega : 0 < (minpoly ℚ x).natDegree)
  rw [div_lt_iff₀ hd_pos, mul_comm, ← TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁]
  exact voutier_log_mahlerMeasure_gt_of_two_le hx hd hnot

/-- Multiplicative form of Voutier's lower bound for the absolute Weil height $H(x)$ of an
algebraic non-root-of-unity $x$ of degree $d \ge 2$ over $\mathbb{Q}$:
$$\exp\!\left(\frac{\mathrm{voutierBound}(d)}{d}\right) < H(x).$$ -/
theorem voutier_absMulHeight₁_gt_exp {F : Type*} [Field F] [CharZero F] {x : F}
    (hx : IsAlgebraic ℚ x) (hd : 2 ≤ (minpoly ℚ x).natDegree)
    (hnot : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) :
    Real.exp (voutierBound (minpoly ℚ x).natDegree / (minpoly ℚ x).natDegree) <
      absMulHeight₁ x := by
  have hH_pos : 0 < absMulHeight₁ x := zero_lt_one.trans_le (one_le_absMulHeight₁ x)
  rw [← Real.lt_log_iff_exp_lt hH_pos]
  exact voutier_absLogHeight₁_gt hx hd hnot

/-- **Voutier's lower bound for monic irreducible integer polynomials.** Let $P \in \mathbb{Z}[X]$
be monic and irreducible in $\mathbb{Z}[X]$ of degree $d \ge 2$, and suppose no cyclotomic
polynomial $\Phi_n(X) \in \mathbb{Z}[X]$ ($n \ge 1$) divides $P$. Then the complex Mahler measure
of $P$ satisfies
$$\mathrm{voutierBound}(\deg P) < \log M(P).$$ -/
theorem voutier_int_poly_log_mahlerMeasure_gt {P : ℤ[X]} (hmon : P.Monic)
    (hirr : Irreducible P) (hd : 2 ≤ P.natDegree)
    (hncyc : ∀ n : ℕ, 0 < n → ¬ Polynomial.cyclotomic n ℤ ∣ P) :
    voutierBound P.natDegree < Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  have hdeg_map : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) P
  have hdeg_ne : (P.map (Int.castRingHom ℂ)).degree ≠ 0 := by
    rw [degree_eq_natDegree (hmon.map _).ne_zero, hdeg_map]
    exact_mod_cast (by omega : P.natDegree ≠ 0)
  obtain ⟨x, hx_root⟩ := IsAlgClosed.exists_root _ hdeg_ne
  have hPx : aeval x P = 0 := by
    rwa [aeval_def, ← eval_map]
  have hlc : 0 < P.leadingCoeff := by
    rw [hmon.leadingCoeff]
    exact one_pos
  have hprim_eq : TauCeti.primitiveMinpoly x = P :=
    TauCeti.primitiveMinpoly_eq_of_irreducible hirr hlc hPx
  have hint_int : IsIntegral ℤ x := ⟨P, hmon, hPx⟩
  have hx_alg : IsAlgebraic ℚ x := (hint_int.tower_top (R := ℤ) (A := ℚ)).isAlgebraic
  have hdeg_x : (minpoly ℚ x).natDegree = P.natDegree := by
    rw [← TauCeti.natDegree_primitiveMinpoly x, hprim_eq]
  have hnot : ∀ n : ℕ, 0 < n → x ^ n ≠ 1 := by
    intro n hn hxn
    obtain ⟨m, hm, hprim_m⟩ := IsPrimitiveRoot.exists_pos hxn hn.ne'
    have hroot_cyc : aeval x (Polynomial.cyclotomic m ℤ) = 0 := by
      have hmin := cyclotomic_eq_minpoly hprim_m hm
      rw [hmin]
      exact minpoly.aeval ℤ x
    have hdvd : P ∣ Polynomial.cyclotomic m ℤ := by
      rw [← hprim_eq]
      exact (TauCeti.primitiveMinpoly_dvd_iff hx_alg).mpr hroot_cyc
    exact hncyc m hm (hirr.dvd_symm (cyclotomic.irreducible hm) hdvd)
  have hv := voutier_log_mahlerMeasure_gt_of_two_le hx_alg (hdeg_x.symm ▸ hd) hnot
  rwa [hdeg_x, TauCeti.mahlerMeasure_def, hprim_eq] at hv

/-- **Voutier's lower bound for monic integer polynomials irreducible over $\mathbb{Q}$.** By
Gauss's lemma, irreducibility of $P \in \mathbb{Z}[X]$ in $\mathbb{Q}[X]$ for monic $P$ implies
irreducibility in $\mathbb{Z}[X]$, so $\mathrm{voutierBound}(\deg P) < \log M(P)$ whenever no
cyclotomic polynomial $\Phi_n(X) \in \mathbb{Z}[X]$ ($n \ge 1$) divides $P$. -/
theorem voutier_int_poly_log_mahlerMeasure_gt_of_irreducible_map_rat {P : ℤ[X]}
    (hmon : P.Monic) (hirr : Irreducible (P.map (Int.castRingHom ℚ)))
    (hd : 2 ≤ P.natDegree)
    (hncyc : ∀ n : ℕ, 0 < n → ¬ Polynomial.cyclotomic n ℤ ∣ P) :
    voutierBound P.natDegree < Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  have hirr_int : Irreducible P := by
    rw [hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
    simpa [algebraMap_int_eq] using hirr
  exact voutier_int_poly_log_mahlerMeasure_gt hmon hirr_int hd hncyc

end NumberField
