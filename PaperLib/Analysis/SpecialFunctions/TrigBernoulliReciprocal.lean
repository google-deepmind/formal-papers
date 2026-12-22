module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Analysis.SpecialFunctions.TangentSeries
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# Reciprocal Squared-Sine Bernoulli Expansion

This module proves the Maclaurin expansion of $\frac{1}{2}\cot(x/2) - \frac{1}{x}$ and the
Laurent/Maclaurin expansions of $\frac{1}{4\sin^2(x/2)} - \frac{1}{x^2}$ and
$\frac{1}{4 x \sin^2(x/2)} - \frac{1}{x^3}$ on $0 < |x| < 2\pi$ in terms of even Bernoulli numbers:
\[
  \frac{1}{4 x \sin^2(x/2)} = \frac{1}{x^3}
  + \sum_{g=1}^{\infty} \frac{(-1)^{g+1} B_{2g}}{2g\,(2g-2)!}\, x^{2g-3},
\]
as used in Schwinger one-loop computations and constant-map Gromov--Witten contributions.

## Main declarations

- `Real.trigBernoulliReciprocalCoeff`, `Real.trigBernoulliReciprocalCoeff_def`,
  `Real.trigBernoulliReciprocalCoeff_zero`, `Real.trigBernoulliReciprocalCoeff_one`,
  `Real.trigBernoulliReciprocalCoeff_two`, `Real.trigBernoulliReciprocalCoeff_eq_zeta`,
  `Real.trigBernoulliReciprocalCoeff_pos`, `Real.trigBernoulliReciprocalCoeff_nonneg`,
  `Real.trigBernoulliReciprocalCoeff_le`: coefficients `(-1)^(g+1) B_{2g} / (2g * (2g-2)!)` for
  `g ≥ 1`, their zeta representation, positivity, and upper bounds.
- `Real.hasSum_inv_two_mul_cot_div_two_sub_inv`: Maclaurin series of `(1/2) cot(x/2) - 1/x` on
  `0 < |x| < 2π`.
- `Real.hasSum_inv_four_mul_sin_sq_div_two_sub_inv_sq`: Maclaurin series of
  `1 / (4 sin²(x/2)) - 1 / x²` on `0 < |x| < 2π`.
- `Real.hasSum_inv_four_mul_x_mul_sin_sq_div_two_sub_inv_cube`: Laurent series of
  `1 / (4 x sin²(x/2)) - 1 / x³` on `0 < |x| < 2π`.
- `Real.not_summable_trigBernoulliReciprocal_two_pi`,
  `Real.not_summable_trigBernoulliReciprocal_of_two_pi_le`: boundary and exterior divergence at
  `|x| ≥ 2π`.

## References

* Sergei Alexandrov, Albrecht Klemm, Boris Pioline, *Large Order Enumerative Geometry, Black
  Holes and Black Rings*, arXiv:2605.19552 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace Real

/-- Coefficient `(-1)^(g+1) B_{2g} / (2g * (2g-2)!)` for `g ≥ 1` (`0` at `g = 0`) in the
Laurent expansion of `1 / (4 x sin(x/2)^2)`. -/
@[expose] noncomputable def trigBernoulliReciprocalCoeff (g : ℕ) : ℝ :=
  if g = 0 then 0 else
    (-1 : ℝ) ^ (g + 1) * (bernoulli (2 * g) : ℝ) /
      ((2 * (g : ℝ)) * ((2 * g - 2).factorial : ℝ))

/-- Definitional unfolding of `Real.trigBernoulliReciprocalCoeff`. -/
theorem trigBernoulliReciprocalCoeff_def (g : ℕ) :
    trigBernoulliReciprocalCoeff g =
      if g = 0 then 0 else
        (-1 : ℝ) ^ (g + 1) * (bernoulli (2 * g) : ℝ) /
          ((2 * (g : ℝ)) * ((2 * g - 2).factorial : ℝ)) := rfl

/-- Value of `Real.trigBernoulliReciprocalCoeff` at `g = 0`. -/
@[simp]
theorem trigBernoulliReciprocalCoeff_zero : trigBernoulliReciprocalCoeff 0 = 0 := by
  simp [trigBernoulliReciprocalCoeff_def]

/-- Value `trigBernoulliReciprocalCoeff 1 = 1 / 12`. -/
@[simp]
theorem trigBernoulliReciprocalCoeff_one : trigBernoulliReciprocalCoeff 1 = 1 / 12 := by
  simp [trigBernoulliReciprocalCoeff_def, bernoulli_two]
  norm_num

/-- Value `trigBernoulliReciprocalCoeff 2 = 1 / 240`. -/
@[simp]
theorem trigBernoulliReciprocalCoeff_two : trigBernoulliReciprocalCoeff 2 = 1 / 240 := by
  simp [trigBernoulliReciprocalCoeff_def, bernoulli_four]
  norm_num

private lemma factorial_two_mul_eq {g : ℕ} (hg : 1 ≤ g) :
    ((2 * g).factorial : ℝ) =
      (2 * (g : ℝ)) * (2 * (g : ℝ) - 1) * ((2 * g - 2).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  simp only [show 2 * k + 1 + 1 - 2 = 2 * k by omega]
  push_cast
  ring

private lemma riemannZeta_two_mul_re_eq {g : ℕ} (hg : 1 ≤ g) :
    (riemannZeta ((2 * g : ℕ) : ℝ)).re =
      (-1 : ℝ) ^ (g + 1) * (2 : ℝ) ^ (2 * g - 1) * π ^ (2 * g) *
        (bernoulli (2 * g) : ℝ) / ((2 * g).factorial : ℝ) := by
  have hz := riemannZeta_two_mul_nat (by omega : g ≠ 0)
  have harg : (2 * (g : ℂ)) = (((2 * g : ℕ) : ℝ) : ℂ) := by push_cast; rfl
  rw [harg] at hz
  have hrhs : (-1 : ℂ) ^ (g + 1) * (2 : ℂ) ^ (2 * g - 1) * (π : ℂ) ^ (2 * g) *
      (bernoulli (2 * g) : ℂ) / ((2 * g).factorial : ℂ) =
      (((-1 : ℝ) ^ (g + 1) * (2 : ℝ) ^ (2 * g - 1) * π ^ (2 * g) *
        (bernoulli (2 * g) : ℝ) / ((2 * g).factorial : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hz, hrhs, Complex.ofReal_re]

/-- Zeta-value expression for `Real.trigBernoulliReciprocalCoeff g` when `1 ≤ g`:
`trigBernoulliReciprocalCoeff g = (2g - 1) * Re ζ(2g) / (2^{2g-1} π^{2g})`. -/
theorem trigBernoulliReciprocalCoeff_eq_zeta {g : ℕ} (hg : 1 ≤ g) :
    trigBernoulliReciprocalCoeff g =
      (2 * (g : ℝ) - 1) * (riemannZeta ((2 * g : ℕ) : ℝ)).re /
        ((2 : ℝ) ^ (2 * g - 1) * π ^ (2 * g)) := by
  rw [trigBernoulliReciprocalCoeff_def, ite_eq_right (by omega : g ≠ 0),
    riemannZeta_two_mul_re_eq hg, factorial_two_mul_eq hg]
  have h2g : (2 * (g : ℝ)) ≠ 0 := by positivity
  have h2g1 : (2 * (g : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  have hfac : ((2 * g - 2).factorial : ℝ) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (2 * g - 1) * π ^ (2 * g) ≠ 0 := by positivity [pi_pos]
  field_simp [h2g, h2g1, hfac, hpow]

/-- Strict positivity of `Real.trigBernoulliReciprocalCoeff g` for every `g ≥ 1`. -/
theorem trigBernoulliReciprocalCoeff_pos {g : ℕ} (hg : 1 ≤ g) :
    0 < trigBernoulliReciprocalCoeff g := by
  rw [trigBernoulliReciprocalCoeff_eq_zeta hg]
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have h2g1 : 0 < 2 * (g : ℝ) - 1 := by linarith
  have hz : 0 < (riemannZeta ((2 * g : ℕ) : ℝ)).re :=
    zero_lt_one.trans (TauCeti.one_lt_riemannZeta_re (by push_cast; linarith))
  have hden : 0 < (2 : ℝ) ^ (2 * g - 1) * π ^ (2 * g) := by positivity [pi_pos]
  positivity

/-- Nonnegativity of `Real.trigBernoulliReciprocalCoeff g` for every `g : ℕ`. -/
theorem trigBernoulliReciprocalCoeff_nonneg (g : ℕ) :
    0 ≤ trigBernoulliReciprocalCoeff g := by
  cases g with
  | zero => simp
  | succ g => exact (trigBernoulliReciprocalCoeff_pos (Nat.succ_pos g)).le

/-- Geometric upper bound for `Real.trigBernoulliReciprocalCoeff (g + 1)`:
`trigBernoulliReciprocalCoeff (g + 1) ≤ ((2g + 1) / 12) * (2π)⁻¹ ^ (2g)`. -/
theorem trigBernoulliReciprocalCoeff_le (g : ℕ) :
    trigBernoulliReciprocalCoeff (g + 1) ≤
      ((2 * (g : ℝ) + 1) / 12) * (2 * π)⁻¹ ^ (2 * g) := by
  rw [trigBernoulliReciprocalCoeff_eq_zeta (Nat.succ_pos g)]
  have hz := riemannZeta_two_mul_nat_le_two (Nat.succ_pos g)
  have hnum : 2 * ((g + 1 : ℕ) : ℝ) - 1 = 2 * (g : ℝ) + 1 := by push_cast; ring
  have hden : (2 : ℝ) ^ (2 * (g + 1) - 1) * π ^ (2 * (g + 1)) =
      2 * π ^ 2 * (2 * π) ^ (2 * g) := by
    rw [show 2 * (g + 1) - 1 = 2 * g + 1 by omega, show 2 * (g + 1) = 2 * g + 2 by omega,
      pow_succ', pow_add, mul_pow]
    ring
  rw [hnum, hden]
  calc
    (2 * (g : ℝ) + 1) * (riemannZeta ((2 * (g + 1) : ℕ) : ℝ)).re /
        (2 * π ^ 2 * (2 * π) ^ (2 * g))
      ≤ (2 * (g : ℝ) + 1) * (π ^ 2 / 6) / (2 * π ^ 2 * (2 * π) ^ (2 * g)) := by
        gcongr
    _ = ((2 * (g : ℝ) + 1) / 12) * (2 * π)⁻¹ ^ (2 * g) := by
        rw [inv_pow]
        field_simp [pi_ne_zero]
        ring

private lemma mem_integerComplement_ofReal_of_abs_lt_one {z : ℝ} (hz0 : z ≠ 0) (hz : |z| < 1) :
    (z : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.integerComplement, Set.mem_compl_iff, Set.mem_range]
  rintro ⟨n, hn⟩
  have hre : (n : ℝ) = z := by
    have := congrArg Complex.re hn
    simpa using this
  have hn_lt : (-1 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 := abs_lt.mp (hre ▸ hz)
  have hn0 : n = 0 := by
    have hZ : (-1 : ℤ) < n ∧ n < 1 := by exact_mod_cast hn_lt
    omega
  rw [hn0, Int.cast_zero] at hre
  exact hz0 hre.symm

private lemma hasSum_cot_real_sub_inv {z : ℝ} (hz0 : z ≠ 0) (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 2 - z ^ 2))
      ((1 / z - π * cot (π * z)) / (2 * z)) := by
  have hzC := mem_integerComplement_ofReal_of_abs_lt_one hz0 hz
  have hsumC : HasSum (fun n : ℕ ↦ _root_.cotTerm (z : ℂ) n)
      (π * Complex.cot (π * (z : ℂ)) - 1 / (z : ℂ)) := by
    rw [cot_series_rep' hzC]
    exact (summable_cotTerm hzC).hasSum
  have hsumR := Complex.reCLM.hasSum hsumC
  have hlim : Complex.reCLM (π * Complex.cot (π * (z : ℂ)) - 1 / (z : ℂ)) =
      π * cot (π * z) - 1 / z := by
    simp only [Complex.reCLM_apply]
    have hcast : (π : ℂ) * Complex.cot (π * (z : ℂ)) - 1 / (z : ℂ) =
        (((π * cot (π * z) - 1 / z : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cot (π * z), ← Complex.ofReal_mul,
        ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_sub]
    rw [hcast, Complex.ofReal_re]
  rw [hlim] at hsumR
  have hmul := hsumR.mul_left (-(2 * z)⁻¹)
  have hz_sq : z ^ 2 < 1 := by simpa [sq_abs] using pow_lt_pow_left₀ hz (abs_nonneg z) two_ne_zero
  have hmul_eq : -(2 * z)⁻¹ * (π * cot (π * z) - 1 / z) = (1 / z - π * cot (π * z)) / (2 * z) := by
    field_simp [hz0]
    ring
  rw [hmul_eq] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  have hcast : _root_.cotTerm (z : ℂ) n =
      (((1 / (z - ((n : ℝ) + 1)) + 1 / (z + ((n : ℝ) + 1)) : ℝ)) : ℂ) := by
    simp only [_root_.cotTerm]
    push_cast
    rfl
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [hcast, Complex.ofReal_re]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : (z - ((n : ℝ) + 1)) ≠ 0 := by
    have : |z| < (n : ℝ) + 1 := lt_of_lt_of_le hz hn1
    linarith [neg_le_abs z, le_abs_self z]
  have h2 : (z + ((n : ℝ) + 1)) ≠ 0 := by
    have : |z| < (n : ℝ) + 1 := lt_of_lt_of_le hz hn1
    linarith [neg_le_abs z, le_abs_self z]
  have hsq : ((n : ℝ) + 1) ^ 2 - z ^ 2 ≠ 0 := by nlinarith
  field_simp [hz0, h1, h2, hsq]
  ring

private lemma hasSum_inv_sq_sub_z_sq_geom (n : ℕ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun g : ℕ ↦ z ^ (2 * g) / ((n : ℝ) + 1) ^ (2 * g + 2))
      (1 / (((n : ℝ) + 1) ^ 2 - z ^ 2)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hz_sq : z ^ 2 < 1 := by simpa [sq_abs] using pow_lt_pow_left₀ hz (abs_nonneg z) two_ne_zero
  have hratio_nonneg : 0 ≤ (z / ((n : ℝ) + 1)) ^ 2 := sq_nonneg _
  have hratio_lt : (z / ((n : ℝ) + 1)) ^ 2 < 1 := by
    have habs : |z / ((n : ℝ) + 1)| < 1 := by
      rw [abs_div, abs_of_pos hn_pos, div_lt_one hn_pos]
      exact lt_of_lt_of_le hz hn1
    simpa [sq_abs] using pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
  have hgeom := (hasSum_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left
    (1 / ((n : ℝ) + 1) ^ 2)
  have hden : ((n : ℝ) + 1) ^ 2 - z ^ 2 ≠ 0 := by nlinarith
  have h1r : 1 - (z / ((n : ℝ) + 1)) ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr hratio_lt)
  have hlim_eq : (1 / ((n : ℝ) + 1) ^ 2) * (1 - (z / ((n : ℝ) + 1)) ^ 2)⁻¹ =
      1 / (((n : ℝ) + 1) ^ 2 - z ^ 2) := by
    field_simp [hn_pos.ne', hden, h1r]
  rw [hlim_eq] at hgeom
  refine hgeom.congr_fun fun g ↦ ?_
  rw [div_pow, div_pow, show ((z ^ 2) ^ g) = z ^ (2 * g) by rw [← pow_mul, mul_comm 2 g],
    show ((((n : ℝ) + 1) ^ 2) ^ g) = ((n : ℝ) + 1) ^ (2 * g) by rw [← pow_mul, mul_comm 2 g],
    show ((n : ℝ) + 1) ^ (2 * g + 2) = ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (2 * g) by
      rw [← pow_add]; congr 1; omega]
  field_simp [hn_pos.ne']

private lemma hasSum_inv_nat_add_one_pow (g : ℕ) :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ (2 * g + 2))
      ((-1 : ℝ) ^ (g + 2) * (2 : ℝ) ^ (2 * g + 1) * π ^ (2 * (g + 1)) *
        (bernoulli (2 * (g + 1)) : ℝ) / ((2 * (g + 1)).factorial : ℝ)) := by
  have hz := hasSum_zeta_nat (Nat.succ_ne_zero g)
  have hshift := (hasSum_nat_add_iff' 1).mpr hz
  have h0 : ∑ n ∈ Finset.range 1, (1 : ℝ) / (n : ℝ) ^ (2 * (g + 1)) = 0 := by
    simp [zero_pow (by omega : 2 * (g + 1) ≠ 0)]
  rw [h0, sub_zero, show g + 1 + 1 = g + 2 by omega, show 2 * (g + 1) - 1 = 2 * g + 1 by omega]
    at hshift
  refine hshift.congr_fun fun n ↦ ?_
  rw [show 2 * (g + 1) = 2 * g + 2 by omega]
  push_cast
  rfl

/-- Convergent Maclaurin series of `(1 / 2) * Real.cot (x / 2) - 1 / x` on `0 < |x| < 2 * π`:
`∑_{g=0}^∞ -(trigBernoulliReciprocalCoeff (g + 1) / (2g + 1)) * x^{2g + 1}
  = (1 / 2) * cot(x / 2) - 1 / x`. -/
theorem hasSum_inv_two_mul_cot_div_two_sub_inv {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2 * π) :
    HasSum
      (fun g : ℕ ↦
        -((trigBernoulliReciprocalCoeff (g + 1) / (2 * (g : ℝ) + 1)) * x ^ (2 * g + 1)))
      ((1 / 2) * cot (x / 2) - 1 / x) := by
  let z : ℝ := x / (2 * π)
  have hz0 : z ≠ 0 := div_ne_zero hx0 (by positivity [pi_pos])
  have hz : |z| < 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_lt_one (by positivity [pi_pos])]
    exact hx
  have hz_sq : z ^ 2 < 1 := by simpa [sq_abs] using pow_lt_pow_left₀ hz (abs_nonneg z) two_ne_zero
  have hcot := hasSum_cot_real_sub_inv hz0 hz
  have hinner : ∀ n : ℕ, HasSum (fun g : ℕ ↦ z ^ (2 * g) / ((n : ℝ) + 1) ^ (2 * g + 2))
      (1 / (((n : ℝ) + 1) ^ 2 - z ^ 2)) :=
    fun n ↦ hasSum_inv_sq_sub_z_sq_geom n hz
  have ha_nonneg : ∀ n g : ℕ, 0 ≤ z ^ (2 * g) / ((n : ℝ) + 1) ^ (2 * g + 2) := fun n g ↦ by
    rw [pow_mul]
    positivity
  let outerTerm : ℕ → ℝ := fun g ↦
    z ^ (2 * g) * ((-1 : ℝ) ^ (g + 2) * (2 : ℝ) ^ (2 * g + 1) * π ^ (2 * (g + 1)) *
      (bernoulli (2 * (g + 1)) : ℝ) / ((2 * (g + 1)).factorial : ℝ))
  have houter_val : ∀ g : ℕ,
      HasSum (fun n : ℕ ↦ z ^ (2 * g) / ((n : ℝ) + 1) ^ (2 * g + 2)) (outerTerm g) := fun g ↦ by
    refine ((hasSum_inv_nat_add_one_pow g).mul_left (z ^ (2 * g))).congr_fun fun n ↦ ?_
    rw [mul_one_div]
  let S : ℝ := (1 / z - π * cot (π * z)) / (2 * z)
  have hS_nonneg : 0 ≤ S := by
    dsimp only [S]
    rw [← hcot.tsum_eq]
    refine tsum_nonneg fun n ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden : 0 < ((n : ℝ) + 1) ^ 2 - z ^ 2 := by nlinarith
    positivity
  have hterm_nn : ∀ n : ℕ, 0 ≤ 1 / (((n : ℝ) + 1) ^ 2 - z ^ 2) := fun n ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden : 0 < ((n : ℝ) + 1) ^ 2 - z ^ 2 := by nlinarith
    positivity
  have houter_nonneg : ∀ g : ℕ, 0 ≤ outerTerm g := fun g ↦ by
    rw [← (houter_val g).tsum_eq]
    exact tsum_nonneg fun n ↦ ha_nonneg n g
  have henn :
      ENNReal.ofReal S = ∑' g : ℕ, ENNReal.ofReal (outerTerm g) := by
    calc
      ENNReal.ofReal S
          = ∑' n : ℕ, ENNReal.ofReal (1 / (((n : ℝ) + 1) ^ 2 - z ^ 2)) := by
            dsimp only [S]
            rw [← hcot.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hterm_nn hcot.summable]
      _ = ∑' n : ℕ, ∑' g : ℕ, ENNReal.ofReal (z ^ (2 * g) / ((n : ℝ) + 1) ^ (2 * g + 2)) :=
            tsum_congr fun n ↦ by
              rw [← (hinner n).tsum_eq,
                ENNReal.ofReal_tsum_of_nonneg (ha_nonneg n) (hinner n).summable]
      _ = ∑' g : ℕ, ∑' n : ℕ, ENNReal.ofReal (z ^ (2 * g) / ((n : ℝ) + 1) ^ (2 * g + 2)) :=
            tsum_comm
      _ = ∑' g : ℕ, ENNReal.ofReal (outerTerm g) :=
            tsum_congr fun g ↦ by
              rw [← (houter_val g).tsum_eq,
                ENNReal.ofReal_tsum_of_nonneg (fun n ↦ ha_nonneg n g) (houter_val g).summable]
  have hsumm_outer : Summable outerTerm := by
    have hnn : Summable (fun g : ℕ ↦ (outerTerm g).toNNReal) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      simpa only [ENNReal.ofReal] using (henn ▸ ENNReal.ofReal_ne_top : _ ≠ ⊤)
    exact (NNReal.summable_coe.mpr hnn).congr fun g ↦ Real.coe_toNNReal _ (houter_nonneg g)
  have htsum_outer : ∑' g : ℕ, outerTerm g = S := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg houter_nonneg hsumm_outer
    rw [← henn] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg houter_nonneg) hS_nonneg).mp h1
  have houter_hasSum : HasSum outerTerm S := htsum_outer ▸ hsumm_outer.hasSum
  have hscaled := houter_hasSum.mul_left (-(x / (2 * π ^ 2)))
  have harg : π * z = x / 2 := by simp only [z]; field_simp [pi_ne_zero]
  have hscaled_lim : -(x / (2 * π ^ 2)) * S = (1 / 2) * cot (x / 2) - 1 / x := by
    dsimp only [S]
    rw [harg]
    dsimp only [z]
    field_simp [hx0, pi_ne_zero]
    ring
  rw [hscaled_lim] at hscaled
  refine hscaled.congr_fun fun g ↦ ?_
  dsimp only [outerTerm]
  rw [trigBernoulliReciprocalCoeff_def, ite_eq_right (Nat.succ_ne_zero g)]
  have hfac : ((2 * (g + 1)).factorial : ℝ) =
      (2 * (g : ℝ) + 2) * (2 * (g : ℝ) + 1) * ((2 * (g + 1) - 2).factorial : ℝ) := by
    have h0 := factorial_two_mul_eq (Nat.succ_pos g)
    push_cast at h0 ⊢
    linarith
  rw [hfac]
  have hpow_g : (-1 : ℝ) ^ (g + 1 + 1) = (-1 : ℝ) ^ (g + 2) := rfl
  have hz_pow : z ^ (2 * g) = x ^ (2 * g) / ((2 : ℝ) ^ (2 * g) * π ^ (2 * g)) := by
    simp only [z, div_pow, mul_pow]
  rw [hpow_g, hz_pow, pow_succ]
  have h2pow : (2 : ℝ) ^ (2 * g + 1) = (2 : ℝ) ^ (2 * g) * 2 := pow_succ _ _
  have hpipow : π ^ (2 * (g + 1)) = π ^ (2 * g) * π ^ 2 := by
    rw [show 2 * (g + 1) = 2 * g + 2 by omega, pow_add]
  rw [h2pow, hpipow]
  have h2g1 : 2 * (g : ℝ) + 1 ≠ 0 := by positivity
  have h2g2 : 2 * (g : ℝ) + 2 ≠ 0 := by positivity
  have hfac2 : ((2 * (g + 1) - 2).factorial : ℝ) ≠ 0 := by positivity
  have h2g_ne : (2 : ℝ) ^ (2 * g) ≠ 0 := by positivity
  have hpi_g_ne : π ^ (2 * g) ≠ 0 := by positivity [pi_pos]
  push_cast
  field_simp [pi_ne_zero, h2g1, h2g2, hfac2, h2g_ne, hpi_g_ne]
  ring

private lemma summable_trigBernoulliReciprocal_deriv_majorant {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 2 * π) :
    Summable (fun g : ℕ ↦ ((2 * (g : ℝ) + 1) / 12) * (r / (2 * π)) ^ (2 * g)) := by
  have hq_nonneg : 0 ≤ (r / (2 * π)) ^ 2 := sq_nonneg _
  have hq_lt : (r / (2 * π)) ^ 2 < 1 := by
    have h1 : r / (2 * π) < 1 := (div_lt_one (by positivity [pi_pos])).mpr hr
    have h0 : 0 ≤ r / (2 * π) := div_nonneg hr0 (by positivity [pi_pos])
    nlinarith
  have hnorm_lt : ‖(r / (2 * π)) ^ 2‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg hq_nonneg]
  have hs1 : Summable (fun g : ℕ ↦ ((g : ℝ) ^ 1) * ((r / (2 * π)) ^ 2) ^ g) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_lt
  have hs0 : Summable (fun g : ℕ ↦ ((r / (2 * π)) ^ 2) ^ g) :=
    summable_geometric_of_lt_one hq_nonneg hq_lt
  refine ((hs1.mul_left (1 / 6 : ℝ)).add (hs0.mul_left (1 / 12 : ℝ))).congr fun g ↦ ?_
  rw [pow_one, ← pow_mul, mul_comm 2 g]
  ring

private lemma sin_div_two_ne_zero_of_ne_zero_of_abs_lt {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2 * π) :
    sin (x / 2) ≠ 0 := by
  intro hsin
  have hC : Complex.sin ((x / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sin, hsin, Complex.ofReal_zero]
  have hx0C : ((x / 2 : ℝ) : ℂ) ≠ 0 := by
    simpa [Complex.ofReal_eq_zero] using div_ne_zero hx0 two_ne_zero
  have hnorm : ‖((x / 2 : ℝ) : ℂ)‖ < π := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact Complex.sin_ne_zero_of_norm_lt_pi hx0C hnorm hC

/-- Convergent Maclaurin series of `1 / (4 * sin(x/2)^2) - 1 / x^2` on `0 < |x| < 2 * π`:
`∑_{g=0}^∞ trigBernoulliReciprocalCoeff (g + 1) * x^{2g} = 1 / (4 sin(x/2)^2) - 1 / x^2`. -/
theorem hasSum_inv_four_mul_sin_sq_div_two_sub_inv_sq {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 2 * π) :
    HasSum (fun g : ℕ ↦ trigBernoulliReciprocalCoeff (g + 1) * x ^ (2 * g))
      (1 / (4 * sin (x / 2) ^ 2) - 1 / x ^ 2) := by
  let r : ℝ := (|x| + 2 * π) / 2
  have hxr : |x| < r := by simp only [r]; linarith
  have hr2pi : r < 2 * π := by simp only [r]; linarith
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg x) hxr
  let f : ℕ → ℝ → ℝ := fun g y ↦
    -((trigBernoulliReciprocalCoeff (g + 1) / (2 * (g : ℝ) + 1)) * y ^ (2 * g + 1))
  let f' : ℕ → ℝ → ℝ := fun g y ↦ -(trigBernoulliReciprocalCoeff (g + 1) * y ^ (2 * g))
  let u : ℕ → ℝ := fun g ↦ ((2 * (g : ℝ) + 1) / 12) * (r / (2 * π)) ^ (2 * g)
  have hu : Summable u := summable_trigBernoulliReciprocal_deriv_majorant hr0.le hr2pi
  have hf : ∀ g : ℕ, ∀ y ∈ Set.Ioo (-r) r, HasDerivAt (f g) (f' g y) y := fun g y _ ↦ by
    have hpow := (hasDerivAt_pow (2 * g + 1) y).const_mul
      (-(trigBernoulliReciprocalCoeff (g + 1) / (2 * (g : ℝ) + 1)))
    have hcoeff : 2 * (g : ℝ) + 1 ≠ 0 := by positivity
    convert hpow using 1
    · ext w; simp only [f]; ring
    · simp only [f', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.add_sub_cancel]
      field_simp [hcoeff]
  have hf' : ∀ g : ℕ, ∀ y ∈ Set.Ioo (-r) r, ‖f' g y‖ ≤ u g := fun g y hy ↦ by
    have hyr : |y| ≤ r := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    rw [Real.norm_eq_abs,
      show f' g y = -(trigBernoulliReciprocalCoeff (g + 1) * y ^ (2 * g)) by rfl,
      abs_neg, abs_mul, abs_of_nonneg (trigBernoulliReciprocalCoeff_nonneg (g + 1)), abs_pow]
    have hcoef := trigBernoulliReciprocalCoeff_le g
    have hpow : |y| ^ (2 * g) ≤ r ^ (2 * g) := pow_le_pow_left₀ (abs_nonneg y) hyr (2 * g)
    have hmul := mul_le_mul hcoef hpow (by positivity) (by positivity)
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← mul_pow, inv_mul_eq_div]
  have hf0 : Summable (fun g : ℕ ↦ f g 0) := by
    simp only [f, zero_pow (Nat.succ_ne_zero _), mul_zero, neg_zero]
    exact summable_zero
  have hx_mem : x ∈ Set.Ioo (-r) r := abs_lt.mp hxr
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := by constructor <;> linarith
  have hderiv_tsum : HasDerivAt (fun y ↦ ∑' g : ℕ, f g y) (∑' g : ℕ, f' g x) x :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hf hf' h0_mem hf0 hx_mem
  have hsumm_f' : Summable (fun g : ℕ ↦ f' g x) :=
    Summable.of_norm_bounded hu fun g ↦ hf' g x hx_mem
  let U : Set ℝ := {0}ᶜ ∩ Set.Ioo (-(2 * π)) (2 * π)
  have hU_open : IsOpen U := isOpen_compl_singleton.inter isOpen_Ioo
  have hxU : x ∈ U := ⟨hx0, abs_lt.mp hx⟩
  have hev : (fun y ↦ ∑' g : ℕ, f g y) =ᶠ[𝓝 x] (fun y ↦ (1 / 2) * cot (y / 2) - 1 / y) := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun y hy ↦ ?_
    exact (hasSum_inv_two_mul_cot_div_two_sub_inv hy.1 (abs_lt.mpr hy.2)).tsum_eq
  have hsin_ne : sin (x / 2) ≠ 0 := sin_div_two_ne_zero_of_ne_zero_of_abs_lt hx0 hx
  have hderiv_cot :
      HasDerivAt (fun y ↦ (1 / 2) * cot (y / 2) - 1 / y)
        (-(1 / (4 * sin (x / 2) ^ 2) - 1 / x ^ 2)) x := by
    have hhalf : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    have hcos : HasDerivAt (fun y : ℝ ↦ cos (y / 2)) (-sin (x / 2) * (1 / 2)) x := by
      simpa [Function.comp_def] using (hasDerivAt_cos (x / 2)).comp x hhalf
    have hsin : HasDerivAt (fun y : ℝ ↦ sin (y / 2)) (cos (x / 2) * (1 / 2)) x := by
      simpa [Function.comp_def] using (hasDerivAt_sin (x / 2)).comp x hhalf
    have hcot_div : HasDerivAt (fun y : ℝ ↦ cos (y / 2) / sin (y / 2))
        (((-sin (x / 2) * (1 / 2)) * sin (x / 2) - cos (x / 2) * (cos (x / 2) * (1 / 2))) /
          sin (x / 2) ^ 2) x :=
      hcos.div hsin hsin_ne
    have hcot_d : HasDerivAt (fun y : ℝ ↦ (1 / 2) * cot (y / 2))
        ((1 / 2) * (((-sin (x / 2) * (1 / 2)) * sin (x / 2) -
          cos (x / 2) * (cos (x / 2) * (1 / 2))) / sin (x / 2) ^ 2)) x := by
      simpa only [cot_eq_cos_div_sin] using hcot_div.const_mul (1 / 2 : ℝ)
    have hinv_d : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) / y) (-(1 : ℝ) / x ^ 2) x := by
      simpa only [one_div, neg_div] using hasDerivAt_inv hx0
    have hsub := hcot_d.sub hinv_d
    refine hsub.congr_deriv ?_
    have htrig : sin (x / 2) ^ 2 + cos (x / 2) ^ 2 = 1 := sin_sq_add_cos_sq (x / 2)
    field_simp [hx0, hsin_ne]
    nlinarith [htrig]
  have hval : ∑' g : ℕ, f' g x = -(1 / (4 * sin (x / 2) ^ 2) - 1 / x ^ 2) :=
    (hderiv_tsum.congr_of_eventuallyEq hev.symm).unique hderiv_cot
  have hhasSum_neg : HasSum (fun g : ℕ ↦ f' g x) (-(1 / (4 * sin (x / 2) ^ 2) - 1 / x ^ 2)) :=
    hval ▸ hsumm_f'.hasSum
  simpa only [f', neg_neg] using hhasSum_neg.neg

/-- Convergent Laurent series of `1 / (4 * x * sin(x/2)^2) - 1 / x^3` on `0 < |x| < 2 * π`:
`∑_{g=0}^∞ trigBernoulliReciprocalCoeff (g + 1) * x^{2g - 1}
  = 1 / (4 x sin(x/2)^2) - 1 / x^3`. -/
theorem hasSum_inv_four_mul_x_mul_sin_sq_div_two_sub_inv_cube {x : ℝ} (hx0 : x ≠ 0)
    (hx : |x| < 2 * π) :
    HasSum (fun g : ℕ ↦ trigBernoulliReciprocalCoeff (g + 1) * x ^ (2 * (g : ℤ) - 1))
      (1 / (4 * x * sin (x / 2) ^ 2) - 1 / x ^ 3) := by
  have h := (hasSum_inv_four_mul_sin_sq_div_two_sub_inv_sq hx0 hx).mul_right x⁻¹
  have hsin : sin (x / 2) ≠ 0 := sin_div_two_ne_zero_of_ne_zero_of_abs_lt hx0 hx
  have hlim : (1 / (4 * sin (x / 2) ^ 2) - 1 / x ^ 2) * x⁻¹ =
      1 / (4 * x * sin (x / 2) ^ 2) - 1 / x ^ 3 := by
    field_simp [hx0, hsin]
  rw [hlim] at h
  refine h.congr_fun fun g ↦ ?_
  rw [mul_assoc, zpow_sub₀ hx0, zpow_one, show (2 * (g : ℤ)) = ((2 * g : ℕ) : ℤ) by omega,
    zpow_natCast, div_eq_mul_inv]

private lemma one_div_two_pi_sq_le_coeff_mul_two_pi (g : ℕ) :
    1 / (2 * π ^ 2) ≤ trigBernoulliReciprocalCoeff (g + 1) * (2 * π) ^ (2 * g) := by
  rw [trigBernoulliReciprocalCoeff_eq_zeta (Nat.succ_pos g)]
  have h1 : (1 : ℝ) ≤ (riemannZeta ((2 * (g + 1) : ℕ) : ℝ)).re := by
    have hz := hasSum_zeta_nat (Nat.succ_ne_zero g)
    have hre := riemannZeta_two_mul_re_eq (Nat.succ_pos g)
    rw [hre, ← hz.tsum_eq]
    simpa using hz.summable.le_tsum 1 fun n _ ↦ by positivity
  have hnum : 2 * ((g + 1 : ℕ) : ℝ) - 1 = 2 * (g : ℝ) + 1 := by push_cast; ring
  have hden : (2 : ℝ) ^ (2 * (g + 1) - 1) * π ^ (2 * (g + 1)) =
      2 * π ^ 2 * (2 * π) ^ (2 * g) := by
    rw [show 2 * (g + 1) - 1 = 2 * g + 1 by omega, show 2 * (g + 1) = 2 * g + 2 by omega,
      pow_succ', pow_add, mul_pow]
    ring
  rw [hnum, hden]
  have hrew : (2 * (g : ℝ) + 1) * (riemannZeta ((2 * (g + 1) : ℕ) : ℝ)).re /
      (2 * π ^ 2 * (2 * π) ^ (2 * g)) * (2 * π) ^ (2 * g) =
      ((2 * (g : ℝ) + 1) * (riemannZeta ((2 * (g + 1) : ℕ) : ℝ)).re) / (2 * π ^ 2) := by
    have hp : (2 * π) ^ (2 * g) ≠ 0 := by positivity [pi_pos]
    field_simp [pi_ne_zero, hp]
  rw [hrew]
  refine div_le_div_of_nonneg_right ?_ (by positivity [pi_pos])
  nlinarith [Nat.cast_nonneg (α := ℝ) g]

/-- Exterior divergence for `2 * π ≤ |x|`: the reciprocal squared-sine Bernoulli series diverges
whenever `2 * π ≤ |x|`. -/
theorem not_summable_trigBernoulliReciprocal_of_two_pi_le {x : ℝ} (hx : 2 * π ≤ |x|) :
    ¬ Summable fun g : ℕ ↦ trigBernoulliReciprocalCoeff (g + 1) * x ^ (2 * g) := by
  intro hs
  have hlim := hs.norm.tendsto_atTop_zero
  have hge : ∀ g : ℕ, 1 / (2 * π ^ 2) ≤ ‖trigBernoulliReciprocalCoeff (g + 1) * x ^ (2 * g)‖ :=
    fun g ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (trigBernoulliReciprocalCoeff_pos (Nat.succ_pos g)),
        abs_pow]
      exact (one_div_two_pi_sq_le_coeff_mul_two_pi g).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [pi_pos]) hx (2 * g))
          (trigBernoulliReciprocalCoeff_nonneg (g + 1)))
  have hle : (1 / (2 * π ^ 2) : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hge)
  linarith [show (0 : ℝ) < 1 / (2 * π ^ 2) by positivity [pi_pos]]

/-- Boundary divergence at `x = 2 * π`: the reciprocal squared-sine Bernoulli series does not
converge at `x = 2 * π`. -/
theorem not_summable_trigBernoulliReciprocal_two_pi :
    ¬ Summable fun g : ℕ ↦ trigBernoulliReciprocalCoeff (g + 1) * (2 * π) ^ (2 * g) :=
  not_summable_trigBernoulliReciprocal_of_two_pi_le (le_abs_self (2 * π))

end Real
