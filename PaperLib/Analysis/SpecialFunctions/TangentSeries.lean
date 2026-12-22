module

public import PaperLib.Analysis.SpecialFunctions.LogCosine
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# Tangent Maclaurin Series, Zeta Monotonicity, and Bernoulli Identities

This module develops antitonicity and even-integer bounds of the real-axis Riemann zeta function on
$(1, \infty)$, the tangent Maclaurin coefficients `Real.tanSeriesCoeff` with their Bernoulli,
log-cosine, positivity, and geometric majorant estimates, and the convergent complex and real
Maclaurin power series expansions of `Complex.tan` and `Real.tan` on the sharp disk of radius
$\pi / 2$.

## Main declarations

* `Real.riemannZeta_re_antitoneOn`, `Real.riemannZeta_two_mul_nat_le_two`,
  `Real.riemannZeta_re_pos_of_one_lt`: antitonicity, positivity, and even-integer upper bound
  $\mathrm{Re}\,\zeta(2k) \le \pi^2 / 6$ on $(1, \infty)$.
* `Real.tanSeriesCoeff`, `Real.tanSeriesCoeff_def`, `Real.tanSeriesCoeff_eq_bernoulli`,
  `Real.tanSeriesCoeff_eq_logCosCoeff`, `Real.tanSeriesCoeff_zero`, `Real.tanSeriesCoeff_one`,
  `Real.tanSeriesCoeff_two`, `Real.tanSeriesCoeff_pos`, `Real.tanSeriesCoeff_nonneg`,
  `Real.tanSeriesCoeff_le`, `Real.tanSeriesCoeff_le_pi_sq_div_three`: tangent Maclaurin
  coefficients, Bernoulli and `Real.logCosCoeff` bridges, concrete evaluations, positivity, and
  geometric bounds.
* `Complex.tanSeriesFPS`, `Complex.tanSeriesFPS_def`, `Complex.tanSeriesFPS_coeff`,
  `Complex.tanSeriesFPS_coeff_two_mul`, `Complex.tanSeriesFPS_coeff_two_mul_add_one`,
  `Real.tanSeriesFPS`, `Real.tanSeriesFPS_def`, `Real.tanSeriesFPS_coeff`,
  `Real.tanSeriesFPS_coeff_two_mul`, `Real.tanSeriesFPS_coeff_two_mul_add_one`: formal
  multilinear power series for `Complex.tan` and `Real.tan`.
* `Complex.cos_ne_zero_of_norm_lt_pi_div_two`, `Complex.sin_ne_zero_of_norm_lt_pi`,
  `Complex.hasFPowerSeriesOnBall_tan`, `Real.hasFPowerSeriesOnBall_tan`, `Complex.hasSum_tan`,
  `Real.hasSum_tan`, `Complex.analyticAt_tan_zero`, `Real.analyticAt_tan_zero`,
  `Real.iteratedDeriv_tan_two_mul_zero`, `Real.iteratedDeriv_tan_two_mul_add_one_zero`,
  `Real.iteratedDeriv_tan_one_zero`, `Real.iteratedDeriv_tan_three_zero`: nonvanishing on small
  disks, convergent power series of radius $\pi / 2$, analyticity at $0$, and higher derivatives at
  the origin.
* `Real.hasSum_tan_pi_div_four`, `Real.iteratedDeriv_tan_five_zero`,
  `Real.not_summable_tanSeries_pi_div_two`, `Real.not_summable_tanSeries_of_pi_div_two_le`,
  `Complex.tanSeriesFPS_radius`, `Real.tanSeriesFPS_radius`,
  `Complex.not_hasFPowerSeriesOnBall_tan_of_pi_div_two_lt`,
  `Real.not_antitoneOn_riemannZeta_re_Ici_zero`: concrete evaluation, convergence-radius sharpness,
  and hypothesis-sharpness witnesses.

## References

* Sergiy Koshkin, Ivan Rocha, *Caustics of light rays and Euler's angle of inclination*,
  arXiv:2206.09510 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Real Topology

namespace Real

/-! ### Riemann zeta monotonicity and bounds on `(1, ∞)` -/

/-- On `(1, ∞)`, `s ↦ (riemannZeta s).re` is antitone. -/
theorem riemannZeta_re_antitoneOn :
    AntitoneOn (fun s : ℝ ↦ (riemannZeta s).re) (Set.Ioi 1) :=
  TauCeti.strictAntiOn_riemannZeta_re.antitoneOn

/-- At every even positive integer `2 * k` (`k ≥ 1`), `(riemannZeta (2 * k)).re ≤ π ^ 2 / 6`. -/
theorem riemannZeta_two_mul_nat_le_two {k : ℕ} (hk : 1 ≤ k) :
    (riemannZeta ((2 * k : ℕ) : ℝ)).re ≤ π ^ 2 / 6 := by
  have h2 : (2 : ℝ) ∈ Set.Ioi (1 : ℝ) := by norm_num
  have h2k_mem : ((2 * k : ℕ) : ℝ) ∈ Set.Ioi (1 : ℝ) := by
    rw [Set.mem_Ioi]; exact_mod_cast (by omega : 1 < 2 * k)
  have hle : (2 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
  have hanti := riemannZeta_re_antitoneOn h2 h2k_mem hle
  have hz2 : (riemannZeta ((2 : ℝ) : ℂ)).re = π ^ 2 / 6 := by
    have hr := riemannZeta_two
    have hof : ((2 : ℝ) : ℂ) = 2 := by norm_cast
    rw [hof, hr]
    have hpi : (π : ℂ) ^ 2 / 6 = (((π ^ 2 / 6 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hpi, Complex.ofReal_re]
  exact hanti.trans_eq hz2

/-- For every `s > 1`, `(riemannZeta s).re` is strictly positive (in fact `> 1`). -/
theorem riemannZeta_re_pos_of_one_lt {s : ℝ} (hs : 1 < s) : 0 < (riemannZeta s).re :=
  zero_lt_one.trans (TauCeti.one_lt_riemannZeta_re hs)

/-! ### Tangent Maclaurin coefficients and estimates -/

/-- The `n`-th odd-degree Maclaurin coefficient of `tan`, defined via `riemannZeta (2 * n + 2)`:
`tanSeriesCoeff n = 2 * (2 ^ (2 * n + 2) - 1) / π ^ (2 * n + 2) * (riemannZeta (2 * n + 2)).re`. -/
noncomputable def tanSeriesCoeff (n : ℕ) : ℝ :=
  2 * (2 ^ (2 * n + 2) - 1) / π ^ (2 * n + 2) * (riemannZeta ((2 * n + 2 : ℕ) : ℝ)).re

/-- Definitional unfolding lemma for `Real.tanSeriesCoeff`. -/
theorem tanSeriesCoeff_def (n : ℕ) :
    tanSeriesCoeff n =
      2 * (2 ^ (2 * n + 2) - 1) / π ^ (2 * n + 2) *
        (riemannZeta ((2 * n + 2 : ℕ) : ℝ)).re := rfl

/-- Bernoulli closed form of the tangent Maclaurin coefficient:
`tanSeriesCoeff n = (-1) ^ n * B_{2 n + 2} * (16 ^ (n + 1) - 4 ^ (n + 1)) / (2 * n + 2)!`. -/
theorem tanSeriesCoeff_eq_bernoulli (n : ℕ) :
    tanSeriesCoeff n =
      (-1 : ℝ) ^ n * (bernoulli (2 * n + 2) : ℝ) *
        ((16 : ℝ) ^ (n + 1) - (4 : ℝ) ^ (n + 1)) / ((2 * n + 2).factorial : ℝ) := by
  have hz := riemannZeta_two_mul_nat (Nat.succ_ne_zero n)
  have harg : (2 * ((n + 1 : ℕ) : ℂ)) = (((2 * n + 2 : ℕ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg] at hz
  have hre : (riemannZeta ((2 * n + 2 : ℕ) : ℝ)).re =
      (-1 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (2 * n + 1) * π ^ (2 * n + 2) *
        (bernoulli (2 * n + 2) : ℝ) / ((2 * n + 2).factorial : ℝ) := by
    have hcast : (-1 : ℂ) ^ (n + 1 + 1) * (2 : ℂ) ^ (2 * (n + 1) - 1) * (π : ℂ) ^ (2 * (n + 1)) *
        (bernoulli (2 * (n + 1)) : ℂ) / ((2 * (n + 1)).factorial : ℂ) =
        (((-1 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (2 * n + 1) * π ^ (2 * n + 2) *
          (bernoulli (2 * n + 2) : ℝ) / ((2 * n + 2).factorial : ℝ) : ℝ) : ℂ) := by
      have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      have hadd : n + 1 + 1 = n + 2 := by omega
      have hmul : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [hsub, hadd, hmul]
      push_cast; rfl
    rw [hz, hcast, Complex.ofReal_re]
  rw [tanSeriesCoeff_def, hre]
  have hsign : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n := by
    rw [pow_add]; norm_num
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (2 * n + 1) = (4 : ℝ) ^ (n + 1) := by
    have h1 : (2 : ℝ) ^ (2 * n + 2) = (4 : ℝ) ^ (n + 1) := by
      rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]; norm_num
    rw [← pow_succ', show (2 * n + 1) + 1 = 2 * n + 2 by omega, h1]
  have h4sq : (2 : ℝ) ^ (2 * n + 2) = (4 : ℝ) ^ (n + 1) := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]; norm_num
  have h16 : (4 : ℝ) ^ (n + 1) * (4 : ℝ) ^ (n + 1) = (16 : ℝ) ^ (n + 1) := by
    rw [← mul_pow]; norm_num
  have hfac_ne : ((2 * n + 2).factorial : ℝ) ≠ 0 := by positivity
  rw [hsign, h4sq]
  field_simp [pi_ne_zero, hfac_ne]
  rw [show (2 : ℝ) * ((4 : ℝ) ^ (n + 1) - 1) * (2 : ℝ) ^ (2 * n + 1) *
      (bernoulli (2 * n + 2) : ℝ) =
      (bernoulli (2 * n + 2) : ℝ) * (((4 : ℝ) ^ (n + 1) - 1) *
        ((2 : ℝ) * (2 : ℝ) ^ (2 * n + 1))) by ring, h2pow]
  calc
    (bernoulli (2 * n + 2) : ℝ) * (((4 : ℝ) ^ (n + 1) - 1) * (4 : ℝ) ^ (n + 1))
      = (bernoulli (2 * n + 2) : ℝ) *
          ((4 : ℝ) ^ (n + 1) * (4 : ℝ) ^ (n + 1) - (4 : ℝ) ^ (n + 1)) := by ring
    _ = (bernoulli (2 * n + 2) : ℝ) * ((16 : ℝ) ^ (n + 1) - (4 : ℝ) ^ (n + 1)) := by rw [h16]

/-- Exact relation between the Maclaurin coefficients of `tan` and `-log ∘ cos`:
`tanSeriesCoeff n = 2 * (n + 1) * logCosCoeff (n + 1)`. -/
theorem tanSeriesCoeff_eq_logCosCoeff (n : ℕ) :
    tanSeriesCoeff n = 2 * ((n : ℝ) + 1) * logCosCoeff (n + 1) := by
  rw [tanSeriesCoeff_eq_bernoulli, logCosCoeff_eq_four_pow (Nat.succ_pos n),
    abs_bernoulli_two_mul (n + 1) (Nat.succ_pos n)]
  have hmul : 2 * (n + 1) = 2 * n + 2 := by omega
  have hsign : (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n := by
    rw [show n + 1 + 1 = n + 2 by omega, pow_add]; norm_num
  have h16 : (4 : ℝ) ^ (n + 1) * ((4 : ℝ) ^ (n + 1) - 1) =
      (16 : ℝ) ^ (n + 1) - (4 : ℝ) ^ (n + 1) := by
    have hsq : (4 : ℝ) ^ (n + 1) * (4 : ℝ) ^ (n + 1) = (16 : ℝ) ^ (n + 1) := by
      rw [← mul_pow]; norm_num
    linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hfac : ((2 * n + 2).factorial : ℝ) ≠ 0 := by positivity
  rw [hmul, hsign]
  push_cast
  field_simp [hn1, hfac]
  rw [← h16]; ring

/-- Zeroth tangent Maclaurin coefficient: `tanSeriesCoeff 0 = 1`. -/
@[simp, grind =]
theorem tanSeriesCoeff_zero : tanSeriesCoeff 0 = 1 := by
  rw [tanSeriesCoeff_eq_logCosCoeff 0, logCosCoeff_one]; norm_num

/-- First tangent Maclaurin coefficient: `tanSeriesCoeff 1 = 1 / 3`. -/
theorem tanSeriesCoeff_one : tanSeriesCoeff 1 = 1 / 3 := by
  rw [tanSeriesCoeff_eq_logCosCoeff 1, logCosCoeff_two]; norm_num

/-- Second tangent Maclaurin coefficient: `tanSeriesCoeff 2 = 2 / 15`. -/
theorem tanSeriesCoeff_two : tanSeriesCoeff 2 = 2 / 15 := by
  rw [tanSeriesCoeff_eq_logCosCoeff 2, logCosCoeff_three]; norm_num

/-- Every tangent Maclaurin coefficient is strictly positive. -/
theorem tanSeriesCoeff_pos (n : ℕ) : 0 < tanSeriesCoeff n := by
  rw [tanSeriesCoeff_def]
  have hpow : (1 : ℝ) < (2 : ℝ) ^ (2 * n + 2) :=
    one_lt_pow₀ one_lt_two (by omega : 2 * n + 2 ≠ 0)
  have hz : 0 < (riemannZeta ((2 * n + 2 : ℕ) : ℝ)).re :=
    zero_lt_one.trans <|
      TauCeti.one_lt_riemannZeta_re (by exact_mod_cast (by omega : 1 < 2 * n + 2))
  have hpref : 0 < 2 * ((2 : ℝ) ^ (2 * n + 2) - 1) / π ^ (2 * n + 2) := by
    have hnum : 0 < (2 : ℝ) ^ (2 * n + 2) - 1 := sub_pos.mpr hpow
    positivity [pi_pos]
  exact mul_pos hpref hz

/-- Every tangent Maclaurin coefficient is nonnegative. -/
theorem tanSeriesCoeff_nonneg (n : ℕ) : 0 ≤ tanSeriesCoeff n :=
  (tanSeriesCoeff_pos n).le

/-- Sharp geometric upper bound `tanSeriesCoeff n ≤ (4 / 3) * (2 / π) ^ (2 * n)`. -/
theorem tanSeriesCoeff_le (n : ℕ) :
    tanSeriesCoeff n ≤ (4 / 3 : ℝ) * (2 / π) ^ (2 * n) := by
  rw [tanSeriesCoeff_def]
  have hz : (riemannZeta ((2 * n + 2 : ℕ) : ℝ)).re ≤ π ^ 2 / 6 := by
    simpa [show 2 * (n + 1) = 2 * n + 2 by omega] using
      riemannZeta_two_mul_nat_le_two (Nat.succ_pos n)
  have hsub : (2 : ℝ) ^ (2 * n + 2) - 1 ≤ (2 : ℝ) ^ (2 * n + 2) := by linarith
  have hpref_le : 2 * ((2 : ℝ) ^ (2 * n + 2) - 1) / π ^ (2 * n + 2) ≤
      2 * (2 : ℝ) ^ (2 * n + 2) / π ^ (2 * n + 2) := by
    gcongr
  have hpref_nonneg : 0 ≤ 2 * ((2 : ℝ) ^ (2 * n + 2) - 1) / π ^ (2 * n + 2) := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n + 2) :=
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    positivity [pi_pos]
  calc
    2 * ((2 : ℝ) ^ (2 * n + 2) - 1) / π ^ (2 * n + 2) *
        (riemannZeta ((2 * n + 2 : ℕ) : ℝ)).re
      ≤ (2 * (2 : ℝ) ^ (2 * n + 2) / π ^ (2 * n + 2)) * (π ^ 2 / 6) :=
        mul_le_mul hpref_le hz
          (zero_lt_one.trans <|
            TauCeti.one_lt_riemannZeta_re (by exact_mod_cast (by omega : 1 < 2 * n + 2))).le
          (by positivity [pi_pos])
    _ = (4 / 3 : ℝ) * (2 / π) ^ (2 * n) := by
        rw [pow_add, pow_add, div_pow]
        field_simp [pi_ne_zero]
        ring

/-- Relaxed geometric upper bound `tanSeriesCoeff n ≤ (π ^ 2 / 3) * (2 / π) ^ (2 * n)`. -/
theorem tanSeriesCoeff_le_pi_sq_div_three (n : ℕ) :
    tanSeriesCoeff n ≤ (π ^ 2 / 3) * (2 / π) ^ (2 * n) := by
  have hpi : (4 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
  have hconst : (4 / 3 : ℝ) ≤ π ^ 2 / 3 := by linarith
  exact (tanSeriesCoeff_le n).trans (mul_le_mul_of_nonneg_right hconst (by positivity [pi_pos]))

end Real

private lemma hasSum_odd_iff_of_even_zero {M : Type*} [NormedAddCommGroup M] [CompleteSpace M]
    {f : ℕ → M} (heven : ∀ m : ℕ, f (2 * m) = 0) {w : M} :
    HasSum f w ↔ HasSum (fun m : ℕ ↦ f (2 * m + 1)) w := by
  have he : HasSum (fun m : ℕ ↦ f (2 * m)) 0 := hasSum_zero.congr_fun heven
  constructor
  · intro h
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun a b hab ↦ by
      dsimp only at hab; omega
    have hsum : Summable (fun m : ℕ ↦ f (2 * m + 1)) := by
      change Summable (f ∘ fun m : ℕ ↦ 2 * m + 1)
      exact h.summable.comp_injective hinj
    have ho := hsum.hasSum
    have heq := (he.even_add_odd ho).unique h
    rw [zero_add] at heq
    exact heq ▸ ho
  · intro ho
    exact (zero_add w) ▸ he.even_add_odd ho

/-! ### Nonvanishing of `Complex.cos` and `Complex.sin` on small disks -/

namespace Complex

/-- `Complex.cos z` does not vanish on the open disk `‖z‖ < π / 2`. -/
theorem cos_ne_zero_of_norm_lt_pi_div_two {z : ℂ} (hz : ‖z‖ < Real.pi / 2) :
    Complex.cos z ≠ 0 := by
  rw [Complex.cos_ne_zero_iff]
  intro k hk
  have hk_ne : (2 * k + 1 : ℤ) ≠ 0 := by omega
  have hk_abs : (1 : ℝ) ≤ |(2 * (k : ℝ) + 1)| := by
    have : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs hk_ne
    exact_mod_cast this
  have hnorm : Real.pi / 2 ≤ ‖z‖ := by
    rw [hk, norm_div, norm_mul, Complex.norm_ofNat]
    have hcast : ((2 * (k : ℂ) + 1) : ℂ) = (((2 * (k : ℝ) + 1 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    calc
      Real.pi / 2 = 1 * Real.pi / 2 := by ring
      _ ≤ |2 * (k : ℝ) + 1| * Real.pi / 2 := by gcongr
  linarith

/-- `Complex.sin z` does not vanish on the punctured open disk `0 < ‖z‖ < π`. -/
theorem sin_ne_zero_of_norm_lt_pi {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi) :
    Complex.sin z ≠ 0 := by
  rw [Complex.sin_ne_zero_iff]
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk_ne
  · exact hz0 (by simpa using hk)
  · have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
      exact_mod_cast this
    have hnorm : Real.pi ≤ ‖z‖ := by
      rw [hk, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      calc
        Real.pi = 1 * Real.pi := by ring
        _ ≤ |(k : ℝ)| * Real.pi := by gcongr
    linarith

/-! ### Formal power series and convergent Maclaurin expansion of `tan` -/

/-- Formal multilinear power series of `Complex.tan` at `0`, with odd coefficients
`Real.tanSeriesCoeff n` at degree `2 * n + 1` and zero even coefficients. -/
noncomputable def tanSeriesFPS : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun k ↦
    if Odd k then (Real.tanSeriesCoeff (k / 2) : ℂ) else 0

/-- Definitional unfolding lemma for `Complex.tanSeriesFPS`. -/
theorem tanSeriesFPS_def :
    tanSeriesFPS = FormalMultilinearSeries.ofScalars ℂ fun k ↦
      if Odd k then (Real.tanSeriesCoeff (k / 2) : ℂ) else 0 := rfl

/-- Scalar coefficient extraction for `Complex.tanSeriesFPS`. -/
@[simp, grind =]
theorem tanSeriesFPS_coeff (k : ℕ) :
    tanSeriesFPS.coeff k = if Odd k then (Real.tanSeriesCoeff (k / 2) : ℂ) else 0 := by
  rw [tanSeriesFPS_def, FormalMultilinearSeries.coeff_ofScalars]

/-- Even-degree coefficients of `Complex.tanSeriesFPS` vanish. -/
theorem tanSeriesFPS_coeff_two_mul (n : ℕ) : tanSeriesFPS.coeff (2 * n) = 0 := by
  rw [tanSeriesFPS_coeff, ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul n))]

/-- Odd-degree coefficients of `Complex.tanSeriesFPS` equal `(Real.tanSeriesCoeff n : ℂ)`. -/
theorem tanSeriesFPS_coeff_two_mul_add_one (n : ℕ) :
    tanSeriesFPS.coeff (2 * n + 1) = (Real.tanSeriesCoeff n : ℂ) := by
  rw [tanSeriesFPS_coeff, ite_eq_left (odd_two_mul_add_one n),
    show (2 * n + 1) / 2 = n by omega]

private lemma complex_hasSum_tan_mul_I {x : ℝ} (hx : |x| < Real.pi / 2) :
    HasSum (fun n : ℕ ↦ (Real.tanSeriesCoeff n : ℂ) * ((x : ℂ) * I) ^ (2 * n + 1))
      (Complex.tan ((x : ℂ) * I)) := by
  have hreal := Bernoulli.hasSum_rescaled_bernoulli_div_factorial hx
  have hC := (Complex.ofRealCLM.hasSum hreal).mul_left (-I)
  have hlim : -I * Complex.ofRealCLM (-Real.tanh x) = Complex.tan ((x : ℂ) * I) := by
    simp only [Complex.ofRealCLM_apply]
    rw [Complex.ofReal_neg, Complex.ofReal_tanh, Complex.tan_mul_I]
    ring
  rw [hlim] at hC
  refine hC.congr_fun fun n ↦ ?_
  simp only [Complex.ofRealCLM_apply]
  rw [Real.tanSeriesCoeff_eq_bernoulli]
  have hIp : I ^ (2 * n + 1) = (-1 : ℂ) ^ n * I := by
    rw [pow_succ, pow_mul, I_sq]
  have hm1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  push_cast
  rw [mul_pow, hIp]
  linear_combination
    ((bernoulli (2 * n + 2) : ℂ) * ((16 : ℂ) ^ (n + 1) - (4 : ℂ) ^ (n + 1)) /
      ((2 * n + 2).factorial : ℂ) * (x : ℂ) ^ (2 * n + 1) * I) * hm1

private lemma ofReal_pi_div_two_le_tanSeriesFPS_radius :
    ENNReal.ofReal (Real.pi / 2) ≤ tanSeriesFPS.radius := by
  refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr_lt ↦ ?_
  have hr_lt_pi : (r : ℝ) < Real.pi / 2 := ENNReal.coe_lt_ofReal.mp hr_lt
  refine tanSeriesFPS.le_radius_of_summable_norm ?_
  have hratio_lt : 2 * (r : ℝ) / Real.pi < 1 := by
    rw [div_lt_one Real.pi_pos]; linarith
  refine ((summable_geometric_of_lt_one (by positivity [Real.pi_pos]) hratio_lt).mul_left
      (2 * Real.pi / 3)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  rw [tanSeriesFPS_def, FormalMultilinearSeries.ofScalars_norm]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hnot : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr ⟨m, rfl⟩
    rw [ite_eq_right hnot, norm_zero, zero_mul]
    positivity [Real.pi_pos]
  · have hodd : Odd (2 * m + 1) := odd_two_mul_add_one m
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [ite_eq_left hodd, hdiv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.tanSeriesCoeff_pos m)]
    have hle := mul_le_mul_of_nonneg_right (Real.tanSeriesCoeff_le m) (pow_nonneg r.val_nonneg
        (2 * m + 1))
    refine hle.trans_eq ?_
    rw [pow_succ, pow_succ, div_pow, div_pow, mul_pow]
    field_simp [Real.pi_ne_zero]
    norm_num

private lemma hasSum_tanSeriesFPS_iff {z : ℂ} {w : ℂ} :
    HasSum (fun k : ℕ ↦ tanSeriesFPS k fun _ ↦ z) w ↔
      HasSum (fun n : ℕ ↦ (Real.tanSeriesCoeff n : ℂ) * z ^ (2 * n + 1)) w := by
  have heven : ∀ m : ℕ, (tanSeriesFPS (2 * m) fun _ ↦ z) = 0 := fun m ↦ by
    rw [tanSeriesFPS_def, FormalMultilinearSeries.ofScalars_apply_eq,
      ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul m)), zero_smul]
  have hodd : ∀ m : ℕ,
      (tanSeriesFPS (2 * m + 1) fun _ ↦ z) = (Real.tanSeriesCoeff m : ℂ) * z ^ (2 * m + 1) :=
    fun m ↦ by
      rw [tanSeriesFPS_def, FormalMultilinearSeries.ofScalars_apply_eq,
        ite_eq_left (odd_two_mul_add_one m), show (2 * m + 1) / 2 = m by omega, smul_eq_mul]
  exact (hasSum_odd_iff_of_even_zero heven).trans
    ⟨fun h ↦ h.congr_fun fun m ↦ (hodd m).symm, fun h ↦ h.congr_fun fun m ↦ hodd m⟩

/-- `Complex.tan` has formal power series `Complex.tanSeriesFPS` at `0` on the open disk of
radius `π / 2`. -/
theorem hasFPowerSeriesOnBall_tan :
    HasFPowerSeriesOnBall Complex.tan tanSeriesFPS 0 (ENNReal.ofReal (Real.pi / 2)) := by
  have hr_pos : 0 < ENNReal.ofReal (Real.pi / 2) := ENNReal.ofReal_pos.mpr Real.pi_div_two_pos
  have hr_le : ENNReal.ofReal (Real.pi / 2) ≤ tanSeriesFPS.radius :=
    ofReal_pi_div_two_le_tanSeriesFPS_radius
  have hfps : HasFPowerSeriesOnBall tanSeriesFPS.sum tanSeriesFPS 0
      (ENNReal.ofReal (Real.pi / 2)) :=
    (tanSeriesFPS.hasFPowerSeriesOnBall (lt_of_lt_of_le hr_pos hr_le)).mono hr_pos hr_le
  let U : Set ℂ := Metric.ball 0 (Real.pi / 2)
  have heq_ball : Metric.eball (0 : ℂ) (ENNReal.ofReal (Real.pi / 2)) = U := by
    simp [U]
  have han_sum : AnalyticOnNhd ℂ tanSeriesFPS.sum U := by
    rw [← heq_ball]; exact hfps.analyticOnNhd
  have han_tan : AnalyticOnNhd ℂ Complex.tan U := by
    intro z hz
    rw [show Complex.tan = fun w ↦ Complex.sin w / Complex.cos w from
      funext Complex.tan_eq_sin_div_cos]
    exact Complex.analyticAt_sin.div Complex.analyticAt_cos
      (cos_ne_zero_of_norm_lt_pi_div_two (by simpa [U, Metric.mem_ball, dist_zero_right] using hz))
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] 0, tanSeriesFPS.sum z = Complex.tan z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, h0W, hWV⟩ := hV
    obtain ⟨δ, hδ_pos, hδW⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
    let x : ℝ := min (δ / 2) (Real.pi / 4)
    have hx_pos : 0 < x := lt_min (by linarith) (by positivity [Real.pi_pos])
    have hx_lt : |x| < Real.pi / 2 := by
      rw [abs_of_pos hx_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    let z₀ : ℂ := (x : ℂ) * I
    have hz₀_norm : ‖z₀‖ = x := by
      simp [z₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
    have hz₀_W : z₀ ∈ W := hδW (by
      rw [Metric.mem_ball, dist_zero_right, hz₀_norm]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [hz₀_norm, norm_zero] at this
      linarith
    have hz₀_eball : z₀ ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (Real.pi / 2)) := by
      rw [heq_ball, Metric.mem_ball, dist_zero_right, hz₀_norm]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    refine ⟨z₀, hWV ⟨hz₀_W, hz₀_ne⟩, ?_⟩
    have hs1 : HasSum (fun n : ℕ ↦ (Real.tanSeriesCoeff n : ℂ) * z₀ ^ (2 * n + 1))
        (tanSeriesFPS.sum z₀) :=
      hasSum_tanSeriesFPS_iff.mp (by simpa using hfps.hasSum hz₀_eball)
    have hs2 : HasSum (fun n : ℕ ↦ (Real.tanSeriesCoeff n : ℂ) * z₀ ^ (2 * n + 1))
        (Complex.tan z₀) :=
      complex_hasSum_tan_mul_I hx_lt
    exact hs1.unique hs2
  have heq_on : Set.EqOn tanSeriesFPS.sum Complex.tan U :=
    han_sum.eqOn_of_preconnected_of_frequently_eq han_tan
      (convex_ball (0 : ℂ) (Real.pi / 2)).isPreconnected
      (Metric.mem_ball_self Real.pi_div_two_pos) hfreq
  refine ⟨hr_le, hr_pos, fun {y} hy ↦ ?_⟩
  have hy_U : y ∈ U := heq_ball ▸ hy
  have hsum := hfps.hasSum hy
  rw [zero_add, heq_on hy_U] at hsum
  rwa [zero_add]

/-- Convergent complex Maclaurin series for `Complex.tan z` on `‖z‖ < π / 2`. -/
theorem hasSum_tan {z : ℂ} (hz : ‖z‖ < Real.pi / 2) :
    HasSum (fun n : ℕ ↦ (Real.tanSeriesCoeff n : ℂ) * z ^ (2 * n + 1)) (Complex.tan z) := by
  have hz_mem : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (Real.pi / 2)) := by
    rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
    exact hz
  have hfps := hasFPowerSeriesOnBall_tan.hasSum hz_mem
  rw [zero_add] at hfps
  exact hasSum_tanSeriesFPS_iff.mp hfps

/-- `Complex.tan` is complex-analytic at `0`. -/
theorem analyticAt_tan_zero : AnalyticAt ℂ Complex.tan 0 :=
  hasFPowerSeriesOnBall_tan.analyticAt

end Complex

namespace Real

/-- Formal multilinear power series of `Real.tan` at `0`, with odd coefficients
`Real.tanSeriesCoeff n` at degree `2 * n + 1` and zero even coefficients. -/
noncomputable def tanSeriesFPS : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ fun k ↦
    if Odd k then tanSeriesCoeff (k / 2) else 0

/-- Definitional unfolding lemma for `Real.tanSeriesFPS`. -/
theorem tanSeriesFPS_def :
    tanSeriesFPS = FormalMultilinearSeries.ofScalars ℝ fun k ↦
      if Odd k then tanSeriesCoeff (k / 2) else 0 := rfl

/-- Scalar coefficient extraction for `Real.tanSeriesFPS`. -/
@[simp, grind =]
theorem tanSeriesFPS_coeff (k : ℕ) :
    tanSeriesFPS.coeff k = if Odd k then tanSeriesCoeff (k / 2) else 0 := by
  rw [tanSeriesFPS_def, FormalMultilinearSeries.coeff_ofScalars]

/-- Even-degree coefficients of `Real.tanSeriesFPS` vanish. -/
theorem tanSeriesFPS_coeff_two_mul (n : ℕ) : tanSeriesFPS.coeff (2 * n) = 0 := by
  rw [tanSeriesFPS_coeff, ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul n))]

/-- Odd-degree coefficients of `Real.tanSeriesFPS` equal `Real.tanSeriesCoeff n`. -/
theorem tanSeriesFPS_coeff_two_mul_add_one (n : ℕ) :
    tanSeriesFPS.coeff (2 * n + 1) = tanSeriesCoeff n := by
  rw [tanSeriesFPS_coeff, ite_eq_left (odd_two_mul_add_one n),
    show (2 * n + 1) / 2 = n by omega]

/-- Convergent real Maclaurin series for `Real.tan x` on `|x| < π / 2`. -/
theorem hasSum_tan {x : ℝ} (hx : |x| < π / 2) :
    HasSum (fun n : ℕ ↦ tanSeriesCoeff n * x ^ (2 * n + 1)) (tan x) := by
  have hxC : ‖(x : ℂ)‖ < π / 2 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := Complex.hasSum_tan hxC
  rw [← Complex.ofReal_tan] at hC
  exact_mod_cast hC

private lemma hasSum_tanSeriesFPS_iff {x : ℝ} {w : ℝ} :
    HasSum (fun k : ℕ ↦ tanSeriesFPS k fun _ ↦ x) w ↔
      HasSum (fun n : ℕ ↦ tanSeriesCoeff n * x ^ (2 * n + 1)) w := by
  have heven : ∀ m : ℕ, (tanSeriesFPS (2 * m) fun _ ↦ x) = 0 := fun m ↦ by
    rw [tanSeriesFPS_def, FormalMultilinearSeries.ofScalars_apply_eq,
      ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul m)), zero_smul]
  have hodd : ∀ m : ℕ,
      (tanSeriesFPS (2 * m + 1) fun _ ↦ x) = tanSeriesCoeff m * x ^ (2 * m + 1) := fun m ↦ by
    rw [tanSeriesFPS_def, FormalMultilinearSeries.ofScalars_apply_eq,
      ite_eq_left (odd_two_mul_add_one m), show (2 * m + 1) / 2 = m by omega, smul_eq_mul]
  exact (hasSum_odd_iff_of_even_zero heven).trans
    ⟨fun h ↦ h.congr_fun fun m ↦ (hodd m).symm, fun h ↦ h.congr_fun fun m ↦ hodd m⟩

/-- `Real.tan` has formal power series `Real.tanSeriesFPS` at `0` on the open interval of radius
`π / 2`. -/
theorem hasFPowerSeriesOnBall_tan :
    HasFPowerSeriesOnBall tan tanSeriesFPS 0 (ENNReal.ofReal (π / 2)) := by
  have hr_pos : 0 < ENNReal.ofReal (π / 2) := ENNReal.ofReal_pos.mpr pi_div_two_pos
  have hr_le : ENNReal.ofReal (π / 2) ≤ tanSeriesFPS.radius := by
    have hnorm : ∀ k : ℕ, ‖tanSeriesFPS k‖ ≤ ‖Complex.tanSeriesFPS k‖ := fun k ↦ by
      rw [Complex.tanSeriesFPS_def, tanSeriesFPS_def, FormalMultilinearSeries.ofScalars_norm,
        FormalMultilinearSeries.ofScalars_norm]
      split_ifs <;> simp [Complex.norm_real]
    exact Complex.hasFPowerSeriesOnBall_tan.r_le.trans
      (FormalMultilinearSeries.radius_le_of_le hnorm)
  refine ⟨hr_le, hr_pos, fun {y} hy ↦ ?_⟩
  rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
  rw [zero_add]
  exact hasSum_tanSeriesFPS_iff.mpr (hasSum_tan hy)

/-- `Real.tan` is real-analytic at `0`. -/
theorem analyticAt_tan_zero : AnalyticAt ℝ tan 0 :=
  hasFPowerSeriesOnBall_tan.analyticAt

/-- All even-order iterated derivatives of `Real.tan` at `0` vanish. -/
theorem iteratedDeriv_tan_two_mul_zero (n : ℕ) : iteratedDeriv (2 * n) tan 0 = 0 := by
  have h := hasFPowerSeriesOnBall_tan.factorial_smul 1 (2 * n)
  rw [← iteratedDeriv_eq_iteratedFDeriv, tanSeriesFPS_def,
    FormalMultilinearSeries.ofScalars_apply_eq,
    ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul n)), zero_smul, smul_zero] at h
  exact h.symm

/-- All odd-order iterated derivatives of `Real.tan` at `0` satisfy
`iteratedDeriv (2 * n + 1) Real.tan 0 = (2 * n + 1)! * Real.tanSeriesCoeff n`. -/
theorem iteratedDeriv_tan_two_mul_add_one_zero (n : ℕ) :
    iteratedDeriv (2 * n + 1) tan 0 = ((2 * n + 1).factorial : ℝ) * tanSeriesCoeff n := by
  have h := hasFPowerSeriesOnBall_tan.factorial_smul 1 (2 * n + 1)
  rw [← iteratedDeriv_eq_iteratedFDeriv, tanSeriesFPS_def,
    FormalMultilinearSeries.ofScalars_apply_eq, ite_eq_left (odd_two_mul_add_one n),
    show (2 * n + 1) / 2 = n by omega, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at h
  exact h.symm

/-- First derivative of `Real.tan` at `0`: `iteratedDeriv 1 Real.tan 0 = 1`. -/
theorem iteratedDeriv_tan_one_zero : iteratedDeriv 1 tan 0 = 1 := by
  simp [iteratedDeriv_tan_two_mul_add_one_zero 0]

/-- Third derivative of `Real.tan` at `0`: `iteratedDeriv 3 Real.tan 0 = 2`. -/
theorem iteratedDeriv_tan_three_zero : iteratedDeriv 3 tan 0 = 2 := by
  have h := iteratedDeriv_tan_two_mul_add_one_zero 1
  rw [show 2 * 1 + 1 = 3 by rfl, tanSeriesCoeff_one] at h
  norm_num [Nat.factorial] at h ⊢
  exact h

/-! ### Concrete evaluations and sharpness witnesses -/

/-- Positive evaluation witness at `π / 4`:
`∑' n, tanSeriesCoeff n * (π / 4) ^ (2 * n + 1) = 1`. -/
theorem hasSum_tan_pi_div_four :
    HasSum (fun n : ℕ ↦ tanSeriesCoeff n * (π / 4) ^ (2 * n + 1)) 1 := by
  have hlt : |π / 4| < π / 2 := by
    rw [abs_of_pos (by positivity [pi_pos])]
    linarith [pi_pos]
  simpa [tan_pi_div_four] using hasSum_tan hlt

/-- Fifth derivative of `Real.tan` at `0`: `iteratedDeriv 5 Real.tan 0 = 16`. -/
theorem iteratedDeriv_tan_five_zero : iteratedDeriv 5 tan 0 = 16 := by
  have h := iteratedDeriv_tan_two_mul_add_one_zero 2
  rw [show 2 * 2 + 1 = 5 by rfl, tanSeriesCoeff_two] at h
  norm_num [Nat.factorial] at h ⊢
  exact h

private lemma three_div_pi_le_tanSeriesCoeff_mul_pi_div_two (n : ℕ) :
    3 / π ≤ tanSeriesCoeff n * (π / 2) ^ (2 * n + 1) := by
  rw [tanSeriesCoeff_def]
  have hz : (1 : ℝ) ≤ (riemannZeta ((2 * n + 2 : ℕ) : ℝ)).re :=
    (TauCeti.one_lt_riemannZeta_re (by exact_mod_cast (by omega : 1 < 2 * n + 2))).le
  have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * n + 2) := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (2 * n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcoef :
      3 / π ≤ 2 * ((2 : ℝ) ^ (2 * n + 2) - 1) / π ^ (2 * n + 2) * (π / 2) ^ (2 * n + 1) := by
    have hrew : 2 * ((2 : ℝ) ^ (2 * n + 2) - 1) / π ^ (2 * n + 2) * (π / 2) ^ (2 * n + 1) =
        (4 - 1 / (2 : ℝ) ^ (2 * n)) / π := by
      rw [pow_succ, pow_succ, pow_succ, div_pow]
      field_simp [pi_ne_zero]
      ring
    rw [hrew]
    have hle1 : (1 : ℝ) / (2 : ℝ) ^ (2 * n) ≤ 1 := by
      exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) pi_pos.le
  have hsub_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * n + 2) - 1 := by linarith
  calc
    3 / π ≤ 2 * ((2 : ℝ) ^ (2 * n + 2) - 1) / π ^ (2 * n + 2) * (π / 2) ^ (2 * n + 1) := hcoef
    _ ≤ 2 * ((2 : ℝ) ^ (2 * n + 2) - 1) / π ^ (2 * n + 2) * (π / 2) ^ (2 * n + 1) *
          (riemannZeta ((2 * n + 2 : ℕ) : ℝ)).re :=
        le_mul_of_one_le_right (by positivity [pi_pos, hsub_nn]) hz
    _ = 2 * ((2 : ℝ) ^ (2 * n + 2) - 1) / π ^ (2 * n + 2) *
          (riemannZeta ((2 * n + 2 : ℕ) : ℝ)).re * (π / 2) ^ (2 * n + 1) := by ring

/-- Boundary divergence witness at `x = π / 2`: the tangent Maclaurin series does not converge at
the radius boundary `π / 2`. -/
theorem not_summable_tanSeries_pi_div_two :
    ¬ Summable fun n : ℕ ↦ tanSeriesCoeff n * (π / 2) ^ (2 * n + 1) := by
  intro hs
  have hlim := hs.tendsto_atTop_zero
  have hge : ∀ n : ℕ, 3 / π ≤ tanSeriesCoeff n * (π / 2) ^ (2 * n + 1) :=
    three_div_pi_le_tanSeriesCoeff_mul_pi_div_two
  have hle : (3 / π : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall hge)
  linarith [show (0 : ℝ) < 3 / π by positivity [pi_pos]]

/-- Exterior divergence witness: for every `x` with `π / 2 ≤ |x|`, the tangent Maclaurin series
does not converge. -/
theorem not_summable_tanSeries_of_pi_div_two_le {x : ℝ} (hx : π / 2 ≤ |x|) :
    ¬ Summable fun n : ℕ ↦ tanSeriesCoeff n * x ^ (2 * n + 1) := by
  intro hs
  have hlim := hs.norm.tendsto_atTop_zero
  have hge : ∀ n : ℕ, 3 / π ≤ ‖tanSeriesCoeff n * x ^ (2 * n + 1)‖ := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (tanSeriesCoeff_pos n), abs_pow]
    exact (three_div_pi_le_tanSeriesCoeff_mul_pi_div_two n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [pi_pos]) hx (2 * n + 1))
        (tanSeriesCoeff_nonneg n))
  have hle : (3 / π : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall hge)
  linarith [show (0 : ℝ) < 3 / π by positivity [pi_pos]]

/-- Sharp convergence radius of `Real.tanSeriesFPS`: `Real.tanSeriesFPS.radius = π / 2`. -/
theorem tanSeriesFPS_radius : tanSeriesFPS.radius = ENNReal.ofReal (π / 2) := by
  refine le_antisymm ?_ hasFPowerSeriesOnBall_tan.r_le
  by_contra hlt
  push Not at hlt
  have hmem : (π / 2 : ℝ) ∈ Metric.eball (0 : ℝ) tanSeriesFPS.radius := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_ofReal_abs, abs_of_pos pi_div_two_pos]
    exact hlt
  have hsumm : Summable fun k : ℕ ↦ tanSeriesFPS k fun _ ↦ (π / 2 : ℝ) :=
    tanSeriesFPS.summable hmem
  have hodd_sum : Summable fun n : ℕ ↦ tanSeriesCoeff n * (π / 2) ^ (2 * n + 1) := by
    have hcomp := hsumm.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [tanSeriesFPS_def, FormalMultilinearSeries.ofScalars_apply_eq,
      ite_eq_left (odd_two_mul_add_one n), show (2 * n + 1) / 2 = n by omega, smul_eq_mul]
  exact not_summable_tanSeries_pi_div_two hodd_sum

/-- Negative witness showing the `(1, ∞)` domain restriction in `riemannZeta_re_antitoneOn` is
necessary: `s ↦ (riemannZeta s).re` is not antitone on `[0, ∞)`. -/
theorem not_antitoneOn_riemannZeta_re_Ici_zero :
    ¬ AntitoneOn (fun s : ℝ ↦ (riemannZeta s).re) (Set.Ici 0) := by
  intro hanti
  have h02 := hanti (by norm_num : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (2 : ℝ) ∈ Set.Ici 0)
    (by norm_num)
  have hz0 : (riemannZeta ((0 : ℝ) : ℂ)).re = -1 / 2 := by
    rw [Complex.ofReal_zero, riemannZeta_zero]
    norm_num
  have hz2 : (riemannZeta ((2 : ℝ) : ℂ)).re = π ^ 2 / 6 := by
    have hof : ((2 : ℝ) : ℂ) = 2 := by norm_cast
    rw [hof, riemannZeta_two]
    have hpi : (π : ℂ) ^ 2 / 6 = (((π ^ 2 / 6 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hpi, Complex.ofReal_re]
  dsimp only at h02
  rw [hz0, hz2] at h02
  linarith [sq_nonneg π]

end Real

namespace Complex

/-- Sharp convergence radius of `Complex.tanSeriesFPS`: `Complex.tanSeriesFPS.radius = π / 2`. -/
theorem tanSeriesFPS_radius : tanSeriesFPS.radius = ENNReal.ofReal (Real.pi / 2) := by
  refine le_antisymm ?_ hasFPowerSeriesOnBall_tan.r_le
  have hnorm : ∀ k : ℕ, ‖Real.tanSeriesFPS k‖ ≤ ‖tanSeriesFPS k‖ := fun k ↦ by
    rw [Real.tanSeriesFPS_def, tanSeriesFPS_def, FormalMultilinearSeries.ofScalars_norm,
      FormalMultilinearSeries.ofScalars_norm]
    split_ifs <;> simp [Complex.norm_real]
  exact (FormalMultilinearSeries.radius_le_of_le hnorm).trans_eq Real.tanSeriesFPS_radius

/-- Boundary sharpness for `Complex.hasFPowerSeriesOnBall_tan`: `Complex.tan` cannot admit
`Complex.tanSeriesFPS` as a convergent power series on any ball of radius `r > π / 2`. -/
theorem not_hasFPowerSeriesOnBall_tan_of_pi_div_two_lt {r : ℝ} (hr : Real.pi / 2 < r) :
    ¬ HasFPowerSeriesOnBall Complex.tan tanSeriesFPS 0 (ENNReal.ofReal r) := by
  intro hfps
  have hle : ENNReal.ofReal r ≤ ENNReal.ofReal (Real.pi / 2) := by
    simpa only [tanSeriesFPS_radius] using hfps.r_le
  have hr_le : r ≤ Real.pi / 2 :=
    (ENNReal.ofReal_le_ofReal_iff Real.pi_div_two_pos.le).mp hle
  linarith

end Complex
