module

public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
public import TauCeti.Analysis.Complex.Laurent.Series
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.OrderDeriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Integer-Order Modified Bessel Functions and Universal-Cover Continuation

Complex analytic theory of integer-order modified Bessel functions `Complex.besselI` and
`Complex.besselK`, proved under standard Lean axioms:

1. **Circle integrals and Laurent generating series of `Complex.besselI`**: Cauchy contour
   integrals on `C(0, 1)` and `C(0, R)`, Laurent coefficient identification on `ℂ \ {0}`, the
   Schlömilch–Jacobi–Anger Laurent expansion `∑_{n ∈ ℤ} I_n(z) t^n = exp (z * (t + t⁻¹) / 2)`
   for `t ≠ 0`, and bilateral specializations at `t = ±1`.
2. **Universal-cover continuation `Complex.besselKUniv`**: entire continuation representing
   `K_n(exp w)` via its principal-part sum, logarithmic `besselI` term, and digamma power series,
   with order symmetry, global holomorphy, Schwarz reflection, and agreement
   `besselKUniv n (Complex.log z) = besselK n z` on `{z : ℂ | 0 < z.re}`.
3. **Derivatives, ODE, Wronskian, and monodromy**: universal-cover contiguous and derivative
   recurrences, logarithmic-coordinate ODE `W''(w) = (exp (2 * w) + n^2) * W(w)`, bilinear
   Wronskian identity, and monodromy formulas under `w ↦ w + m * π * I`.

## Main declarations

* `Complex.besselI_eq_circleIntegral`, `Complex.besselI_eq_circleIntegral_neg`,
  `Complex.besselI_eq_circleIntegral_radius`,
  `Complex.circleLaurentCoeff_exp_mul_add_inv_div_two_one`,
  `Complex.circleLaurentCoeff_exp_mul_add_inv_div_two`,
  `Complex.hasLaurentSeriesOnAnnulus_exp_mul_add_inv_div_two`, `Complex.hasSum_besselI_laurent`,
  `Complex.summable_besselI_laurent`, `Complex.tsum_besselI_laurent`,
  `Complex.hasSum_besselI_int`, `Complex.hasSum_neg_one_zpow_mul_besselI_int`.
* `Complex.besselKUniv`, `Complex.besselKUniv_def`, `Complex.besselKUniv_natCast`,
  `Complex.besselKUniv_neg_left`, `Complex.besselKUniv_natAbs`,
  `Complex.summable_besselKUniv_series`, `Complex.analyticAt_besselKUniv`,
  `Complex.analyticOnNhd_besselKUniv`, `Complex.differentiableAt_besselKUniv`,
  `Complex.differentiable_besselKUniv`, `Complex.contDiff_besselKUniv`,
  `Complex.besselKUniv_conj`, `Complex.besselKUniv_ofReal_log`, `Complex.besselKUniv_ofReal`,
  `Complex.besselKUniv_log_eq_besselK`, `Complex.besselK_exp_eq_besselKUniv`.
* `Complex.hasDerivAt_besselKUniv_eq_neg_add_div`, `Complex.deriv_besselKUniv_eq_neg_add_div`,
  `Complex.exp_mul_besselKUniv_add_one_sub`, `Complex.deriv_besselKUniv`,
  `Complex.hasDerivAt_besselKUniv`, `Complex.deriv_besselKUniv_eq_sub`,
  `Complex.deriv_deriv_besselKUniv`, `Complex.exp_mul_besselI_mul_besselKUniv_add`,
  `Complex.besselKUniv_add_int_mul_pi_I`, `Complex.besselKUniv_add_pi_I`,
  `Complex.besselKUniv_sub_pi_I`, `Complex.besselKUniv_sub_pi_I_sub_add_pi_I`,
  `Complex.besselKUniv_add_int_mul_pi_I_two_term`.

## References

* Guido Carlet, Francisco Hernández Iglesias, *Infinite-dimensional Dubrovin-Frobenius manifolds
  and the Stokes phenomenon*, arXiv:2203.13142 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory Metric
open scoped Topology ENNReal Real

namespace Complex

/-! ### Circle integrals and Laurent generating series of `Complex.besselI` -/

private lemma circleIntegral_exp_mul_add_inv_div_two_zpow (k : ℤ) (z : ℂ) :
    (∮ w in C(0, 1), exp (z * (w + w⁻¹) / 2) * w ^ k) =
      2 * (Real.pi : ℂ) * I * besselI ((k + 1 : ℤ) : ℂ) z := by
  let m : ℤ := k + 1
  let g : ℝ → ℂ := fun θ ↦ exp (z * cos θ) * exp ((m : ℂ) * θ * I)
  have hg_cont : Continuous g := by fun_prop
  have hcircle : (∮ w in C(0, 1), exp (z * (w + w⁻¹) / 2) * w ^ k) =
      I * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [deriv_circleMap, circleMap, zero_add, ofReal_one, one_mul, smul_eq_mul]
    have hcos : (exp ((θ : ℂ) * I) + (exp ((θ : ℂ) * I))⁻¹) / 2 = cos θ := by
      rw [← exp_neg, Complex.cos, neg_mul]
    have hzpow : exp ((θ : ℂ) * I) * exp ((θ : ℂ) * I) ^ k = exp ((m : ℂ) * θ * I) := by
      rw [← zpow_one_add₀ (exp_ne_zero _), add_comm 1 k, ← exp_intCast_mul]
      dsimp [m]; ring_nf
    rw [show z * (exp ((θ : ℂ) * I) + (exp ((θ : ℂ) * I))⁻¹) / 2 =
        z * ((exp ((θ : ℂ) * I) + (exp ((θ : ℂ) * I))⁻¹) / 2) by ring, hcos,
      show exp ((θ : ℂ) * I) * I * (exp (z * cos θ) * exp ((θ : ℂ) * I) ^ k) =
        I * (exp (z * cos θ) * (exp ((θ : ℂ) * I) * exp ((θ : ℂ) * I) ^ k)) by ring, hzpow]
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp [g]
    rw [← ofReal_cos, ← ofReal_cos, Real.cos_add_two_pi, ofReal_add, ofReal_mul, ofReal_ofNat,
      show (m : ℂ) * ((θ : ℂ) + 2 * Real.pi) * I =
        (m : ℂ) * θ * I + (m : ℂ) * (2 * Real.pi * I) by ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = ∫ θ in (-Real.pi)..Real.pi, g θ := by
    have h1 := hg_per.intervalIntegral_add_eq (-Real.pi) 0
    rw [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring, zero_add] at h1
    exact h1.symm
  have hsplit : ∫ θ in (-Real.pi)..Real.pi, g θ =
      (∫ θ in (-Real.pi)..0, g θ) + ∫ θ in (0 : ℝ)..Real.pi, g θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hneg : ∫ θ in (-Real.pi)..0, g θ =
      ∫ θ in (0 : ℝ)..Real.pi, exp (z * cos θ) * exp (-((m : ℂ) * θ * I)) := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) g).symm
    rw [neg_zero] at h; rw [h]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [g]; rw [ofReal_neg, cos_neg, show (m : ℂ) * -(θ : ℂ) * I = -((m : ℂ) * θ * I) by ring]
  have hcomb : ∫ θ in (-Real.pi)..Real.pi, g θ =
      2 * ∫ θ in (0 : ℝ)..Real.pi, exp (z * cos θ) * cos ((m : ℂ) * θ) := by
    rw [hsplit, hneg, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ : ℝ ↦
        exp (z * cos θ) * exp (-((m : ℂ) * θ * I))).intervalIntegrable 0 Real.pi)
      (hg_cont.intervalIntegrable 0 Real.pi), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [g]
    rw [show cos ((m : ℂ) * θ) = (exp ((m : ℂ) * θ * I) + exp (-((m : ℂ) * θ * I))) / 2 by
      rw [Complex.cos, neg_mul]]
    ring
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hcircle, hshift, hcomb, besselI_int_eq_integral]
  dsimp [m]; field_simp [hpi]

/-- Unit-circle Cauchy integral representation for integer-order `Complex.besselI`:
`I_n(z) = (2 π i)⁻¹ ∮_{|w| = 1} exp(z (w + w⁻¹) / 2) w^(-n - 1) dw`. -/
theorem besselI_eq_circleIntegral_neg (n : ℤ) (z : ℂ) :
    besselI (n : ℂ) z =
      (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ w in C(0, 1), exp (z * (w + w⁻¹) / 2) * w ^ (-n - 1) := by
  have hpi : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [circleIntegral_exp_mul_add_inv_div_two_zpow (-n - 1) z,
    show (-n - 1 + 1 : ℤ) = -n by ring, Int.cast_neg, besselI_neg_int, inv_mul_cancel_left₀ hpi]

/-- Unit-circle integral representation for integer-order `Complex.besselI` with positive shift:
`I_n(z) = (2 π i)⁻¹ ∮_{|w| = 1} exp(z (w + w⁻¹) / 2) w^(n - 1) dw`. -/
theorem besselI_eq_circleIntegral (n : ℤ) (z : ℂ) :
    besselI (n : ℂ) z =
      (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ w in C(0, 1), exp (z * (w + w⁻¹) / 2) * w ^ (n - 1) := by
  have hpi : (2 : ℂ) * (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [circleIntegral_exp_mul_add_inv_div_two_zpow (n - 1) z,
    show (n - 1 + 1 : ℤ) = n by ring, inv_mul_cancel_left₀ hpi]

/-- The `n`-th unit-circle Laurent coefficient of `w ↦ exp (z * (w + w⁻¹) / 2)` centered at `0`
is `Complex.besselI n z`. -/
theorem circleLaurentCoeff_exp_mul_add_inv_div_two_one (z : ℂ) (n : ℤ) :
    TauCeti.circleLaurentCoeff (fun w : ℂ ↦ exp (z * (w + w⁻¹) / 2)) 0 1 n =
      besselI (n : ℂ) z := by
  rw [TauCeti.circleLaurentCoeff_def, besselI_eq_circleIntegral_neg]; simp [smul_eq_mul, mul_comm]

/-- On `ℂ \ {0} = eball 0 ⊤ \ closedBall 0 0`, `w ↦ exp (z * (w + w⁻¹) / 2)` has Laurent series
with `n`-th coefficient `besselI n z`. -/
theorem hasLaurentSeriesOnAnnulus_exp_mul_add_inv_div_two (z : ℂ) :
    TauCeti.HasLaurentSeriesOnAnnulus
      (fun w : ℂ ↦ exp (z * (w + w⁻¹) / 2)) (fun n : ℤ ↦ besselI (n : ℂ) z) 0 0 ⊤ := by
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ exp (z * (w + w⁻¹) / 2))
      (eball (0 : ℂ) ⊤ \ closedBall 0 0) := fun w hw ↦ by
    have hw0 : w ≠ 0 := by simpa [closedBall_zero] using hw.2
    exact (by fun_prop (disch := exact hw0) :
      DifferentiableAt ℂ (fun u : ℂ ↦ exp (z * (u + u⁻¹) / 2)) w).differentiableWithinAt
  have hL := hdiff.hasLaurentSeriesOnAnnulus (ρ := 1) le_rfl zero_lt_one ENNReal.ofReal_lt_top
  rwa [funext (circleLaurentCoeff_exp_mul_add_inv_div_two_one z)] at hL

/-- For every positive radius `0 < R`, the `n`-th Laurent coefficient of
`w ↦ exp (z * (w + w⁻¹) / 2)` on `C(0, R)` equals `Complex.besselI n z`. -/
theorem circleLaurentCoeff_exp_mul_add_inv_div_two (z : ℂ) {R : ℝ} (hR : 0 < R) (n : ℤ) :
    TauCeti.circleLaurentCoeff (fun w : ℂ ↦ exp (z * (w + w⁻¹) / 2)) 0 R n =
      besselI (n : ℂ) z :=
  (hasLaurentSeriesOnAnnulus_exp_mul_add_inv_div_two z).circleLaurentCoeff_eq
    hR ENNReal.ofReal_lt_top n

/-- Circle integral representation of `Complex.besselI n z` over `C(0, R)` for `0 < R`. -/
theorem besselI_eq_circleIntegral_radius (n : ℤ) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    besselI (n : ℂ) z =
      (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ w in C(0, R), exp (z * (w + w⁻¹) / 2) * w ^ (-n - 1) := by
  rw [← circleLaurentCoeff_exp_mul_add_inv_div_two z hR n, TauCeti.circleLaurentCoeff_def]
  simp [smul_eq_mul, mul_comm]

/-- **Laurent generating series for integer-order modified Bessel functions**: for `z : ℂ` and
`t ≠ 0`, `∑_{n ∈ ℤ} I_n(z) t^n = exp (z * (t + t⁻¹) / 2)`. -/
theorem hasSum_besselI_laurent (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun n : ℤ ↦ besselI (n : ℂ) z * t ^ n) (exp (z * (t + t⁻¹) / 2)) := by
  have hmem : t ∈ eball (0 : ℂ) ⊤ \ closedBall 0 0 := by simp [eball_top, closedBall_zero, ht]
  exact ((hasLaurentSeriesOnAnnulus_exp_mul_add_inv_div_two z).hasSum hmem).congr_fun fun n ↦ by
    simp [smul_eq_mul, mul_comm]

/-- Summability of `n ↦ besselI n z * t ^ n` for `t ≠ 0`. -/
theorem summable_besselI_laurent (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    Summable (fun n : ℤ ↦ besselI (n : ℂ) z * t ^ n) :=
  (hasSum_besselI_laurent z ht).summable

/-- Total sum `∑' n : ℤ, besselI n z * t ^ n = exp (z * (t + t⁻¹) / 2)` for `t ≠ 0`. -/
theorem tsum_besselI_laurent (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    (∑' n : ℤ, besselI (n : ℂ) z * t ^ n) = exp (z * (t + t⁻¹) / 2) :=
  (hasSum_besselI_laurent z ht).tsum_eq

/-- Bilateral summation identity `∑_{n ∈ ℤ} I_n(z) = exp z` (`t = 1`). -/
theorem hasSum_besselI_int (z : ℂ) : HasSum (fun n : ℤ ↦ besselI (n : ℂ) z) (exp z) := by
  have h := hasSum_besselI_laurent z one_ne_zero
  rw [inv_one, show z * ((1 : ℂ) + 1) / 2 = z by ring] at h
  simpa using h

/-- Alternating bilateral summation identity `∑_{n ∈ ℤ} (-1)^n I_n(z) = exp (-z)` (`t = -1`). -/
theorem hasSum_neg_one_zpow_mul_besselI_int (z : ℂ) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * besselI (n : ℂ) z) (exp (-z)) := by
  have h := hasSum_besselI_laurent z (neg_ne_zero.mpr one_ne_zero)
  rw [inv_neg, inv_one, show z * ((-1 : ℂ) + -1) / 2 = -z by ring] at h
  exact h.congr_fun fun n ↦ mul_comm _ _

/-! ### Universal-cover continuation `Complex.besselKUniv`: series and holomorphicity -/

/-- Universal-cover analytic continuation of the integer-order Macdonald function `K_n(exp w)`
for `n : ℤ` and `w : ℂ`, defined via the finite principal part, the logarithmic `besselI` term,
and the digamma power series in `exp (2 * w) / 4`. -/
@[pp_nodot]
def besselKUniv (n : ℤ) (w : ℂ) : ℂ :=
  (1 / 2 : ℂ) * exp (-(n.natAbs : ℂ) * w) * (2 : ℂ) ^ n.natAbs *
      ∑ k ∈ Finset.range n.natAbs,
        ((n.natAbs - 1 - k).factorial : ℂ) / (k.factorial : ℂ) * (-exp (2 * w) / 4) ^ k +
    (-1 : ℂ) ^ (n.natAbs + 1) * (w - Real.log 2) * besselI (n.natAbs : ℂ) (exp w) +
    (-1 : ℂ) ^ n.natAbs * (1 / 2 : ℂ) * exp ((n.natAbs : ℂ) * w) / (2 : ℂ) ^ n.natAbs *
      ∑' k : ℕ, ((Real.digamma (k + 1) + Real.digamma (n.natAbs + k + 1) : ℝ) : ℂ) *
        (exp (2 * w) / 4) ^ k / ((k.factorial : ℂ) * ((n.natAbs + k).factorial : ℂ))

/-- Unfolding formula for `Complex.besselKUniv`. -/
theorem besselKUniv_def (n : ℤ) (w : ℂ) :
    besselKUniv n w =
      (1 / 2 : ℂ) * exp (-(n.natAbs : ℂ) * w) * (2 : ℂ) ^ n.natAbs *
          ∑ k ∈ Finset.range n.natAbs,
            ((n.natAbs - 1 - k).factorial : ℂ) / (k.factorial : ℂ) * (-exp (2 * w) / 4) ^ k +
        (-1 : ℂ) ^ (n.natAbs + 1) * (w - Real.log 2) * besselI (n.natAbs : ℂ) (exp w) +
        (-1 : ℂ) ^ n.natAbs * (1 / 2 : ℂ) * exp ((n.natAbs : ℂ) * w) / (2 : ℂ) ^ n.natAbs *
          ∑' k : ℕ, ((Real.digamma (k + 1) + Real.digamma (n.natAbs + k + 1) : ℝ) : ℂ) *
            (exp (2 * w) / 4) ^ k / ((k.factorial : ℂ) * ((n.natAbs + k).factorial : ℂ)) := by
  rfl

/-- Series expansion of `Complex.besselKUniv` for nonnegative integer order `m : ℕ`. -/
theorem besselKUniv_natCast (m : ℕ) (w : ℂ) :
    besselKUniv (m : ℤ) w =
      (1 / 2 : ℂ) * exp (-(m : ℂ) * w) * (2 : ℂ) ^ m *
          ∑ k ∈ Finset.range m,
            ((m - 1 - k).factorial : ℂ) / (k.factorial : ℂ) * (-exp (2 * w) / 4) ^ k +
        (-1 : ℂ) ^ (m + 1) * (w - Real.log 2) * besselI (m : ℂ) (exp w) +
        (-1 : ℂ) ^ m * (1 / 2 : ℂ) * exp ((m : ℂ) * w) / (2 : ℂ) ^ m *
          ∑' k : ℕ, ((Real.digamma (k + 1) + Real.digamma (m + k + 1) : ℝ) : ℂ) *
            (exp (2 * w) / 4) ^ k / ((k.factorial : ℂ) * ((m + k).factorial : ℂ)) := by
  rw [besselKUniv_def, Int.natAbs_natCast]

/-- Order reflection symmetry `besselKUniv (-n) w = besselKUniv n w`. -/
@[simp, grind =]
theorem besselKUniv_neg_left (n : ℤ) (w : ℂ) : besselKUniv (-n) w = besselKUniv n w := by
  rw [besselKUniv_def, besselKUniv_def, Int.natAbs_neg]

/-- Order reduction `besselKUniv (n.natAbs : ℤ) w = besselKUniv n w`. -/
theorem besselKUniv_natAbs (n : ℤ) (w : ℂ) :
    besselKUniv (n.natAbs : ℤ) w = besselKUniv n w := by
  rw [besselKUniv_def, besselKUniv_def, Int.natAbs_natCast]

private lemma abs_digamma_add_le (n : ℕ) {v : ℝ} (hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    |Real.digamma ((n : ℝ) + 1 + v)| ≤ (n : ℝ) + 3 := by
  set y : ℝ := (n : ℝ) + 1 + v
  have hy_half : 1 / 2 ≤ y := by linarith [hv.1, Nat.cast_nonneg (α := ℝ) n]
  have hy_pos : 0 < y := by linarith
  have hinv_le : 1 / y ≤ 2 := (div_le_iff₀ hy_pos).mpr (by linarith)
  have hlog_upper : Real.log y ≤ (n : ℝ) + 1 := by
    linarith [Real.log_le_sub_one_of_pos hy_pos, hv.2]
  have hlog_lower : -((n : ℝ) + 1) ≤ Real.log y := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy_pos)
    rw [Real.log_inv] at h1
    have hinv2 : y⁻¹ ≤ 2 := by simpa [one_div] using hinv_le
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog_abs : |Real.log y| ≤ (n : ℝ) + 1 := abs_le.mpr ⟨hlog_lower, hlog_upper⟩
  calc |Real.digamma y|
      ≤ |Real.digamma y - Real.log y| + |Real.log y| := by
          simpa using abs_add_le (Real.digamma y - Real.log y) (Real.log y)
    _ ≤ 1 / y + ((n : ℝ) + 1) := add_le_add (Real.abs_digamma_sub_log_le hy_pos) hlog_abs
    _ ≤ (n : ℝ) + 3 := by linarith

private def besselKPrinSum (m : ℕ) (u : ℂ) : ℂ :=
  ∑ k ∈ Finset.range m, ((m - 1 - k).factorial : ℂ) / (k.factorial : ℂ) * (-u) ^ k

private def besselKDigammaCoeff (m k : ℕ) : ℂ :=
  ((Real.digamma (k + 1) + Real.digamma (m + k + 1) : ℝ) : ℂ) /
    ((k.factorial : ℂ) * ((m + k).factorial : ℂ))

private def besselKDigammaSeries (m : ℕ) (u : ℂ) : ℂ :=
  ∑' k : ℕ, besselKDigammaCoeff m k * u ^ k

private lemma besselKDigammaSeries_eq (m : ℕ) (u : ℂ) :
    (∑' k : ℕ, ((Real.digamma (k + 1) + Real.digamma (m + k + 1) : ℝ) : ℂ) * u ^ k /
        ((k.factorial : ℂ) * ((m + k).factorial : ℂ))) = besselKDigammaSeries m u :=
  tsum_congr fun k ↦ by simp [besselKDigammaCoeff, div_mul_eq_mul_div]

private lemma besselKUniv_eq_parts (n : ℤ) (w : ℂ) :
    besselKUniv n w =
      (1 / 2 : ℂ) * exp (-(n.natAbs : ℂ) * w) * (2 : ℂ) ^ n.natAbs *
          besselKPrinSum n.natAbs (exp (2 * w) / 4) +
        (-1 : ℂ) ^ (n.natAbs + 1) * (w - Real.log 2) * besselI (n.natAbs : ℂ) (exp w) +
        (-1 : ℂ) ^ n.natAbs * (1 / 2 : ℂ) * exp ((n.natAbs : ℂ) * w) / (2 : ℂ) ^ n.natAbs *
          besselKDigammaSeries n.natAbs (exp (2 * w) / 4) := by
  rw [besselKUniv_def, besselKDigammaSeries_eq]; simp only [besselKPrinSum, neg_div]

private lemma norm_besselKDigammaCoeff_mul_le (m k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ‖besselKDigammaCoeff m k‖ * r ^ k ≤
      ((m : ℝ) + 6) * ((2 * r) ^ k / (k.factorial : ℝ)) := by
  have hv0 : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hd1 : |Real.digamma ((k : ℝ) + 1)| ≤ (k : ℝ) + 3 := by simpa using abs_digamma_add_le k hv0
  have hd2 : |Real.digamma ((m : ℝ) + (k : ℝ) + 1)| ≤ (m : ℝ) + (k : ℝ) + 3 := by
    simpa [Nat.cast_add, add_assoc] using abs_digamma_add_le (m + k) hv0
  have hnum : |Real.digamma (k + 1) + Real.digamma (m + k + 1)| ≤
      ((m : ℝ) + 6) * (2 : ℝ) ^ k := by
    have hsum : |Real.digamma ((k : ℝ) + 1) + Real.digamma ((m : ℝ) + (k : ℝ) + 1)| ≤
        (m : ℝ) + 2 * (k : ℝ) + 6 :=
      (abs_add_le _ _).trans (by linarith)
    have hk_pow : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
    have hlin : (m : ℝ) + 2 * (k : ℝ) + 6 ≤ ((m : ℝ) + 6) * (2 : ℝ) ^ k := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
    simpa [Nat.cast_add, add_assoc] using hsum.trans hlin
  have hfac_ge : (k.factorial : ℝ) ≤ (k.factorial : ℝ) * ((m + k).factorial : ℝ) :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos (m + k))
  rw [besselKDigammaCoeff, norm_div, norm_mul, norm_real, Real.norm_eq_abs, norm_natCast,
    norm_natCast]
  calc |Real.digamma (k + 1) + Real.digamma (m + k + 1)| /
        ((k.factorial : ℝ) * ((m + k).factorial : ℝ)) * r ^ k
      ≤ (((m : ℝ) + 6) * (2 : ℝ) ^ k) / (k.factorial : ℝ) * r ^ k := by gcongr
    _ = ((m : ℝ) + 6) * ((2 * r) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring

private lemma summable_besselKDigammaCoeff_mul_pow (m : ℕ) (u : ℂ) :
    Summable (fun k : ℕ ↦ besselKDigammaCoeff m k * u ^ k) :=
  Summable.of_norm <|
    ((Real.summable_pow_div_factorial (2 * ‖u‖)).mul_left ((m : ℝ) + 6)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ by
        rw [norm_mul, norm_pow]; exact norm_besselKDigammaCoeff_mul_le m k ‖u‖ (norm_nonneg u)

/-- Summability of the digamma power series entering `Complex.besselKUniv`. -/
theorem summable_besselKUniv_series (m : ℕ) (w : ℂ) :
    Summable fun k : ℕ ↦
      ((Real.digamma (k + 1) + Real.digamma (m + k + 1) : ℝ) : ℂ) *
        (exp (2 * w) / 4) ^ k / ((k.factorial : ℂ) * ((m + k).factorial : ℂ)) :=
  (summable_besselKDigammaCoeff_mul_pow m (exp (2 * w) / 4)).congr fun k ↦ by
    simp [besselKDigammaCoeff, div_mul_eq_mul_div]

private lemma hasFPowerSeriesOnBall_besselKDigammaSeries (m : ℕ) :
    HasFPowerSeriesOnBall (besselKDigammaSeries m)
      (FormalMultilinearSeries.ofScalars ℂ (besselKDigammaCoeff m)) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℂ (besselKDigammaCoeff m)
  have hrad : p.radius = ⊤ :=
    FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦
      ((Real.summable_pow_div_factorial (2 * (r : ℝ))).mul_left
        ((m : ℝ) + 6)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
        rw [FormalMultilinearSeries.ofScalars_norm]
        exact norm_besselKDigammaCoeff_mul_le m k (r : ℝ) r.coe_nonneg
  refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {y} _ ↦ ?_⟩
  rw [zero_add, besselKDigammaSeries]
  exact (summable_besselKDigammaCoeff_mul_pow m y).hasSum.congr_fun fun k ↦ by
    simp [smul_eq_mul, mul_comm]

/-- `Complex.besselKUniv n` is complex-analytic at every `w : ℂ`. -/
@[fun_prop]
theorem analyticAt_besselKUniv (n : ℤ) (w : ℂ) : AnalyticAt ℂ (besselKUniv n) w := by
  let m : ℕ := n.natAbs
  have hser : AnalyticOnNhd ℂ (besselKDigammaSeries m) univ := by
    simpa [eball_top] using (hasFPowerSeriesOnBall_besselKDigammaSeries m).analyticOnNhd
  have hser_at : AnalyticAt ℂ (fun u : ℂ ↦ besselKDigammaSeries m (exp (2 * u) / 4)) w :=
    (hser _ (mem_univ _)).comp (by fun_prop)
  have hprin_at : AnalyticAt ℂ (fun u : ℂ ↦ besselKPrinSum m (exp (2 * u) / 4)) w := by
    dsimp [besselKPrinSum]; fun_prop
  have hbI : AnalyticAt ℂ (fun u : ℂ ↦ besselI ((m : ℤ) : ℂ) (exp u)) w :=
    (analyticAt_besselI_int (m : ℤ) (exp w)).comp (by fun_prop)
  rw [Int.cast_natCast] at hbI
  rw [funext (besselKUniv_eq_parts n)]; fun_prop

/-- `Complex.besselKUniv n` is entire (`AnalyticOnNhd ℂ _ Set.univ`). -/
@[fun_prop]
theorem analyticOnNhd_besselKUniv (n : ℤ) : AnalyticOnNhd ℂ (besselKUniv n) univ :=
  fun w _ ↦ analyticAt_besselKUniv n w

/-- `Complex.besselKUniv n` is complex-differentiable at every `w : ℂ`. -/
@[fun_prop]
theorem differentiableAt_besselKUniv (n : ℤ) (w : ℂ) : DifferentiableAt ℂ (besselKUniv n) w :=
  (analyticAt_besselKUniv n w).differentiableAt

/-- `Complex.besselKUniv n` is complex-differentiable on all of `ℂ`. -/
@[fun_prop]
theorem differentiable_besselKUniv (n : ℤ) : Differentiable ℂ (besselKUniv n) :=
  fun w ↦ differentiableAt_besselKUniv n w

/-- `Complex.besselKUniv n` is `C^∞` complex-smooth on all of `ℂ`. -/
@[fun_prop]
theorem contDiff_besselKUniv (n : ℤ) : ContDiff ℂ ⊤ (besselKUniv n) :=
  (analyticOnNhd_besselKUniv n).contDiff

/-- Schwarz reflection `conj (besselKUniv n w) = besselKUniv n (conj w)` on `ℂ`. -/
theorem besselKUniv_conj (n : ℤ) (w : ℂ) :
    starRingEnd ℂ (besselKUniv n w) = besselKUniv n (starRingEnd ℂ w) := by
  have hbI : starRingEnd ℂ (besselI (n.natAbs : ℂ) (exp w)) =
      besselI (n.natAbs : ℂ) (exp (starRingEnd ℂ w)) := by
    simpa [← exp_conj] using besselI_int_conj (n.natAbs : ℤ) (exp w)
  have hprin : starRingEnd ℂ (besselKPrinSum n.natAbs (exp (2 * w) / 4)) =
      besselKPrinSum n.natAbs (exp (2 * starRingEnd ℂ w) / 4) := by
    simp [besselKPrinSum, ← exp_conj, map_ofNat]
  have htsum : starRingEnd ℂ (besselKDigammaSeries n.natAbs (exp (2 * w) / 4)) =
      besselKDigammaSeries n.natAbs (exp (2 * starRingEnd ℂ w) / 4) := by
    rw [← besselKDigammaSeries_eq, ← besselKDigammaSeries_eq]
    refine ((summable_besselKUniv_series n.natAbs w).hasSum.map (starRingEnd ℂ)
      conjCLE.continuous).tsum_eq.symm.trans ?_
    refine ((summable_besselKUniv_series n.natAbs
      (starRingEnd ℂ w)).hasSum.congr_fun fun k ↦ ?_).tsum_eq
    simp only [Function.comp_apply, map_div₀, map_mul, map_pow, conj_ofReal, map_natCast,
      map_ofNat, ← exp_conj]
  rw [besselKUniv_eq_parts, besselKUniv_eq_parts]
  simp only [map_add, map_mul, map_div₀, map_pow, map_sub, map_neg, map_one, map_ofNat,
    map_natCast, conj_ofReal, ← exp_conj]
  rw [hbI, hprin, htsum]

/-! ### Principal-branch agreement with `Real.besselK` and `Complex.besselK` -/

private lemma exists_gamma_lower_bound :
    ∃ δ > 0, ∀ n : ℕ, ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), δ ≤ Real.Gamma ((n : ℝ) + 1 + v) := by
  have hcont : ContinuousOn Real.Gamma (Icc (1 / 2 : ℝ) (5 / 2)) := fun y hy ↦
    (Real.differentiableAt_Gamma fun k ↦ by
      linarith [hy.1, Nat.cast_nonneg (α := ℝ) k]).continuousAt.continuousWithinAt
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, by norm_num⟩ hcont
  refine ⟨Real.Gamma y₀, Real.Gamma_pos_of_pos (by linarith [hy₀.1]), fun n ↦ ?_⟩
  induction n with
  | zero => exact fun v hv ↦ hmin ⟨by linarith [hv.1], by linarith [hv.2]⟩
  | succ n ih =>
    intro v hv
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact hmin ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · have hw1 : 1 ≤ (n : ℝ) + 1 + v := by
        linarith [hv.1, (show (1 : ℝ) ≤ n by exact_mod_cast hn_pos)]
      rw [show ((n + 1 : ℕ) : ℝ) + 1 + v = ((n : ℝ) + 1 + v) + 1 by push_cast; ring,
        Real.Gamma_add_one (by linarith)]
      nlinarith [ih v hv, Real.Gamma_pos_of_pos (by linarith : 0 < (n : ℝ) + 1 + v)]

private def besselKPhi (a : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  a ^ u / Real.Gamma ((n : ℝ) + 1 + u)

private def besselKTailDiff (a : ℝ) (m k : ℕ) (u : ℝ) : ℝ :=
  a ^ (2 * k + m) *
    (besselKPhi a k (-u) / ((m + k).factorial : ℝ) - besselKPhi a (m + k) u / (k.factorial : ℝ))

private lemma hasDerivAt_besselKPhi {a : ℝ} (ha : 0 < a) (n : ℕ) {v : ℝ}
    (hv : v ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt (besselKPhi a n)
      ((Real.log a - Real.digamma ((n : ℝ) + 1 + v)) * besselKPhi a n v) v := by
  have hnv : 0 < (n : ℝ) + 1 + v := by linarith [hv.1, Nat.cast_nonneg (α := ℝ) n]
  have hreg : ∀ k : ℕ, (n : ℝ) + 1 + v ≠ -(k : ℝ) := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlg : HasDerivAt (fun u : ℝ ↦ Real.log (Real.Gamma ((n : ℝ) + 1 + u)))
      (Real.digamma ((n : ℝ) + 1 + v)) v := by
    simpa [Function.comp_def, mul_one] using
      (Real.hasDerivAt_log_Gamma hreg).comp v ((hasDerivAt_id v).const_add ((n : ℝ) + 1))
  have hexp := (((hasDerivAt_id v).mul_const (Real.log a)).sub hlg).exp
  have hev : besselKPhi a n =ᶠ[𝓝 v]
      fun u : ℝ ↦ Real.exp (u * Real.log a - Real.log (Real.Gamma ((n : ℝ) + 1 + u))) := by
    filter_upwards [(isOpen_lt continuous_const
      (continuous_const.add continuous_id)).mem_nhds hnv] with u (hu : 0 < (n : ℝ) + 1 + u)
    dsimp [besselKPhi]
    rw [Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos hu), mul_comm u,
      ← Real.rpow_def_of_pos ha]
  refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Pi.sub_apply, id_eq, besselKPhi]
  rw [Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos hnv), mul_comm v,
    ← Real.rpow_def_of_pos ha, one_mul, mul_comm]

private lemma abs_log_sub_digamma_mul_besselKPhi_div_le {a δ : ℝ} (ha : 0 < a) (hδ_pos : 0 < δ)
    (hδ : ∀ r : ℕ, ∀ w ∈ Icc (-1 / 2 : ℝ) (1 / 2), δ ≤ Real.Gamma ((r : ℝ) + 1 + w))
    (m k n q : ℕ) (hnm : n ≤ m + k) (hkq : k ≤ q) {w : ℝ} (hw : w ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    |((Real.log a - Real.digamma ((n : ℝ) + 1 + w)) * besselKPhi a n w) / (q.factorial : ℝ)| ≤
      (|Real.log a| + (m : ℝ) + 3) * ((k : ℝ) + 1) *
        (max (a ^ (-1 / 2 : ℝ)) (a ^ (1 / 2 : ℝ)) / δ) / (k.factorial : ℝ) := by
  let M_a : ℝ := max (a ^ (-1 / 2 : ℝ)) (a ^ (1 / 2 : ℝ))
  have hMa_pos : 0 ≤ M_a := le_trans (Real.rpow_nonneg ha.le _) (le_max_left _ _)
  have ha_w : a ^ w ≤ M_a := by
    rcases le_or_gt 1 a with ha1 | ha1
    · exact le_trans (Real.rpow_le_rpow_of_exponent_le ha1 hw.2) (le_max_right _ _)
    · exact le_trans (Real.rpow_le_rpow_of_exponent_ge ha ha1.le hw.1) (le_max_left _ _)
  have hphi : |besselKPhi a n w| ≤ M_a / δ := by
    dsimp [besselKPhi]
    have hg := hδ n w hw
    rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos ha _) (lt_of_lt_of_le hδ_pos hg))]
    exact div_le_div₀ hMa_pos ha_w hδ_pos hg
  have hnmR : (n : ℝ) ≤ (m : ℝ) + (k : ℝ) := by exact_mod_cast hnm
  have hdig : |Real.log a - Real.digamma ((n : ℝ) + 1 + w)| ≤
      (|Real.log a| + (m : ℝ) + 3) * ((k : ℝ) + 1) := by
    have hd := abs_digamma_add_le n hw
    have hsub := abs_sub (Real.log a) (Real.digamma ((n : ℝ) + 1 + w))
    nlinarith [abs_nonneg (Real.log a), Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  have hfac : (k.factorial : ℝ) ≤ (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hkq
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < q.factorial)]
  exact div_le_div₀ (by positivity)
    (mul_le_mul hdig hphi (abs_nonneg _) (by positivity)) (by positivity) hfac

private lemma tendsto_tsum_besselKTailDiff_div (m : ℕ) {a : ℝ} (ha : 0 < a) {ε : ℕ → ℝ}
    (hε_pos : ∀ j : ℕ, 0 < ε j) (hε_le : ∀ j : ℕ, ε j ≤ 1 / 2)
    (hε_tend : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j : ℕ ↦ ∑' k : ℕ, besselKTailDiff a m k (ε j) / ε j) atTop
      (𝓝 (∑' k : ℕ, a ^ (2 * k + m) *
        ((-2 * Real.log a + Real.digamma (k + 1) + Real.digamma (m + k + 1)) /
          ((k.factorial : ℝ) * ((m + k).factorial : ℝ))))) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_gamma_lower_bound
  let M_a : ℝ := max (a ^ (-1 / 2 : ℝ)) (a ^ (1 / 2 : ℝ))
  have hMa_pos : 0 ≤ M_a := le_trans (Real.rpow_nonneg ha.le _) (le_max_left _ _)
  let B : ℕ → ℝ := fun k ↦
    (2 * M_a / δ) * (|Real.log a| + (m : ℝ) + 3) * a ^ m *
      (((k : ℝ) + 1) * (a ^ 2) ^ k / (k.factorial : ℝ))
  have hB_sum : Summable B := by
    have hlin : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * (a ^ 2) ^ k / (k.factorial : ℝ)) :=
      ((Real.summable_pow_div_factorial (2 * a ^ 2)).mul_left 2).of_nonneg_of_le
        (fun _ ↦ by positivity) fun k ↦ by
        have hk2 : (k : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ k := by
          have hkp : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
            exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
          linarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2)]
        calc ((k : ℝ) + 1) * (a ^ 2) ^ k / (k.factorial : ℝ)
            ≤ (2 * (2 : ℝ) ^ k) * (a ^ 2) ^ k / (k.factorial : ℝ) := by gcongr
          _ = 2 * ((2 * a ^ 2) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
    simpa only [B, mul_assoc] using
      hlin.mul_left ((2 * M_a / δ) * (|Real.log a| + (m : ℝ) + 3) * a ^ m)
  have hh_deriv : ∀ k : ℕ, ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (besselKTailDiff a m k)
        (a ^ (2 * k + m) *
          (-((Real.log a - Real.digamma ((k : ℝ) + 1 + -v)) * besselKPhi a k (-v)) /
              ((m + k).factorial : ℝ) -
            ((Real.log a - Real.digamma (((m + k : ℕ) : ℝ) + 1 + v)) * besselKPhi a (m + k) v) /
              (k.factorial : ℝ))) v := fun k v hv ↦ by
    have hnv : -v ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hd1 := ((hasDerivAt_besselKPhi ha k hnv).comp v (hasDerivAt_id v).neg).div_const
      ((m + k).factorial : ℝ)
    have hd2 := (hasDerivAt_besselKPhi ha (m + k) hv).div_const (k.factorial : ℝ)
    exact ((hd1.sub hd2).const_mul (a ^ (2 * k + m))).congr_deriv (by ring)
  have hh_zero : ∀ k : ℕ, besselKTailDiff a m k 0 = 0 := fun k ↦ by
    simp only [besselKTailDiff, besselKPhi, neg_zero, Real.rpow_zero, add_zero,
      Real.Gamma_nat_eq_factorial]; ring
  have heps_nhds : Tendsto ε atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_tend
      (Filter.Eventually.of_forall fun j ↦ (hε_pos j).ne')
  refine tendsto_tsum_of_dominated_convergence hB_sum (fun k ↦ ?_)
    (Filter.Eventually.of_forall fun j k ↦ ?_)
  · have hd0 := hh_deriv k 0 ⟨by norm_num, by norm_num⟩
    have hd0_val : a ^ (2 * k + m) *
        (-((Real.log a - Real.digamma ((k : ℝ) + 1 + -(0 : ℝ))) * besselKPhi a k (-0)) /
            ((m + k).factorial : ℝ) -
          ((Real.log a - Real.digamma (((m + k : ℕ) : ℝ) + 1 + 0)) * besselKPhi a (m + k) 0) /
            (k.factorial : ℝ)) =
        a ^ (2 * k + m) *
          ((-2 * Real.log a + Real.digamma (k + 1) + Real.digamma (m + k + 1)) /
            ((k.factorial : ℝ) * ((m + k).factorial : ℝ))) := by
      simp only [besselKPhi, add_zero, neg_zero, Real.rpow_zero, Real.Gamma_nat_eq_factorial]
      push_cast
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfmk : ((m + k).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
      field_simp [hfk, hfmk]; ring
    rw [← hd0_val]
    exact (hd0.tendsto_slope_zero.comp heps_nhds).congr fun j ↦ by
      simp [hh_zero k, smul_eq_mul, inv_mul_eq_div]
  · have hmv : ‖besselKTailDiff a m k (ε j) - besselKTailDiff a m k 0‖ ≤ B k * ‖ε j - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun v hv ↦ (hh_deriv k v hv).hasDerivWithinAt)
        (fun v hv ↦ by
          have hnv : -v ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
          have ht1 := abs_log_sub_digamma_mul_besselKPhi_div_le ha hδ_pos hδ m k k (m + k)
            (Nat.le_add_left k m) (Nat.le_add_left k m) hnv
          have ht2 := abs_log_sub_digamma_mul_besselKPhi_div_le ha hδ_pos hδ m k (m + k) k
            le_rfl le_rfl hv
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ha (2 * k + m))]
          have hcomb : |-((Real.log a - Real.digamma ((k : ℝ) + 1 + -v)) * besselKPhi a k (-v)) /
                ((m + k).factorial : ℝ) -
              ((Real.log a - Real.digamma (((m + k : ℕ) : ℝ) + 1 + v)) * besselKPhi a (m + k) v) /
                (k.factorial : ℝ)| ≤
              2 * ((|Real.log a| + (m : ℝ) + 3) * ((k : ℝ) + 1) * (M_a / δ) /
                (k.factorial : ℝ)) := by
            rw [show -((Real.log a - Real.digamma ((k : ℝ) + 1 + -v)) * besselKPhi a k (-v)) /
                  ((m + k).factorial : ℝ) -
                ((Real.log a - Real.digamma (((m + k : ℕ) : ℝ) + 1 + v)) *
                  besselKPhi a (m + k) v) / (k.factorial : ℝ) =
                -(((Real.log a - Real.digamma ((k : ℝ) + 1 + -v)) * besselKPhi a k (-v)) /
                    ((m + k).factorial : ℝ) +
                  ((Real.log a - Real.digamma (((m + k : ℕ) : ℝ) + 1 + v)) *
                    besselKPhi a (m + k) v) / (k.factorial : ℝ)) by ring, abs_neg]
            exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp [M_a]; ring))
          calc a ^ (2 * k + m) * _
              ≤ a ^ (2 * k + m) * (2 * ((|Real.log a| + (m : ℝ) + 3) * ((k : ℝ) + 1) *
                  (M_a / δ) / (k.factorial : ℝ))) :=
                mul_le_mul_of_nonneg_left hcomb (by positivity)
            _ = B k := by dsimp [B]; rw [pow_add, pow_mul]; ring)
        (convex_Icc (-1 / 2 : ℝ) (1 / 2)) ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hε_pos j], hε_le j⟩
    rw [hh_zero k, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (hε_pos j)] at hmv
    rwa [Real.norm_eq_abs, abs_div, abs_of_pos (hε_pos j), div_le_iff₀ (hε_pos j)]

private lemma real_hasSum_besselI_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ ↦
      (x / 2) ^ (2 * (j : ℝ) + ν) / ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1)))
      (Real.besselI ν x) := by
  have hx2 : 0 ≤ x / 2 := by positivity
  have hc := (hasSum_besselI (ν : ℂ) (x : ℂ)).map reCLM reCLM.continuous
  rw [reCLM_apply, besselI_ofReal_re] at hc
  refine hc.congr_fun fun j ↦ ?_
  simp only [Function.comp_apply, reCLM_apply]
  rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
    show 2 * (j : ℂ) + (ν : ℂ) = ((2 * (j : ℝ) + ν : ℝ) : ℂ) by push_cast; ring,
    show (j : ℂ) + (ν : ℂ) + 1 = (((j : ℝ) + ν + 1 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hx2, Gamma_ofReal, ← ofReal_natCast, ← ofReal_mul, ← ofReal_div, ofReal_re]

private lemma finite_term_eq_of_eps (m : ℕ) {k : ℕ} (hk : k < m) (x : ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Real.pi / (2 * Real.sin (Real.pi * ((m : ℝ) + ε))) *
        ((x / 2) ^ (2 * (k : ℝ) - ((m : ℝ) + ε)) /
          ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) - ((m : ℝ) + ε) + 1))) =
      (1 / 2 : ℝ) * (-1 : ℝ) ^ k *
        (Real.Gamma (((m - k : ℕ) : ℝ) + ε) / (k.factorial : ℝ)) *
        (x / 2) ^ (2 * (k : ℝ) - (m : ℝ) - ε) := by
  have hsin_pos : 0 < Real.sin (Real.pi * ε) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hε0) (by nlinarith [Real.pi_pos])
  have hsin_m : Real.sin (Real.pi * ((m : ℝ) + ε)) = (-1 : ℝ) ^ m * Real.sin (Real.pi * ε) := by
    rw [mul_add, add_comm, mul_comm Real.pi (m : ℝ), Real.sin_add_nat_mul_pi]
  set s : ℝ := (k : ℝ) - ((m : ℝ) + ε) + 1
  have h1s : 1 - s = ((m - k : ℕ) : ℝ) + ε := by dsimp [s]; rw [Nat.cast_sub hk.le]; ring
  have hsin_s : Real.sin (Real.pi * s) = (-1 : ℝ) ^ (m - k) * Real.sin (Real.pi * ε) := by
    have hmk : ((m - 1 - k : ℕ) : ℝ) = (m : ℝ) - 1 - (k : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [show Real.pi * s = -((m - 1 - k : ℕ) * Real.pi + Real.pi * ε) by
        dsimp [s]; rw [hmk]; ring,
      Real.sin_neg, add_comm, Real.sin_add_nat_mul_pi,
      show m - k = (m - 1 - k) + 1 by omega, pow_succ]
    ring
  have hrefl := Real.Gamma_mul_Gamma_one_sub s
  rw [h1s, hsin_s] at hrefl
  have hsin_s_ne : (-1 : ℝ) ^ (m - k) * Real.sin (Real.pi * ε) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) hsin_pos.ne'
  have hgam_inv : (Real.Gamma s)⁻¹ =
      (-1 : ℝ) ^ (m - k) * Real.sin (Real.pi * ε) *
        Real.Gamma (((m - k : ℕ) : ℝ) + ε) / Real.pi := by
    have hrefl' : Real.Gamma s * Real.Gamma (((m - k : ℕ) : ℝ) + ε) *
        ((-1 : ℝ) ^ (m - k) * Real.sin (Real.pi * ε)) = Real.pi := by
      rw [hrefl]; exact div_mul_cancel₀ _ hsin_s_ne
    exact inv_eq_of_mul_eq_one_right (by field_simp [Real.pi_ne_zero]; linear_combination hrefl')
  have hsign : ((-1 : ℝ) ^ m)⁻¹ * (-1 : ℝ) ^ (m - k) = (-1 : ℝ) ^ k := by
    have hm_eq : (-1 : ℝ) ^ m = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk.le]
    have hk_inv : ((-1 : ℝ) ^ k)⁻¹ = (-1 : ℝ) ^ k := by rw [← inv_pow, inv_neg, inv_one]
    rw [hm_eq, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one, hk_inv]
  rw [hsin_m, show 2 * (k : ℝ) - ((m : ℝ) + ε) = 2 * (k : ℝ) - (m : ℝ) - ε by ring,
    show (x / 2) ^ (2 * (k : ℝ) - (m : ℝ) - ε) / ((k.factorial : ℝ) * Real.Gamma s) =
      (x / 2) ^ (2 * (k : ℝ) - (m : ℝ) - ε) / (k.factorial : ℝ) * (Real.Gamma s)⁻¹ by ring,
    hgam_inv]
  calc Real.pi / (2 * ((-1 : ℝ) ^ m * Real.sin (Real.pi * ε))) *
        ((x / 2) ^ (2 * (k : ℝ) - (m : ℝ) - ε) / (k.factorial : ℝ) *
          ((-1 : ℝ) ^ (m - k) * Real.sin (Real.pi * ε) *
            Real.Gamma (((m - k : ℕ) : ℝ) + ε) / Real.pi))
      = (1 / 2 : ℝ) * (((-1 : ℝ) ^ m)⁻¹ * (-1 : ℝ) ^ (m - k)) *
          (Real.Gamma (((m - k : ℕ) : ℝ) + ε) / (k.factorial : ℝ)) *
          (x / 2) ^ (2 * (k : ℝ) - (m : ℝ) - ε) *
          ((Real.pi * Real.sin (Real.pi * ε)) / (Real.pi * Real.sin (Real.pi * ε))) := by ring
    _ = (1 / 2 : ℝ) * (-1 : ℝ) ^ k *
          (Real.Gamma (((m - k : ℕ) : ℝ) + ε) / (k.factorial : ℝ)) *
          (x / 2) ^ (2 * (k : ℝ) - (m : ℝ) - ε) := by
          rw [hsign, div_self (mul_ne_zero Real.pi_ne_zero hsin_pos.ne'), mul_one]

private lemma real_besselK_add_eps_eq (m : ℕ) {x ε : ℝ} (hx : 0 < x)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Real.besselK ((m : ℝ) + ε) x =
      (∑ k ∈ Finset.range m,
        (1 / 2 : ℝ) * (-1 : ℝ) ^ k *
          (Real.Gamma (((m - k : ℕ) : ℝ) + ε) / (k.factorial : ℝ)) *
          (x / 2) ^ (2 * (k : ℝ) - (m : ℝ) - ε)) +
      (-1 : ℝ) ^ m / 2 * (Real.pi * ε / Real.sin (Real.pi * ε)) *
        ∑' k : ℕ, besselKTailDiff (x / 2) m k ε / ε := by
  have ha : 0 < x / 2 := half_pos hx
  have hsin_pos : 0 < Real.sin (Real.pi * ε) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hε0) (by nlinarith [Real.pi_pos])
  have hsin_m : Real.sin (Real.pi * ((m : ℝ) + ε)) = (-1 : ℝ) ^ m * Real.sin (Real.pi * ε) := by
    rw [mul_add, add_comm, mul_comm Real.pi (m : ℝ), Real.sin_add_nat_mul_pi]
  have hsin_ne : Real.sin (Real.pi * ((m : ℝ) + ε)) ≠ 0 :=
    hsin_m ▸ mul_ne_zero (pow_ne_zero _ (by norm_num)) hsin_pos.ne'
  rw [Real.besselK_eq_pi_div_two_mul_sin hsin_ne hx]
  have hs_diff := ((hasSum_nat_add_iff' m).mpr
    (real_hasSum_besselI_pos (-((m : ℝ) + ε)) hx)).sub
    (real_hasSum_besselI_pos ((m : ℝ) + ε) hx)
  have htail_congr : (fun k : ℕ ↦
      (x / 2) ^ (2 * ((k + m : ℕ) : ℝ) + -((m : ℝ) + ε)) /
          (((k + m).factorial : ℝ) * Real.Gamma (((k + m : ℕ) : ℝ) + -((m : ℝ) + ε) + 1)) -
        (x / 2) ^ (2 * (k : ℝ) + ((m : ℝ) + ε)) /
          ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ((m : ℝ) + ε) + 1))) =
      fun k : ℕ ↦ besselKTailDiff (x / 2) m k ε := by
    ext k; dsimp [besselKTailDiff, besselKPhi]
    rw [show 2 * ((k + m : ℕ) : ℝ) + -((m : ℝ) + ε) =
        ((2 * k + m : ℕ) : ℝ) + -ε by push_cast; ring,
      show 2 * (k : ℝ) + ((m : ℝ) + ε) = ((2 * k + m : ℕ) : ℝ) + ε by push_cast; ring,
      Real.rpow_add ha, Real.rpow_add ha, Real.rpow_natCast, add_comm k m,
      show ((m + k : ℕ) : ℝ) + -((m : ℝ) + ε) + 1 = (k : ℝ) + 1 + -ε by push_cast; ring,
      show (k : ℝ) + ((m : ℝ) + ε) + 1 = ((m + k : ℕ) : ℝ) + 1 + ε by push_cast; ring]
    ring
  rw [htail_congr] at hs_diff
  have hIb : Real.besselI (-((m : ℝ) + ε)) x - Real.besselI ((m : ℝ) + ε) x =
      (∑ k ∈ Finset.range m,
        (x / 2) ^ (2 * (k : ℝ) + -((m : ℝ) + ε)) /
          ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + -((m : ℝ) + ε) + 1))) +
      ∑' k : ℕ, besselKTailDiff (x / 2) m k ε := by linarith [hs_diff.tsum_eq]
  rw [hIb, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k hk ↦ by
      simpa [sub_eq_add_neg] using finite_term_eq_of_eps m (Finset.mem_range.mp hk) x hε0 hε1
  · have hdiv : (∑' k : ℕ, besselKTailDiff (x / 2) m k ε) =
        ε * ∑' k : ℕ, besselKTailDiff (x / 2) m k ε / ε := by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by field_simp [hε0.ne']
    have hm1_inv : ((-1 : ℝ) ^ m)⁻¹ = (-1 : ℝ) ^ m := by rw [← inv_pow, inv_neg, inv_one]
    rw [hdiv, hsin_m]
    calc Real.pi / (2 * ((-1 : ℝ) ^ m * Real.sin (Real.pi * ε))) *
          (ε * ∑' k : ℕ, besselKTailDiff (x / 2) m k ε / ε)
        = ((-1 : ℝ) ^ m)⁻¹ / 2 * (Real.pi * ε / Real.sin (Real.pi * ε)) *
            ∑' k : ℕ, besselKTailDiff (x / 2) m k ε / ε := by ring
      _ = (-1 : ℝ) ^ m / 2 * (Real.pi * ε / Real.sin (Real.pi * ε)) *
            ∑' k : ℕ, besselKTailDiff (x / 2) m k ε / ε := by rw [hm1_inv]

private lemma tendsto_finset_range_sum (m : ℕ) {f : ℕ → ℕ → ℝ} {l : ℕ → ℝ}
    (hf : ∀ k < m, Tendsto (f k) atTop (𝓝 (l k))) :
    Tendsto (fun j : ℕ ↦ ∑ k ∈ Finset.range m, f k j) atTop (𝓝 (∑ k ∈ Finset.range m, l k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf m (Nat.lt_succ_self m))

private lemma real_besselK_nat_eq_series (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.besselK (m : ℝ) x =
      (1 / 2 : ℝ) * (x / 2) ^ (-(m : ℝ)) *
          ∑ k ∈ Finset.range m,
            ((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ) * (-(x / 2) ^ 2) ^ k +
        (-1 : ℝ) ^ (m + 1) * Real.log (x / 2) * Real.besselI (m : ℝ) x +
        (-1 : ℝ) ^ m * (1 / 2 : ℝ) * (x / 2) ^ m *
          ∑' k : ℕ, (Real.digamma (k + 1) + Real.digamma (m + k + 1)) *
            ((x / 2) ^ 2) ^ k / ((k.factorial : ℝ) * ((m + k).factorial : ℝ)) := by
  set a : ℝ := x / 2
  have ha : 0 < a := half_pos hx
  let ε : ℕ → ℝ := fun j ↦ (2 : ℝ)⁻¹ * (1 / ((j : ℝ) + 1))
  have hε_pos : ∀ j : ℕ, 0 < ε j := fun j ↦ by dsimp [ε]; positivity
  have hε_le : ∀ j : ℕ, ε j ≤ 1 / 2 := fun j ↦ by
    dsimp [ε]
    linarith [div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j] : 1 ≤ (j : ℝ) + 1)
      (by positivity)]
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2⁻¹ : ℝ)
  have hLHS : Tendsto (fun j : ℕ ↦ Real.besselK ((m : ℝ) + ε j) x) atTop
      (𝓝 (Real.besselK (m : ℝ) x)) :=
    ((Real.differentiable_besselK_order hx).continuous.tendsto (m : ℝ)).comp
      (by simpa using tendsto_const_nhds.add hε_tend)
  have hsin_tend : Tendsto (fun j : ℕ ↦ Real.pi * ε j / Real.sin (Real.pi * ε j)) atTop
      (𝓝 1) := by
    have hd_sin : HasDerivAt (fun u : ℝ ↦ Real.sin (Real.pi * u)) Real.pi 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).sin
    have heps_nhds : Tendsto ε atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_tend
        (Filter.Eventually.of_forall fun j ↦ (hε_pos j).ne')
    have hinv :=
      ((hd_sin.tendsto_slope_zero.comp heps_nhds).inv₀ Real.pi_ne_zero).const_mul Real.pi
    rw [mul_inv_cancel₀ Real.pi_ne_zero] at hinv
    refine hinv.congr fun j ↦ ?_
    simp only [Function.comp_apply, zero_add, sub_zero, Real.sin_zero, mul_zero, smul_eq_mul,
      mul_inv, inv_inv]; ring
  have hfin_tend : Tendsto
      (fun j : ℕ ↦ ∑ k ∈ Finset.range m,
        (1 / 2 : ℝ) * (-1 : ℝ) ^ k *
          (Real.Gamma (((m - k : ℕ) : ℝ) + ε j) / (k.factorial : ℝ)) *
          a ^ (2 * (k : ℝ) - (m : ℝ) - ε j)) atTop
      (𝓝 (∑ k ∈ Finset.range m,
        (1 / 2 : ℝ) * (-1 : ℝ) ^ k *
          (((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) *
          a ^ (2 * (k : ℝ) - (m : ℝ)))) := by
    refine tendsto_finset_range_sum m fun k hk_lt ↦ ?_
    have hgam_cont : ContinuousAt (fun u : ℝ ↦ Real.Gamma (((m - k : ℕ) : ℝ) + u)) 0 :=
      (Real.differentiableAt_Gamma fun q ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) q,
          (show (0 : ℝ) < ((m - k : ℕ) : ℝ) by exact_mod_cast Nat.sub_pos_of_lt hk_lt)]
        ).continuousAt.comp (continuous_const.add continuous_id).continuousAt
    have hgam_eq : Real.Gamma ((m - k : ℕ) : ℝ) = ((m - 1 - k).factorial : ℝ) := by
      rw [show (m - k : ℕ) = (m - 1 - k) + 1 by omega, Nat.cast_add, Nat.cast_one,
        Real.Gamma_nat_eq_factorial]
    have hrpow_cont : ContinuousAt (fun u : ℝ ↦ a ^ (2 * (k : ℝ) - (m : ℝ) - u)) 0 :=
      ContinuousAt.rpow continuousAt_const (continuousAt_const.sub continuousAt_id)
        (Or.inl ha.ne')
    have ht := (((hgam_cont.tendsto.comp hε_tend).div_const (k.factorial : ℝ)).const_mul
      ((1 / 2 : ℝ) * (-1 : ℝ) ^ k)).mul (hrpow_cont.tendsto.comp hε_tend)
    simpa [hgam_eq, sub_zero] using ht
  have hRHS_tend := hfin_tend.add
    (((tendsto_const_nhds (x := (-1 : ℝ) ^ m / 2)).mul hsin_tend).mul
      (tendsto_tsum_besselKTailDiff_div m ha hε_pos hε_le hε_tend))
  have hlim := tendsto_nhds_unique hLHS
    (hRHS_tend.congr fun j ↦ (real_besselK_add_eps_eq m hx (hε_pos j) (hε_le j)).symm)
  rw [hlim, mul_one]
  have hfin_rw : (∑ k ∈ Finset.range m,
      (1 / 2 : ℝ) * (-1 : ℝ) ^ k *
        (((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) * a ^ (2 * (k : ℝ) - (m : ℝ))) =
      (1 / 2 : ℝ) * a ^ (-(m : ℝ)) *
        ∑ k ∈ Finset.range m,
          ((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ) * (-(a ^ 2)) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * (k : ℝ) - (m : ℝ) = -(m : ℝ) + ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add ha, Real.rpow_natCast, pow_mul, neg_eq_neg_one_mul (a ^ 2), mul_pow]; ring
  have hI_sum : HasSum (fun k : ℕ ↦ a ^ (2 * k + m) /
      ((k.factorial : ℝ) * ((m + k).factorial : ℝ))) (Real.besselI (m : ℝ) x) :=
    (real_hasSum_besselI_pos (m : ℝ) hx).congr_fun fun k ↦ by
      dsimp [a]
      rw [show 2 * (k : ℝ) + (m : ℝ) = ((2 * k + m : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, show (k : ℝ) + (m : ℝ) + 1 = ((m + k : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
  have hdig_sum : Summable (fun k : ℕ ↦
      (Real.digamma (k + 1) + Real.digamma (m + k + 1)) * (a ^ 2) ^ k /
        ((k.factorial : ℝ) * ((m + k).factorial : ℝ))) :=
    ((summable_besselKDigammaCoeff_mul_pow m (a ^ 2 : ℂ)).map reCLM reCLM.continuous).congr
      fun k ↦ by simp only [Function.comp_def, reCLM_apply, besselKDigammaCoeff]; norm_cast; ring
  have htsum_split : (∑' k : ℕ, a ^ (2 * k + m) *
      ((-2 * Real.log a + Real.digamma (k + 1) + Real.digamma (m + k + 1)) /
        ((k.factorial : ℝ) * ((m + k).factorial : ℝ)))) =
      (-2 * Real.log a) * Real.besselI (m : ℝ) x +
        a ^ m * ∑' k : ℕ, (Real.digamma (k + 1) + Real.digamma (m + k + 1)) * (a ^ 2) ^ k /
          ((k.factorial : ℝ) * ((m + k).factorial : ℝ)) :=
    (tsum_congr fun k ↦ by rw [pow_add, pow_mul]; ring).trans
      ((hI_sum.mul_left (-2 * Real.log a)).add (hdig_sum.hasSum.mul_left (a ^ m))).tsum_eq
  rw [hfin_rw, htsum_split, pow_succ]; dsimp [a]; ring

/-- Along the positive real ray `0 < x`, `besselKUniv n (Real.log x)` equals
`Real.besselK n x`. -/
theorem besselKUniv_ofReal_log (n : ℤ) {x : ℝ} (hx : 0 < x) :
    besselKUniv n (Real.log x : ℂ) = (Real.besselK (n : ℝ) x : ℂ) := by
  set m : ℕ := n.natAbs
  have hm_bK : Real.besselK (n : ℝ) x = Real.besselK (m : ℝ) x := by
    rcases Int.natAbs_eq n with h | h
    · rw [h]; simp [m]
    · rw [h, Int.cast_neg, Real.besselK_neg_left]; simp [m]
  rw [← besselKUniv_natAbs n, hm_bK, besselKUniv_natCast, real_besselK_nat_eq_series m hx]
  have hexp_log : exp (Real.log x : ℂ) = (x : ℂ) := by rw [← ofReal_exp, Real.exp_log hx]
  have hexp_2log : exp (2 * (Real.log x : ℂ)) / 4 = (((x / 2) ^ 2 : ℝ) : ℂ) := by
    rw [show 2 * (Real.log x : ℂ) = (Real.log x : ℂ) + (Real.log x : ℂ) by ring,
      exp_add, hexp_log]; push_cast; ring
  have hexp_2log_neg : -exp (2 * (Real.log x : ℂ)) / 4 = -(((x / 2) ^ 2 : ℝ) : ℂ) := by
    rw [neg_div, hexp_2log]
  have hexp_pos_m : exp ((m : ℂ) * (Real.log x : ℂ)) / (2 : ℂ) ^ m = (((x / 2) ^ m : ℝ) : ℂ) := by
    rw [← Int.cast_natCast (R := ℂ) m, exp_intCast_mul, hexp_log, zpow_natCast]
    push_cast; rw [div_pow]
  have hexp_neg_m : exp (-(m : ℂ) * (Real.log x : ℂ)) * (2 : ℂ) ^ m =
      (((x / 2) ^ (-(m : ℝ)) : ℝ) : ℂ) := by
    have hx2 : 0 < x / 2 := half_pos hx
    rw [Real.rpow_neg hx2.le, Real.rpow_natCast, ← Int.cast_natCast (R := ℂ) m, ← Int.cast_neg,
      exp_intCast_mul, hexp_log, zpow_neg, zpow_natCast]; push_cast; rw [div_pow]
    field_simp [ofReal_ne_zero.mpr hx.ne']
  have hlog_sub : (Real.log x : ℂ) - (Real.log 2 : ℂ) = (Real.log (x / 2) : ℂ) := by
    rw [Real.log_div hx.ne' two_ne_zero, ofReal_sub]
  have hbI : besselI (m : ℂ) (x : ℂ) = (Real.besselI (m : ℝ) x : ℂ) :=
    (Real.ofReal_besselI_of_pos (m : ℝ) hx).symm
  have htsum_cast : (∑' k : ℕ,
      ((Real.digamma (k + 1) + Real.digamma (m + k + 1) : ℝ) : ℂ) *
        ((((x / 2) ^ 2 : ℝ) : ℂ)) ^ k / ((k.factorial : ℂ) * ((m + k).factorial : ℂ))) =
      ((∑' k : ℕ, (Real.digamma (k + 1) + Real.digamma (m + k + 1)) *
        ((x / 2) ^ 2) ^ k / ((k.factorial : ℝ) * ((m + k).factorial : ℝ)) : ℝ) : ℂ) := by
    rw [ofReal_tsum]; exact tsum_congr fun k ↦ by push_cast; rfl
  change (1 / 2 : ℂ) * exp (-(m : ℂ) * (Real.log x : ℂ)) * (2 : ℂ) ^ m *
        ∑ k ∈ Finset.range m,
          ((m - 1 - k).factorial : ℂ) / (k.factorial : ℂ) *
            (-exp (2 * (Real.log x : ℂ)) / 4) ^ k +
      (-1 : ℂ) ^ (m + 1) * ((Real.log x : ℂ) - (Real.log 2 : ℂ)) *
        besselI (m : ℂ) (exp (Real.log x : ℂ)) +
      (-1 : ℂ) ^ m * (1 / 2 : ℂ) * exp ((m : ℂ) * (Real.log x : ℂ)) / (2 : ℂ) ^ m * _ = _
  rw [hexp_2log_neg, hexp_2log, hexp_log, hlog_sub, hbI, htsum_cast,
    show (-1 : ℂ) ^ m * (1 / 2 : ℂ) * exp ((m : ℂ) * (Real.log x : ℂ)) / (2 : ℂ) ^ m =
      (-1 : ℂ) ^ m * (1 / 2 : ℂ) * (exp ((m : ℂ) * (Real.log x : ℂ)) / (2 : ℂ) ^ m) by ring,
    hexp_pos_m,
    show (1 / 2 : ℂ) * exp (-(m : ℂ) * (Real.log x : ℂ)) * (2 : ℂ) ^ m =
      (1 / 2 : ℂ) * (exp (-(m : ℂ) * (Real.log x : ℂ)) * (2 : ℂ) ^ m) by ring,
    hexp_neg_m]
  push_cast; rfl

/-- For every real `x : ℝ`, `besselKUniv n x = Real.besselK n (Real.exp x)`. -/
theorem besselKUniv_ofReal (n : ℤ) (x : ℝ) :
    besselKUniv n (x : ℂ) = (Real.besselK (n : ℝ) (Real.exp x) : ℂ) := by
  simpa [Real.log_exp] using besselKUniv_ofReal_log n (Real.exp_pos x)

/-- **Agreement with `Complex.besselK` on the open right half-plane**: for every `n : ℤ` and
`z : ℂ` with `0 < z.re`, `besselKUniv n (Complex.log z) = besselK n z`. -/
theorem besselKUniv_log_eq_besselK (n : ℤ) {z : ℂ} (hz : 0 < z.re) :
    besselKUniv n (log z) = besselK (n : ℝ) z := by
  have hU_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ besselKUniv n (log w)) {w : ℂ | 0 < w.re} :=
    fun w hw ↦ (analyticAt_besselKUniv n (log w)).comp
      (_root_.analyticAt_clog (mem_slitPlane_iff.mpr (Or.inl hw)))
  have hre : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun k : ℕ ↦ ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto 1).comp hre) (Filter.Eventually.of_forall fun k heq ↦ by
        have hre_eq := congrArg Complex.re heq; simp only [ofReal_re, one_re] at hre_eq
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
  refine hU_an.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_besselK (n : ℝ))
    (convex_halfSpace_re_gt 0).isPreconnected (by simp)
    (htend.frequently (Filter.Frequently.of_forall fun k ↦ ?_)) hz
  have hx : (0 : ℝ) < 1 + 1 / ((k : ℝ) + 1) := by positivity
  rw [← ofReal_log hx.le, besselKUniv_ofReal_log n hx, besselK_ofReal]

/-- On the principal strip `|w.im| < π / 2`, `Complex.besselK n (exp w) = besselKUniv n w`. -/
theorem besselK_exp_eq_besselKUniv (n : ℤ) {w : ℂ} (hw : |w.im| < Real.pi / 2) :
    besselK (n : ℝ) (exp w) = besselKUniv n w := by
  have him := abs_lt.mp hw
  have hre : 0 < (exp w).re :=
    exp_re w ▸ mul_pos (Real.exp_pos w.re) (Real.cos_pos_of_mem_Ioo ⟨him.1, him.2⟩)
  rw [← besselKUniv_log_eq_besselK n hre,
    log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-! ### Derivative recurrences, universal-cover ODE, and Wronskian -/

private lemma eq_of_eqOn_strip {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (hg : AnalyticOnNhd ℂ g univ) (hfg : ∀ w : ℂ, |w.im| < Real.pi / 2 → f w = g w) (w : ℂ) :
    f w = g w := by
  have hopen : IsOpen {u : ℂ | |u.im| < Real.pi / 2} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have hev : f =ᶠ[𝓝 0] g := by
    filter_upwards [hopen.mem_nhds (by simp [div_pos Real.pi_pos two_pos])] with u hu
      using hfg u hu
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (mem_univ 0) hev
    (mem_univ w)

/-- Symmetric universal-cover derivative formula
`deriv (besselKUniv n) w = -exp w * (besselKUniv (n - 1) w + besselKUniv (n + 1) w) / 2`. -/
theorem deriv_besselKUniv_eq_neg_add_div (n : ℤ) (w : ℂ) :
    deriv (besselKUniv n) w =
      -exp w * (besselKUniv (n - 1) w + besselKUniv (n + 1) w) / 2 := by
  refine eq_of_eqOn_strip
    (g := fun u ↦ -exp u * (besselKUniv (n - 1) u + besselKUniv (n + 1) u) / 2)
    (fun u _ ↦ (analyticAt_besselKUniv n u).deriv) (fun u _ ↦ by fun_prop) (fun u hu ↦ ?_) w
  have him := abs_lt.mp hu
  have hre : 0 < (exp u).re :=
    exp_re u ▸ mul_pos (Real.exp_pos u.re) (Real.cos_pos_of_mem_Ioo ⟨him.1, him.2⟩)
  have hev : besselKUniv n =ᶠ[𝓝 u] besselK (n : ℝ) ∘ exp := by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_im)
      continuous_const).mem_nhds hu] with v hv using (besselK_exp_eq_besselKUniv n hv).symm
  have hd := ((hasDerivAt_besselK (n : ℝ) hre).comp u (hasDerivAt_exp u)).congr_of_eventuallyEq
    hev
  rw [hd.deriv, show (n : ℝ) - 1 = ((n - 1 : ℤ) : ℝ) by push_cast; ring,
    show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; ring,
    besselK_exp_eq_besselKUniv (n - 1) hu, besselK_exp_eq_besselKUniv (n + 1) hu]; ring

/-- `HasDerivAt` form of the symmetric derivative identity for `Complex.besselKUniv`. -/
theorem hasDerivAt_besselKUniv_eq_neg_add_div (n : ℤ) (w : ℂ) :
    HasDerivAt (besselKUniv n)
      (-exp w * (besselKUniv (n - 1) w + besselKUniv (n + 1) w) / 2) w :=
  (differentiableAt_besselKUniv n w).hasDerivAt.congr_deriv (deriv_besselKUniv_eq_neg_add_div n w)

/-- Contiguous recurrence on the universal cover:
`exp w * (besselKUniv (n + 1) w - besselKUniv (n - 1) w) = 2 * n * besselKUniv n w`. -/
theorem exp_mul_besselKUniv_add_one_sub (n : ℤ) (w : ℂ) :
    exp w * (besselKUniv (n + 1) w - besselKUniv (n - 1) w) = 2 * (n : ℂ) * besselKUniv n w := by
  have hf_an : AnalyticOnNhd ℂ
      (fun u : ℂ ↦ exp u * (besselKUniv (n + 1) u - besselKUniv (n - 1) u)) univ :=
    fun u _ ↦ by fun_prop
  have hg_an : AnalyticOnNhd ℂ (fun u : ℂ ↦ 2 * (n : ℂ) * besselKUniv n u) univ :=
    fun u _ ↦ by fun_prop
  refine eq_of_eqOn_strip hf_an hg_an (fun u hu ↦ ?_) w
  have him := abs_lt.mp hu
  have hre : 0 < (exp u).re :=
    exp_re u ▸ mul_pos (Real.exp_pos u.re) (Real.cos_pos_of_mem_Ioo ⟨him.1, him.2⟩)
  have hrec := besselK_add_one_sub_besselK_sub_one (n : ℝ) hre
  rw [show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; ring,
    show (n : ℝ) - 1 = ((n - 1 : ℤ) : ℝ) by push_cast; ring,
    besselK_exp_eq_besselKUniv (n + 1) hu, besselK_exp_eq_besselKUniv (n - 1) hu,
    besselK_exp_eq_besselKUniv n hu, ofReal_intCast] at hrec
  field_simp [exp_ne_zero u] at hrec; linear_combination hrec

/-- Order-lowering universal-cover derivative identity:
`deriv (besselKUniv n) w = -exp w * besselKUniv (n - 1) w - n * besselKUniv n w`. -/
theorem deriv_besselKUniv (n : ℤ) (w : ℂ) :
    deriv (besselKUniv n) w = -exp w * besselKUniv (n - 1) w - (n : ℂ) * besselKUniv n w := by
  rw [deriv_besselKUniv_eq_neg_add_div n w]
  linear_combination -(exp_mul_besselKUniv_add_one_sub n w) / 2

/-- `HasDerivAt` form of the order-lowering derivative identity for `Complex.besselKUniv`. -/
theorem hasDerivAt_besselKUniv (n : ℤ) (w : ℂ) :
    HasDerivAt (besselKUniv n) (-exp w * besselKUniv (n - 1) w - (n : ℂ) * besselKUniv n w) w :=
  (differentiableAt_besselKUniv n w).hasDerivAt.congr_deriv (deriv_besselKUniv n w)

/-- Order-raising universal-cover derivative identity:
`deriv (besselKUniv n) w = n * besselKUniv n w - exp w * besselKUniv (n + 1) w`. -/
theorem deriv_besselKUniv_eq_sub (n : ℤ) (w : ℂ) :
    deriv (besselKUniv n) w = (n : ℂ) * besselKUniv n w - exp w * besselKUniv (n + 1) w := by
  rw [deriv_besselKUniv_eq_neg_add_div n w]
  linear_combination (exp_mul_besselKUniv_add_one_sub n w) / 2

/-- **Universal-cover modified Bessel differential equation**: for all `n : ℤ` and `w : ℂ`,
`deriv (deriv (besselKUniv n)) w = (exp (2 * w) + n^2) * besselKUniv n w`. -/
theorem deriv_deriv_besselKUniv (n : ℤ) (w : ℂ) :
    deriv (deriv (besselKUniv n)) w = (exp (2 * w) + (n : ℂ) ^ 2) * besselKUniv n w := by
  have hd_sub : HasDerivAt (besselKUniv (n - 1))
      (((n - 1 : ℤ) : ℂ) * besselKUniv (n - 1) w - exp w * besselKUniv n w) w := by
    simpa [sub_add_cancel] using (differentiableAt_besselKUniv (n - 1) w).hasDerivAt.congr_deriv
      (deriv_besselKUniv_eq_sub (n - 1) w)
  have hd2 : HasDerivAt (deriv (besselKUniv n))
      ((-exp w * besselKUniv (n - 1) w +
          -exp w * (((n - 1 : ℤ) : ℂ) * besselKUniv (n - 1) w - exp w * besselKUniv n w)) -
        (n : ℂ) * (-exp w * besselKUniv (n - 1) w - (n : ℂ) * besselKUniv n w)) w := by
    rw [funext (deriv_besselKUniv n)]
    exact ((hasDerivAt_exp w).neg.mul hd_sub).sub ((hasDerivAt_besselKUniv n w).const_mul (n : ℂ))
  rw [hd2.deriv, show exp (2 * w) = exp w * exp w by rw [two_mul, exp_add]]; push_cast; ring

/-- Universal-cover bilinear Wronskian identity:
`exp w * (I_n(exp w) * K_{n + 1}(exp w) + I_{n + 1}(exp w) * K_n(exp w)) = 1`. -/
theorem exp_mul_besselI_mul_besselKUniv_add (n : ℤ) (w : ℂ) :
    exp w * (besselI (n : ℂ) (exp w) * besselKUniv (n + 1) w +
      besselI ((n + 1 : ℤ) : ℂ) (exp w) * besselKUniv n w) = 1 := by
  have hf_an : AnalyticOnNhd ℂ
      (fun u : ℂ ↦ exp u * (besselI (n : ℂ) (exp u) * besselKUniv (n + 1) u +
        besselI ((n + 1 : ℤ) : ℂ) (exp u) * besselKUniv n u)) univ := fun u _ ↦ by
    have hb1 : AnalyticAt ℂ (fun v : ℂ ↦ besselI (n : ℂ) (exp v)) u :=
      (analyticAt_besselI_int n (exp u)).comp (by fun_prop)
    have hb2 : AnalyticAt ℂ (fun v : ℂ ↦ besselI ((n + 1 : ℤ) : ℂ) (exp v)) u :=
      (analyticAt_besselI_int (n + 1) (exp u)).comp (by fun_prop)
    fun_prop
  have htend : Tendsto (fun k : ℕ ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
      (Filter.Eventually.of_forall fun k heq ↦ by
        have hre_eq := congrArg Complex.re heq; simp only [ofReal_re, zero_re] at hre_eq
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
  refine hf_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const isPreconnected_univ
    (mem_univ 0) (htend.frequently (Filter.Frequently.of_forall fun k ↦ ?_)) (mem_univ w)
  set x : ℝ := 1 / ((k : ℝ) + 1)
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hwr := Real.besselI_mul_besselK_add_one_add (n : ℝ) hexp_pos
  rw [← ofReal_exp, besselKUniv_ofReal (n + 1) x, besselKUniv_ofReal n x,
    ← Real.ofReal_besselI_intCast n (Real.exp x),
    ← Real.ofReal_besselI_intCast (n + 1) (Real.exp x),
    show ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
  have hwr' : Real.exp x * (Real.besselI (n : ℝ) (Real.exp x) *
        Real.besselK ((n : ℝ) + 1) (Real.exp x) +
      Real.besselI ((n : ℝ) + 1) (Real.exp x) * Real.besselK (n : ℝ) (Real.exp x)) = 1 := by
    field_simp [hexp_pos.ne'] at hwr; linarith
  exact_mod_cast hwr'

/-! ### Monodromy and sheet-shift formulas across the branch cut -/

private lemma neg_one_zpow_neg (a : ℤ) : (-1 : ℂ) ^ (-a) = (-1 : ℂ) ^ a := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma neg_one_zpow_mul_natAbs (m n : ℤ) :
    (-1 : ℂ) ^ (m * (n.natAbs : ℤ)) = (-1 : ℂ) ^ (m * n) := by
  rcases Int.natAbs_eq n with h | h
  · conv_rhs => rw [h]
  · conv_rhs => rw [h, mul_neg, neg_one_zpow_neg]

private lemma exp_add_int_mul_pi_I (m : ℤ) (w : ℂ) :
    exp (w + (m : ℂ) * Real.pi * I) = (-1 : ℂ) ^ m * exp w := by
  rw [exp_add, show (m : ℂ) * Real.pi * I = (m : ℂ) * ((Real.pi : ℂ) * I) by ring,
    exp_intCast_mul, exp_pi_mul_I, mul_comm]

private lemma besselI_int_mul_neg_one_zpow (n m : ℤ) (z : ℂ) :
    besselI (n : ℂ) ((-1 : ℂ) ^ m * z) = (-1 : ℂ) ^ (m * n) * besselI (n : ℂ) z := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (-1 : ℂ) ^ (k + k) = 1 := by rw [← two_mul, zpow_mul]; norm_num
    have h2 : (-1 : ℂ) ^ ((k + k) * n) = 1 := by rw [← two_mul, mul_assoc, zpow_mul]; norm_num
    rw [h1, h2, one_mul, one_mul]
  · have h1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
    have h2 : (-1 : ℂ) ^ ((2 * k + 1) * n) = (-1 : ℂ) ^ n := by
      rw [add_mul, one_mul, zpow_add₀ (by norm_num), mul_assoc, zpow_mul]; norm_num
    rw [h1, h2, neg_one_mul, besselI_int_neg]

/-- **Monodromy of integer-order `besselKUniv`** under `w ↦ w + m * π * I`:
`K_n(e^(w + m π i)) = (-1)^(m n) K_n(e^w) - (-1)^(n (m - 1)) m π i I_n(e^w)`. -/
theorem besselKUniv_add_int_mul_pi_I (n m : ℤ) (w : ℂ) :
    besselKUniv n (w + (m : ℂ) * Real.pi * I) =
      (-1 : ℂ) ^ (m * n) * besselKUniv n w -
        (-1 : ℂ) ^ (n * (m - 1)) * (m : ℂ) * Real.pi * I * besselI (n : ℂ) (exp w) := by
  have hexp2 : exp (2 * (w + (m : ℂ) * Real.pi * I)) = exp (2 * w) := by
    rw [show 2 * (w + (m : ℂ) * Real.pi * I) = 2 * w + (m : ℂ) * (2 * Real.pi * I) by ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hexp_pos : exp ((n.natAbs : ℂ) * (w + (m : ℂ) * Real.pi * I)) =
      (-1 : ℂ) ^ (m * n) * exp ((n.natAbs : ℂ) * w) := by
    rw [show (n.natAbs : ℂ) * (w + (m : ℂ) * Real.pi * I) =
        (n.natAbs : ℂ) * w + ((m * (n.natAbs : ℤ) : ℤ) : ℂ) * Real.pi * I by
          rw [Int.cast_mul, Int.cast_natCast]; ring,
      exp_add_int_mul_pi_I, neg_one_zpow_mul_natAbs]
  have hexp_neg : exp (-(n.natAbs : ℂ) * (w + (m : ℂ) * Real.pi * I)) =
      (-1 : ℂ) ^ (m * n) * exp (-(n.natAbs : ℂ) * w) := by
    rw [show -(n.natAbs : ℂ) * (w + (m : ℂ) * Real.pi * I) =
        -(n.natAbs : ℂ) * w + ((-(m * (n.natAbs : ℤ)) : ℤ) : ℂ) * Real.pi * I by
          rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast]; ring,
      exp_add_int_mul_pi_I, neg_one_zpow_neg, neg_one_zpow_mul_natAbs]
  have hbI_p : besselI (n.natAbs : ℂ) (exp w) = besselI (n : ℂ) (exp w) := by
    rcases Int.natAbs_eq n with h | h
    · conv_rhs => rw [h, Int.cast_natCast]
    · conv_rhs => rw [h, Int.cast_neg, besselI_neg_int, Int.cast_natCast]
  have hbI_shift : besselI (n.natAbs : ℂ) (exp (w + (m : ℂ) * Real.pi * I)) =
      (-1 : ℂ) ^ (m * n) * besselI (n.natAbs : ℂ) (exp w) := by
    rw [exp_add_int_mul_pi_I, show (n.natAbs : ℂ) = ((n.natAbs : ℤ) : ℂ) by simp,
      besselI_int_mul_neg_one_zpow (n.natAbs : ℤ) m, neg_one_zpow_mul_natAbs]
  have hsign : (-1 : ℂ) ^ (n.natAbs + 1) * (-1 : ℂ) ^ (m * n) = -((-1 : ℂ) ^ (n * (m - 1))) := by
    have hp_sign : (-1 : ℂ) ^ n.natAbs = (-1 : ℂ) ^ n := by
      rcases Int.natAbs_eq n with h | h
      · conv_rhs => rw [h, zpow_natCast]
      · conv_rhs => rw [h, neg_one_zpow_neg, zpow_natCast]
    have h2n : (-1 : ℂ) ^ (n * (m - 1)) = (-1 : ℂ) ^ (n + m * n) := by
      have hmul : (-1 : ℂ) ^ (n * (m - 1)) * (-1 : ℂ) ^ (2 * n) = (-1 : ℂ) ^ (n + m * n) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; ring
      have h2n_one : (-1 : ℂ) ^ (2 * n) = 1 := by rw [zpow_mul]; norm_num
      rwa [h2n_one, mul_one] at hmul
    rw [pow_succ', neg_one_mul, hp_sign, neg_mul, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), h2n]
  rw [besselKUniv_eq_parts, besselKUniv_eq_parts, hexp2, hexp_pos, hexp_neg, hbI_shift, ← hbI_p,
    show w + (m : ℂ) * Real.pi * I - Real.log 2 =
      (w - Real.log 2) + (m : ℂ) * Real.pi * I by ring]
  linear_combination (m : ℂ) * Real.pi * I * besselI (n.natAbs : ℂ) (exp w) * hsign

/-- Half-turn upper sheet formula (`m = 1`):
`besselKUniv n (w + π i) = (-1)^n besselKUniv n w - π i I_n(exp w)`. -/
theorem besselKUniv_add_pi_I (n : ℤ) (w : ℂ) :
    besselKUniv n (w + Real.pi * I) =
      (-1 : ℂ) ^ n * besselKUniv n w - Real.pi * I * besselI (n : ℂ) (exp w) := by
  simpa using besselKUniv_add_int_mul_pi_I n 1 w

/-- Half-turn lower sheet formula (`m = -1`):
`besselKUniv n (w - π i) = (-1)^n besselKUniv n w + π i I_n(exp w)`. -/
theorem besselKUniv_sub_pi_I (n : ℤ) (w : ℂ) :
    besselKUniv n (w - Real.pi * I) =
      (-1 : ℂ) ^ n * besselKUniv n w + Real.pi * I * besselI (n : ℂ) (exp w) := by
  have h := besselKUniv_add_int_mul_pi_I n (-1) w
  have hm2 : (-1 : ℂ) ^ (n * (-1 - 1)) = 1 := by
    rw [show n * (-1 - 1 : ℤ) = 2 * (-n) by ring, zpow_mul]; norm_num
  rw [Int.cast_neg, Int.cast_one, neg_one_mul n, neg_one_zpow_neg, hm2] at h
  simpa [sub_eq_add_neg] using h

/-- Branch-cut discontinuity across the negative real ray:
`besselKUniv n (w - π i) - besselKUniv n (w + π i) = 2 π i I_n(exp w)`. -/
theorem besselKUniv_sub_pi_I_sub_add_pi_I (n : ℤ) (w : ℂ) :
    besselKUniv n (w - Real.pi * I) - besselKUniv n (w + Real.pi * I) =
      2 * Real.pi * I * besselI (n : ℂ) (exp w) := by
  rw [besselKUniv_sub_pi_I, besselKUniv_add_pi_I]; ring

/-- **Two-term pure-`K` monodromy relation** eliminating `besselI`:
`K_n(e^(w + m π i)) = (-1)^(n (m - 1)) m K_n(e^(w + π i)) - (-1)^(n m) (m - 1) K_n(e^w)`. -/
theorem besselKUniv_add_int_mul_pi_I_two_term (n m : ℤ) (w : ℂ) :
    besselKUniv n (w + (m : ℂ) * Real.pi * I) =
      (-1 : ℂ) ^ (n * (m - 1)) * (m : ℂ) * besselKUniv n (w + Real.pi * I) -
        (-1 : ℂ) ^ (n * m) * ((m : ℂ) - 1) * besselKUniv n w := by
  rw [besselKUniv_add_int_mul_pi_I, besselKUniv_add_pi_I]
  have hpow : (-1 : ℂ) ^ (n * (m - 1)) * (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n * m) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  rw [mul_comm m n]; linear_combination -(m : ℂ) * besselKUniv n w * hpow

end Complex

end
