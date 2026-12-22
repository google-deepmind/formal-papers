module

public import PaperLib.Analysis.SpecialFunctions.MaternKernel

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Half-Integer Modified Bessel Functions, Matérn Closed Forms, and Gaussian Limit

This module establishes the general half-integer closed forms of Macdonald's modified Bessel
function `Real.besselK` and the unit-scale and scaled Matérn covariance functions for every
half-integer smoothness parameter `ν = s + 1 / 2` (`s : ℕ`), together with the Gaussian
covariance limit as `ν → +∞`.

## Main declarations

* `Real.besselK_nat_add_half`, `Real.besselK_five_halves`: closed-form finite polynomial
  representation of `K_{s + 1/2}(x)` for all `s : ℕ` and `0 < x`, and the explicit `K_{5/2}`
  specialization.
* `Real.maternProfile_nat_add_half`, `Real.maternProfile_one_half`,
  `Real.maternProfile_three_halves`, `Real.maternProfile_five_halves`: general half-integer
  closed form of `Real.maternProfile ((s : ℝ) + 1 / 2) r` and explicit low-order formulas.
* `Real.maternCov`, `Real.maternCov_def`, `Real.maternCov_zero`, `Real.maternCov_neg`,
  `Real.maternCov_abs`, `Real.maternCov_of_pos`, `Real.maternCov_pos`, `Real.maternCov_nonneg`,
  `Real.maternCov_le`, `Real.continuous_maternCov`, `Real.maternCov_nat_add_half`,
  `Real.maternCov_one_half`, `Real.maternCov_three_halves`, `Real.maternCov_five_halves`:
  stationary scaled Matérn covariance function `σSq * maternProfile ν (r / ξ)`, basic properties,
  general half-integer closed form, and explicit `1/2`, `3/2`, and `5/2` formulas.
* `Real.integrableOn_sub_half_sq_mul_maternMixingDensity_Ioi`,
  `Real.integral_sub_half_sq_mul_maternMixingDensity_Ioi`, `Real.abs_maternProfile_sub_exp_le`,
  `Real.tendsto_maternProfile_atTop`, `Real.tendsto_maternCov_atTop`: centered second moment
  `(ν + 2) / (4 * (ν - 1) * (ν - 2))` of the Matérn inverse-gamma mixing density around `1 / 2`,
  quantitative Gaussian approximation bound, and convergence of `Real.maternProfile` and
  `Real.maternCov` to the Gaussian covariance kernel as `ν → +∞`.

## References

* Uta Seidler, Michael Griebel, *A Dimension-adaptive Combination Technique for Uncertainty
  Quantification*, arXiv:2204.05574 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace Real

/-! ### General half-integer closed form for `Real.besselK` -/

private def halfIntBesselTerm (s i : ℕ) (x : ℝ) : ℝ :=
  ((s + i).factorial : ℝ) / ((i.factorial : ℝ) * ((s - i).factorial : ℝ) * (2 * x) ^ i)

private def halfIntBesselPoly (s : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (s + 1), halfIntBesselTerm s i x

private lemma halfIntBesselTerm_step {s j : ℕ} (hj : j < s) {x : ℝ} (hx : x ≠ 0) :
    halfIntBesselTerm (s + 2) (j + 1) x =
      halfIntBesselTerm s (j + 1) x +
        (2 * (s : ℝ) + 3) / x * halfIntBesselTerm (s + 1) j x := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = j + 1 + m := ⟨s - (j + 1), by omega⟩
  have h1 : j + 1 + m + 2 - (j + 1) = m + 2 := by omega
  have h2 : j + 1 + m - (j + 1) = m := by omega
  have h3 : j + 1 + m + 1 - j = m + 2 := by omega
  have hadd : j + 1 + m + 2 + (j + 1) = (j + 1 + m + (j + 1)) + 2 := by omega
  have hadd1 : j + 1 + m + 1 + j = j + 1 + m + (j + 1) := by omega
  dsimp only [halfIntBesselTerm]
  rw [h1, h2, h3, hadd, hadd1,
    Nat.factorial_succ (j + 1 + m + (j + 1) + 1), Nat.factorial_succ (j + 1 + m + (j + 1)),
    Nat.factorial_succ (m + 1), Nat.factorial_succ m, Nat.factorial_succ j, pow_succ']
  have hne_pow : (2 * x) ^ j ≠ 0 := pow_ne_zero j (mul_ne_zero two_ne_zero hx)
  push_cast
  field_simp [hx, show (j.factorial : ℝ) ≠ 0 by positivity,
    show (m.factorial : ℝ) ≠ 0 by positivity, hne_pow]
  ring

private lemma halfIntBesselTerm_succ_top (s : ℕ) {x : ℝ} (hx : x ≠ 0) :
    halfIntBesselTerm (s + 2) (s + 1) x =
      (2 * (s : ℝ) + 3) / x * halfIntBesselTerm (s + 1) s x := by
  dsimp only [halfIntBesselTerm]
  rw [show s + 2 - (s + 1) = 1 by omega, show s + 1 - s = 1 by omega,
    show s + 2 + (s + 1) = (2 * s + 1) + 2 by omega, show s + 1 + s = 2 * s + 1 by omega,
    Nat.factorial_succ (2 * s + 1 + 1), Nat.factorial_succ (2 * s + 1),
    Nat.factorial_succ s, pow_succ']
  have hne_pow : (2 * x) ^ s ≠ 0 := pow_ne_zero s (mul_ne_zero two_ne_zero hx)
  push_cast
  field_simp [hx, show (s.factorial : ℝ) ≠ 0 by positivity, hne_pow]
  ring

private lemma halfIntBesselTerm_succ_succ (s : ℕ) {x : ℝ} (hx : x ≠ 0) :
    halfIntBesselTerm (s + 2) (s + 2) x =
      (2 * (s : ℝ) + 3) / x * halfIntBesselTerm (s + 1) (s + 1) x := by
  dsimp only [halfIntBesselTerm]
  rw [Nat.sub_self, Nat.sub_self, show s + 2 + (s + 2) = (2 * s + 2) + 2 by omega,
    show s + 1 + (s + 1) = 2 * s + 2 by omega,
    Nat.factorial_succ (2 * s + 2 + 1), Nat.factorial_succ (2 * s + 2),
    Nat.factorial_succ (s + 1), pow_succ']
  have hne_pow : (2 * x) ^ (s + 1) ≠ 0 := pow_ne_zero (s + 1) (mul_ne_zero two_ne_zero hx)
  push_cast
  field_simp [hx, show ((s + 1).factorial : ℝ) ≠ 0 by positivity, hne_pow]
  ring

private lemma halfIntBesselPoly_recurrence (s : ℕ) {x : ℝ} (hx : x ≠ 0) :
    halfIntBesselPoly (s + 2) x =
      halfIntBesselPoly s x + (2 * (s : ℝ) + 3) / x * halfIntBesselPoly (s + 1) x := by
  dsimp only [halfIntBesselPoly]
  rw [Finset.sum_range_succ' (f := fun i ↦ halfIntBesselTerm (s + 2) i x) (s + 2),
    Finset.sum_range_succ' (f := fun i ↦ halfIntBesselTerm s i x) s,
    Finset.sum_range_succ (f := fun j ↦ halfIntBesselTerm (s + 2) (j + 1) x) (s + 1),
    Finset.sum_range_succ (f := fun j ↦ halfIntBesselTerm (s + 2) (j + 1) x) s,
    Finset.mul_sum,
    Finset.sum_range_succ
      (f := fun j ↦ (2 * (s : ℝ) + 3) / x * halfIntBesselTerm (s + 1) j x) (s + 1),
    Finset.sum_range_succ
      (f := fun j ↦ (2 * (s : ℝ) + 3) / x * halfIntBesselTerm (s + 1) j x) s]
  have h0 (k : ℕ) : halfIntBesselTerm k 0 x = 1 := by
    simp [halfIntBesselTerm, Nat.factorial_ne_zero]
  have hsum :
      ∑ j ∈ Finset.range s, halfIntBesselTerm (s + 2) (j + 1) x =
        ∑ j ∈ Finset.range s, halfIntBesselTerm s (j + 1) x +
          ∑ j ∈ Finset.range s, (2 * (s : ℝ) + 3) / x * halfIntBesselTerm (s + 1) j x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ halfIntBesselTerm_step (Finset.mem_range.mp hj) hx
  rw [h0 (s + 2), h0 s, hsum, halfIntBesselTerm_succ_top s hx, halfIntBesselTerm_succ_succ s hx]
  ring

/-- **General half-integer closed form for Macdonald's modified Bessel function `Real.besselK`**:
for every `s : ℕ` and `0 < x`, `K_{s + 1/2}(x)` equals `√(π / (2 * x)) * exp (-x)` times the
degree-`s` inverse polynomial `∑ i ∈ Finset.range (s + 1), (s + i)! / (i! (s - i)! (2x)^i)`. -/
theorem besselK_nat_add_half (s : ℕ) {x : ℝ} (hx : 0 < x) :
    besselK ((s : ℝ) + 1 / 2) x =
      √(π / (2 * x)) * exp (-x) *
        ∑ i ∈ Finset.range (s + 1),
          ((s + i).factorial : ℝ) /
            ((i.factorial : ℝ) * ((s - i).factorial : ℝ) * (2 * x) ^ i) := by
  change besselK ((s : ℝ) + 1 / 2) x = √(π / (2 * x)) * exp (-x) * halfIntBesselPoly s x
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases s with _ | _ | s
    · simpa [halfIntBesselPoly, halfIntBesselTerm] using besselK_one_half hx
    · have h1 : halfIntBesselPoly 1 x = 1 + 1 / x := by
        simp only [halfIntBesselPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          halfIntBesselTerm]
        norm_num [Nat.factorial]; field_simp [hx.ne']
      rw [Nat.cast_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, besselK_three_halves hx, h1]
    · have hrec := besselK_add_one_sub_besselK_sub_one ((s + 1 : ℕ) + 1 / 2) hx
      rw [show ((s + 1 : ℕ) : ℝ) + 1 / 2 + 1 = ((s + 2 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
        show ((s + 1 : ℕ) : ℝ) + 1 / 2 - 1 = (s : ℝ) + 1 / 2 by push_cast; ring,
        show 2 * (((s + 1 : ℕ) : ℝ) + 1 / 2) / x = (2 * (s : ℝ) + 3) / x by push_cast; ring,
        ih s (by omega), ih (s + 1) (by omega)] at hrec
      rw [show s + 1 + 1 = s + 2 by rfl, halfIntBesselPoly_recurrence s hx.ne']
      linear_combination hrec

/-- Explicit half-integer closed form
`K_{5/2}(x) = √(π / (2 * x)) * exp (-x) * (1 + 3 / x + 3 / x ^ 2)` for `0 < x`. -/
theorem besselK_five_halves {x : ℝ} (hx : 0 < x) :
    besselK (5 / 2) x = √(π / (2 * x)) * exp (-x) * (1 + 3 / x + 3 / x ^ 2) := by
  have h := besselK_nat_add_half 2 hx
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.factorial] at h
  rw [h]; congr 1; field_simp [hx.ne']; ring

/-! ### General half-integer Matérn profile and scaled Matérn covariance -/

/-- **General half-integer Matérn correlation profile**: for every `s : ℕ` and `r : ℝ`,
`maternProfile ((s : ℝ) + 1 / 2) r` equals `exp (-√(2 * s + 1) * |r|) * (s! / (2 * s)!)` times
`∑ i ∈ Finset.range (s + 1), ((s + i)! / (i! (s - i)!)) * (2 * √(2 * s + 1) * |r|) ^ (s - i)`. -/
theorem maternProfile_nat_add_half (s : ℕ) (r : ℝ) :
    maternProfile ((s : ℝ) + 1 / 2) r =
      exp (-√(2 * s + 1) * |r|) * ((s.factorial : ℝ) / ((2 * s).factorial : ℝ)) *
        ∑ i ∈ Finset.range (s + 1),
          (((s + i).factorial : ℝ) / ((i.factorial : ℝ) * ((s - i).factorial : ℝ))) *
            (2 * √(2 * s + 1) * |r|) ^ (s - i) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [maternProfile_zero, abs_zero, mul_zero, exp_zero, one_mul]
    rw [Finset.sum_range_succ]
    have hzero :
        ∑ i ∈ Finset.range s,
          (((s + i).factorial : ℝ) / ((i.factorial : ℝ) * ((s - i).factorial : ℝ))) *
            (0 : ℝ) ^ (s - i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)), mul_zero]
    rw [hzero, zero_add, Nat.sub_self, pow_zero, mul_one, show s + s = 2 * s by omega,
      Nat.factorial_zero, Nat.cast_one]
    field_simp [show (s.factorial : ℝ) ≠ 0 by positivity,
      show ((2 * s).factorial : ℝ) ≠ 0 by positivity]
  · have h2ν : 2 * ((s : ℝ) + 1 / 2) = 2 * (s : ℝ) + 1 := by ring
    set x : ℝ := √(2 * (s : ℝ) + 1) * |r|
    have hx : 0 < x := mul_pos (sqrt_pos.mpr (by positivity)) (abs_pos.mpr hr)
    have hneg_x : -√(2 * (s : ℝ) + 1) * |r| = -x := by dsimp [x]; ring
    have htwo_x : 2 * √(2 * (s : ℝ) + 1) * |r| = 2 * x := by dsimp [x]; ring
    rw [maternProfile_of_ne_zero ((s : ℝ) + 1 / 2) hr, h2ν, hneg_x, htwo_x,
      besselK_nat_add_half s hx, Gamma_nat_add_half_eq_factorial s]
    have h2exp : (2 : ℝ) ^ (1 - ((s : ℝ) + 1 / 2)) = √2 / (2 : ℝ) ^ s := by
      rw [show 1 - ((s : ℝ) + 1 / 2) = (1 / 2 : ℝ) + (-(s : ℝ)) by ring,
        rpow_add two_pos, ← sqrt_eq_rpow, rpow_neg zero_le_two, rpow_natCast, div_eq_mul_inv]
    have h4pow : (4 : ℝ) ^ s = (2 : ℝ) ^ s * (2 : ℝ) ^ s := by
      rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
    have hxexp : (√(2 * (s : ℝ) + 1) * |r|) ^ ((s : ℝ) + 1 / 2) = x ^ s * √x := by
      rw [show √(2 * (s : ℝ) + 1) * |r| = x from rfl, rpow_add hx, rpow_natCast, ← sqrt_eq_rpow]
    have hsqrt_prod : √2 * √x * √(π / (2 * x)) / √π = 1 := by
      have hsq : (√2 * √x * √(π / (2 * x)) / √π) ^ 2 = 1 := by
        rw [div_pow, mul_pow, mul_pow, sq_sqrt zero_le_two, sq_sqrt hx.le,
          sq_sqrt (by positivity), sq_sqrt pi_pos.le]
        field_simp [pi_ne_zero, hx.ne']
      exact (sq_eq_one_iff.mp hsq).resolve_right
        (by linarith [show 0 < √2 * √x * √(π / (2 * x)) / √π by positivity])
    have hpref :
        (2 : ℝ) ^ (1 - ((s : ℝ) + 1 / 2)) / (((2 * s).factorial : ℝ) * √π / (4 ^ s * s.factorial)) *
            (√(2 * (s : ℝ) + 1) * |r|) ^ ((s : ℝ) + 1 / 2) * (√(π / (2 * x)) * exp (-x)) =
          exp (-x) * ((s.factorial : ℝ) / ((2 * s).factorial : ℝ)) * (2 * x) ^ s := by
      rw [h2exp, h4pow, hxexp, mul_pow 2 x s]
      calc
        √2 / 2 ^ s / (((2 * s).factorial : ℝ) * √π / (2 ^ s * 2 ^ s * s.factorial)) *
              (x ^ s * √x) * (√(π / (2 * x)) * exp (-x))
            = (√2 * √x * √(π / (2 * x)) / √π) *
                (exp (-x) * ((s.factorial : ℝ) / ((2 * s).factorial : ℝ)) * (2 ^ s * x ^ s)) := by
              field_simp [(sqrt_pos.mpr pi_pos).ne',
                show ((2 * s).factorial : ℝ) ≠ 0 by positivity, show (2 : ℝ) ^ s ≠ 0 by positivity]
        _ = exp (-x) * ((s.factorial : ℝ) / ((2 * s).factorial : ℝ)) * (2 ^ s * x ^ s) := by
            rw [hsqrt_prod, one_mul]
    rw [← mul_assoc ((2 : ℝ) ^ (1 - ((s : ℝ) + 1 / 2)) / _ * _), hpref, mul_assoc, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hpow_sub : (2 * x) ^ s = (2 * x) ^ (s - i) * (2 * x) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [hpow_sub]
    field_simp [pow_ne_zero i (mul_ne_zero two_ne_zero hx.ne'),
      show (i.factorial : ℝ) ≠ 0 by positivity,
      show ((s - i).factorial : ℝ) ≠ 0 by positivity]

/-- Explicit half-integer Matérn correlation profile at smoothness `ν = 1 / 2`. -/
theorem maternProfile_one_half (r : ℝ) : maternProfile (1 / 2) r = exp (-|r|) := by
  simpa [Finset.sum_range_one] using maternProfile_nat_add_half 0 r

/-- Explicit half-integer Matérn correlation profile at smoothness `ν = 3 / 2`. -/
theorem maternProfile_three_halves (r : ℝ) :
    maternProfile (3 / 2) r = exp (-√3 * |r|) * (1 + √3 * |r|) := by
  have h := maternProfile_nat_add_half 1 r
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.factorial] at h
  rw [h, neg_mul]
  ring

/-- Explicit half-integer Matérn correlation profile at smoothness `ν = 5 / 2`. -/
theorem maternProfile_five_halves (r : ℝ) :
    maternProfile (5 / 2) r = exp (-√5 * |r|) * (1 + √5 * |r| + 5 * r ^ 2 / 3) := by
  have h := maternProfile_nat_add_half 2 r
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.factorial] at h
  rw [h, neg_mul, show (2 * √5 * |r|) ^ 2 = 4 * (√5) ^ 2 * |r| ^ 2 by ring,
    sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), sq_abs]
  ring

/-- Stationary scaled Matérn covariance function `σSq * maternProfile ν (r / ξ)` with variance
parameter `σSq`, smoothness `ν`, correlation length `ξ`, and spatial distance `r`. -/
@[pp_nodot]
def maternCov (σSq ν ξ r : ℝ) : ℝ :=
  σSq * maternProfile ν (r / ξ)

/-- Unfolds `Real.maternCov` to `σSq * maternProfile ν (r / ξ)`. -/
theorem maternCov_def (σSq ν ξ r : ℝ) :
    maternCov σSq ν ξ r = σSq * maternProfile ν (r / ξ) := by rfl

/-- At `r = 0`, the scaled Matérn covariance equals the variance parameter `σSq`. -/
@[simp, grind =]
theorem maternCov_zero (σSq ν ξ : ℝ) : maternCov σSq ν ξ 0 = σSq := by
  simp [maternCov_def]

/-- Evenness of `Real.maternCov` in the spatial distance `r`. -/
@[simp, grind =]
theorem maternCov_neg (σSq ν ξ r : ℝ) : maternCov σSq ν ξ (-r) = maternCov σSq ν ξ r := by
  simp [maternCov_def, neg_div]

/-- Radiality of `Real.maternCov` in the spatial distance `r`. -/
@[simp, grind =]
theorem maternCov_abs (σSq ν ξ r : ℝ) : maternCov σSq ν ξ |r| = maternCov σSq ν ξ r := by
  rw [maternCov_def, maternCov_def, ← maternProfile_abs ν (|r| / ξ),
    ← maternProfile_abs ν (r / ξ), abs_div, abs_abs, abs_div]

/-- Explicit modified-Bessel formula for `Real.maternCov` at positive scale `0 < ξ` and positive
distance `0 < r`. -/
theorem maternCov_of_pos (σSq ν : ℝ) {ξ r : ℝ} (hξ : 0 < ξ) (hr : 0 < r) :
    maternCov σSq ν ξ r =
      σSq * (2 ^ (1 - ν) / Gamma ν) * (√(2 * ν) * (r / ξ)) ^ ν *
        besselK ν (√(2 * ν) * (r / ξ)) := by
  have hpos : 0 < r / ξ := div_pos hr hξ
  rw [maternCov_def, maternProfile_of_ne_zero ν hpos.ne', abs_of_pos hpos]
  ring

/-- Strict positivity `0 < Real.maternCov σSq ν ξ r` for `0 < σSq` and `0 < ν`. -/
theorem maternCov_pos {σSq ν : ℝ} (hσ : 0 < σSq) (hν : 0 < ν) (ξ r : ℝ) :
    0 < maternCov σSq ν ξ r :=
  mul_pos hσ (maternProfile_pos hν (r / ξ))

/-- Nonnegativity `0 ≤ Real.maternCov σSq ν ξ r` for `0 ≤ σSq` and `0 < ν`. -/
theorem maternCov_nonneg {σSq ν : ℝ} (hσ : 0 ≤ σSq) (hν : 0 < ν) (ξ r : ℝ) :
    0 ≤ maternCov σSq ν ξ r :=
  mul_nonneg hσ (maternProfile_nonneg hν (r / ξ))

/-- Upper bound `Real.maternCov σSq ν ξ r ≤ σSq` for `0 ≤ σSq` and `0 < ν`. -/
theorem maternCov_le {σSq ν : ℝ} (hσ : 0 ≤ σSq) (hν : 0 < ν) (ξ r : ℝ) :
    maternCov σSq ν ξ r ≤ σSq := by
  rw [maternCov_def]
  exact mul_le_of_le_one_right hσ (maternProfile_le_one hν (r / ξ))

/-- Continuity of `r ↦ Real.maternCov σSq ν ξ r` on `ℝ` for `0 < ν`. -/
@[fun_prop]
theorem continuous_maternCov (σSq : ℝ) {ν : ℝ} (hν : 0 < ν) (ξ : ℝ) :
    Continuous (maternCov σSq ν ξ) := by
  rw [show maternCov σSq ν ξ = fun r : ℝ ↦ σSq * maternProfile ν (r / ξ) from
    funext (maternCov_def σSq ν ξ)]
  exact continuous_const.mul ((continuous_maternProfile hν).comp (continuous_id.div_const ξ))

/-- **General half-integer scaled Matérn covariance closed form**: for every `s : ℕ`, `σSq : ℝ`,
`0 < ξ`, and `0 ≤ r`, `maternCov σSq ((s : ℝ) + 1 / 2) ξ r` equals
`σSq * exp (-(√(2 * s + 1) * r / ξ)) * (s! / (2 * s)!)` times
`∑ i ∈ Finset.range (s + 1), ((s + i)! / (i! (s - i)!)) * (2 * √(2 * s + 1) * r / ξ) ^ (s - i)`.
-/
theorem maternCov_nat_add_half (s : ℕ) (σSq : ℝ) {ξ r : ℝ} (hξ : 0 < ξ) (hr : 0 ≤ r) :
    maternCov σSq ((s : ℝ) + 1 / 2) ξ r =
      σSq * exp (-(√(2 * s + 1) * r / ξ)) * ((s.factorial : ℝ) / ((2 * s).factorial : ℝ)) *
        ∑ i ∈ Finset.range (s + 1),
          (((s + i).factorial : ℝ) / ((i.factorial : ℝ) * ((s - i).factorial : ℝ))) *
            (2 * √(2 * s + 1) * r / ξ) ^ (s - i) := by
  rw [maternCov_def, maternProfile_nat_add_half s (r / ξ), abs_of_nonneg (div_nonneg hr hξ.le),
    show -√(2 * (s : ℝ) + 1) * (r / ξ) = -(√(2 * (s : ℝ) + 1) * r / ξ) by ring,
    show 2 * √(2 * (s : ℝ) + 1) * (r / ξ) = 2 * √(2 * (s : ℝ) + 1) * r / ξ by ring]
  ring

/-- Explicit half-integer Matérn covariance closed form at smoothness `ν = 1 / 2` for `0 < ξ`
and `0 ≤ r`. -/
theorem maternCov_one_half (σSq : ℝ) {ξ r : ℝ} (hξ : 0 < ξ) (hr : 0 ≤ r) :
    maternCov σSq (1 / 2) ξ r = σSq * exp (-(r / ξ)) := by
  simpa [Finset.sum_range_one] using maternCov_nat_add_half 0 σSq hξ hr

/-- Explicit half-integer Matérn covariance closed form at smoothness `ν = 3 / 2` for `0 < ξ`
and `0 ≤ r`. -/
theorem maternCov_three_halves (σSq : ℝ) {ξ r : ℝ} (hξ : 0 < ξ) (hr : 0 ≤ r) :
    maternCov σSq (3 / 2) ξ r = σSq * exp (-(√3 * r / ξ)) * (1 + √3 * r / ξ) := by
  have h := maternCov_nat_add_half 1 σSq hξ hr
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.factorial] at h; rw [h]; ring

/-- Explicit half-integer Matérn covariance closed form at smoothness `ν = 5 / 2` for `0 < ξ`
and `0 ≤ r`. -/
theorem maternCov_five_halves (σSq : ℝ) {ξ r : ℝ} (hξ : 0 < ξ) (hr : 0 ≤ r) :
    maternCov σSq (5 / 2) ξ r =
      σSq * exp (-(√5 * r / ξ)) * (1 + √5 * r / ξ + 5 * r ^ 2 / (3 * ξ ^ 2)) := by
  have h := maternCov_nat_add_half 2 σSq hξ hr
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.factorial] at h
  rw [h, show (2 * √5 * r / ξ) ^ 2 = 4 * (√5) ^ 2 * (r / ξ) ^ 2 by ring,
    sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), div_pow]
  ring

/-! ### Gaussian covariance limit as `ν → ∞` -/

private lemma integrableOn_pow_mul_maternMixingDensity_Ioi {ν : ℝ} (hν0 : 0 < ν) (n : ℕ)
    (hn : (n : ℝ) < ν) :
    IntegrableOn (fun a : ℝ ↦ a ^ n * maternMixingDensity ν a) (Ioi 0) :=
  (integrableOn_rpow_mul_maternMixingDensity_Ioi hν0 hn).congr_fun
    (fun a _ ↦ by dsimp only; rw [rpow_natCast]) measurableSet_Ioi

private lemma integrableOn_id_mul_maternMixingDensity_Ioi {ν : ℝ} (hν : 1 < ν) :
    IntegrableOn (fun a : ℝ ↦ a * maternMixingDensity ν a) (Ioi 0) := by
  simpa only [pow_one] using
    integrableOn_pow_mul_maternMixingDensity_Ioi (by linarith) 1 (by norm_num; exact hν)

/-- Integrability of `(a - 1 / 2) ^ 2 * maternMixingDensity ν a` on `(0, ∞)` for `2 < ν`. -/
theorem integrableOn_sub_half_sq_mul_maternMixingDensity_Ioi {ν : ℝ} (hν : 2 < ν) :
    IntegrableOn (fun a : ℝ ↦ (a - 1 / 2) ^ 2 * maternMixingDensity ν a) (Ioi 0) := by
  have hi0 := (integrableOn_maternMixingDensity_Ioi ν).const_mul (1 / 4 : ℝ)
  have hi1 := integrableOn_id_mul_maternMixingDensity_Ioi (by linarith : 1 < ν)
  have hi2 := integrableOn_pow_mul_maternMixingDensity_Ioi (by linarith) 2 (by norm_num; exact hν)
  refine ((hi2.sub hi1).add hi0).congr_fun (fun a _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Centered second moment of `Real.maternMixingDensity ν` around `1 / 2` for `2 < ν`:
`∫ a in Ioi 0, (a - 1 / 2) ^ 2 * maternMixingDensity ν a = (ν + 2) / (4 * (ν - 1) * (ν - 2))`. -/
theorem integral_sub_half_sq_mul_maternMixingDensity_Ioi {ν : ℝ} (hν : 2 < ν) :
    ∫ a in Ioi (0 : ℝ), (a - 1 / 2) ^ 2 * maternMixingDensity ν a =
      (ν + 2) / (4 * (ν - 1) * (ν - 2)) := by
  have hν0 : 0 < ν := by linarith
  have hν1 : 0 < ν - 1 := by linarith
  have hν2 : 0 < ν - 2 := by linarith
  have hi0 := (integrableOn_maternMixingDensity_Ioi ν).const_mul (1 / 4 : ℝ)
  have hi1 := integrableOn_id_mul_maternMixingDensity_Ioi (by linarith : 1 < ν)
  have hi2 := integrableOn_pow_mul_maternMixingDensity_Ioi hν0 2 (by norm_num; exact hν)
  have hgam1 : Gamma ν = (ν - 1) * Gamma (ν - 1) := by
    simpa [sub_add_cancel] using Gamma_add_one hν1.ne'
  have hm1 : ∫ a in Ioi (0 : ℝ), a * maternMixingDensity ν a = (ν / 2) / (ν - 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi
        (g := fun a ↦ a ^ (1 : ℝ) * maternMixingDensity ν a) fun a _ ↦ by dsimp only; rw [rpow_one],
      integral_rpow_mul_maternMixingDensity_Ioi hν0 (by linarith : (1 : ℝ) < ν), rpow_one, hgam1]
    field_simp [hν1.ne', (Gamma_pos_of_pos hν1).ne']
  have hm2 :
      ∫ a in Ioi (0 : ℝ), a ^ 2 * maternMixingDensity ν a = (ν / 2) ^ 2 / ((ν - 1) * (ν - 2)) := by
    have hgam2 : Gamma (ν - 1) = (ν - 2) * Gamma (ν - 2) := by
      simpa [show ν - 2 + 1 = ν - 1 by ring] using Gamma_add_one hν2.ne'
    rw [setIntegral_congr_fun measurableSet_Ioi
        (g := fun a ↦ a ^ (2 : ℝ) * maternMixingDensity ν a) fun a _ ↦ by dsimp only; simp,
      integral_rpow_mul_maternMixingDensity_Ioi hν0 hν,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, hgam1, hgam2]
    push_cast
    field_simp [hν1.ne', hν2.ne', (Gamma_pos_of_pos hν2).ne']
  have hi12 : IntegrableOn
      (fun a : ℝ ↦ a ^ 2 * maternMixingDensity ν a - a * maternMixingDensity ν a) (Ioi 0) :=
    hi2.sub hi1
  rw [setIntegral_congr_fun measurableSet_Ioi (fun a _ ↦ by ring :
      EqOn (fun a ↦ (a - 1 / 2) ^ 2 * maternMixingDensity ν a)
        (fun a ↦ (a ^ 2 * maternMixingDensity ν a - a * maternMixingDensity ν a) +
          (1 / 4 : ℝ) * maternMixingDensity ν a) (Ioi 0)),
    integral_add hi12 hi0, integral_sub hi2 hi1, integral_const_mul,
    hm2, hm1, integral_maternMixingDensity_Ioi hν0]
  field_simp [hν1.ne', hν2.ne']; ring

private lemma abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |exp (-x) - exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx (le_of_not_ge hxy)
  have hdiff : exp (-x) - exp (-y) = exp (-x) * (1 - exp (-(y - x))) := by
    rw [mul_sub, mul_one, ← exp_add]; congr 2; ring
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))),
    abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, hdiff]
  calc exp (-x) * (1 - exp (-(y - x)))
      ≤ 1 * (y - x) := mul_le_mul (exp_le_one_iff.mpr (by linarith))
        (by linarith [add_one_le_exp (-(y - x))])
        (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) zero_le_one
    _ = y - x := one_mul _

/-- Quantitative Gaussian-limit error bound for `Real.maternProfile`: for `2 < ν`, `0 < δ`,
and every `r : ℝ`, `|maternProfile ν r - exp (-(r ^ 2 / 2))|` is at most
`r ^ 2 * (δ + (ν + 2) / (4 * (ν - 1) * (ν - 2)) / δ)`. -/
theorem abs_maternProfile_sub_exp_le {ν δ : ℝ} (hν : 2 < ν) (hδ : 0 < δ) (r : ℝ) :
    |maternProfile ν r - exp (-(r ^ 2 / 2))| ≤
      r ^ 2 * (δ + (ν + 2) / (4 * (ν - 1) * (ν - 2)) / δ) := by
  have hν0 : 0 < ν := by linarith
  have hexp_int :
      exp (-(r ^ 2 / 2)) =
        ∫ a in Ioi (0 : ℝ), exp (-((1 / 2 : ℝ) * r ^ 2)) * maternMixingDensity ν a := by
    rw [integral_const_mul, integral_maternMixingDensity_Ioi hν0, mul_one]; congr 1; ring
  have hi_exp := integrableOn_exp_neg_mul_maternMixingDensity_Ioi ν r
  have hi_c := (integrableOn_maternMixingDensity_Ioi ν).const_mul (exp (-((1 / 2 : ℝ) * r ^ 2)))
  have hi_diff :
      IntegrableOn
        (fun a : ℝ ↦ (exp (-a * r ^ 2) - exp (-((1 / 2 : ℝ) * r ^ 2))) * maternMixingDensity ν a)
        (Ioi 0) :=
    (hi_exp.sub hi_c).congr_fun (fun a _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hdiff :
      maternProfile ν r - exp (-(r ^ 2 / 2)) =
        ∫ a in Ioi (0 : ℝ),
          (exp (-a * r ^ 2) - exp (-((1 / 2 : ℝ) * r ^ 2))) * maternMixingDensity ν a := by
    rw [maternProfile_eq_integral_exp_mul_maternMixingDensity hν0 r, hexp_int,
      ← integral_sub hi_exp hi_c]
    exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by ring
  have hi1 := (integrableOn_maternMixingDensity_Ioi ν).const_mul (r ^ 2 * δ)
  have hi2 := (integrableOn_sub_half_sq_mul_maternMixingDensity_Ioi hν).const_mul (r ^ 2 / δ)
  have hi_maj :
      IntegrableOn
        (fun a : ℝ ↦ r ^ 2 * (δ + (a - 1 / 2) ^ 2 / δ) * maternMixingDensity ν a) (Ioi 0) :=
    IntegrableOn.congr_fun (hi1.add hi2) (fun a _ ↦ by dsimp only [Pi.add_apply]; ring)
      measurableSet_Ioi
  have hmono :
      ∫ a in Ioi (0 : ℝ),
          ‖(exp (-a * r ^ 2) - exp (-((1 / 2 : ℝ) * r ^ 2))) * maternMixingDensity ν a‖ ≤
        ∫ a in Ioi (0 : ℝ), r ^ 2 * (δ + (a - 1 / 2) ^ 2 / δ) * maternMixingDensity ν a := by
    refine setIntegral_mono_on hi_diff.norm hi_maj measurableSet_Ioi fun a (ha : 0 < a) ↦ ?_
    have hlip : |exp (-a * r ^ 2) - exp (-((1 / 2 : ℝ) * r ^ 2))| ≤ r ^ 2 * |a - 1 / 2| := by
      rw [show -a * r ^ 2 = -(a * r ^ 2) by ring]
      calc |exp (-(a * r ^ 2)) - exp (-((1 / 2 : ℝ) * r ^ 2))|
          ≤ |a * r ^ 2 - (1 / 2 : ℝ) * r ^ 2| :=
            abs_exp_neg_sub_exp_neg_le (mul_nonneg ha.le (sq_nonneg r))
              (mul_nonneg (by positivity) (sq_nonneg r))
        _ = r ^ 2 * |a - 1 / 2| := by
          rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg r), mul_comm]
    have hcheb : |a - 1 / 2| ≤ δ + (a - 1 / 2) ^ 2 / δ := by
      rcases le_or_gt |a - 1 / 2| δ with hle | hlt
      · linarith [div_nonneg (sq_nonneg (a - 1 / 2)) hδ.le]
      · have hsq : |a - 1 / 2| * δ ≤ (a - 1 / 2) ^ 2 := by
          simpa [← sq, sq_abs] using mul_le_mul_of_nonneg_left hlt.le (abs_nonneg (a - 1 / 2))
        linarith [(le_div_iff₀ hδ).mpr hsq]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (maternMixingDensity_nonneg ν a)]
    exact mul_le_mul_of_nonneg_right
      (hlip.trans (mul_le_mul_of_nonneg_left hcheb (sq_nonneg r))) (maternMixingDensity_nonneg ν a)
  have heval :
      ∫ a in Ioi (0 : ℝ), r ^ 2 * (δ + (a - 1 / 2) ^ 2 / δ) * maternMixingDensity ν a =
        r ^ 2 * (δ + (ν + 2) / (4 * (ν - 1) * (ν - 2)) / δ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun a _ ↦ by ring :
        EqOn (fun a ↦ r ^ 2 * (δ + (a - 1 / 2) ^ 2 / δ) * maternMixingDensity ν a)
          (fun a ↦ (r ^ 2 * δ) * maternMixingDensity ν a +
            (r ^ 2 / δ) * ((a - 1 / 2) ^ 2 * maternMixingDensity ν a)) (Ioi 0)),
      integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      integral_maternMixingDensity_Ioi hν0, integral_sub_half_sq_mul_maternMixingDensity_Ioi hν]
    ring
  rw [hdiff, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (hmono.trans_eq heval)

/-- **Gaussian covariance limit of `Real.maternProfile`**: for every `r : ℝ`,
`maternProfile ν r → exp (-(r ^ 2 / 2))` as `ν → +∞`. -/
theorem tendsto_maternProfile_atTop (r : ℝ) :
    Tendsto (fun ν : ℝ ↦ maternProfile ν r) atTop (𝓝 (exp (-(r ^ 2 / 2)))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * (r ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨max 4 (4 * (r ^ 2 + 1) / (δ * ε) + 1), fun ν hν ↦ ?_⟩
  have h4 : 4 ≤ ν := (le_max_left _ _).trans hν
  have hN2 : 4 * (r ^ 2 + 1) / (δ * ε) + 1 ≤ ν := (le_max_right _ _).trans hν
  have hquad : (ν + 2) / (4 * (ν - 1) * (ν - 2)) ≤ 2 / ν := by
    have hle_den : ν ^ 2 ≤ 4 * (ν - 1) * (ν - 2) := by nlinarith
    calc (ν + 2) / (4 * (ν - 1) * (ν - 2))
        ≤ (2 * ν) / ν ^ 2 := div_le_div₀ (by positivity) (by linarith) (by positivity) hle_den
      _ = 2 / ν := by field_simp [(by linarith : ν ≠ 0)]
  have hinv : (ν + 2) / (4 * (ν - 1) * (ν - 2)) / δ < δ := by
    have hpos_de : 0 < δ * ε := mul_pos hδ hε
    have hmul := mul_lt_mul_of_pos_right (by linarith : 4 * (r ^ 2 + 1) / (δ * ε) < ν) hpos_de
    have hde : δ * ε = 2 * (r ^ 2 + 1) * δ ^ 2 := by
      dsimp only [δ]; field_simp [(by positivity : (r ^ 2 + 1) ≠ 0)]
    rw [div_mul_cancel₀ _ hpos_de.ne', hde] at hmul
    have hlt2 : 2 / ν < δ ^ 2 := (div_lt_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg r])
    have hle := div_le_div_of_nonneg_right hquad hδ.le
    rw [div_lt_iff₀ hδ]
    linarith [mul_lt_mul_of_pos_right hlt2 hδ, show δ ^ 2 * δ = δ * δ ^ 2 by ring]
  have htot : r ^ 2 * (δ + (ν + 2) / (4 * (ν - 1) * (ν - 2)) / δ) < ε := by
    have hden_pos : 0 < 4 * (ν - 1) * (ν - 2) := by nlinarith
    calc r ^ 2 * (δ + (ν + 2) / (4 * (ν - 1) * (ν - 2)) / δ)
        ≤ (r ^ 2 + 1) * (δ + (ν + 2) / (4 * (ν - 1) * (ν - 2)) / δ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < (r ^ 2 + 1) * (2 * δ) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := by dsimp only [δ]; field_simp [(by positivity : (r ^ 2 + 1) ≠ 0)]
  rw [Real.dist_eq]
  exact (abs_maternProfile_sub_exp_le (by linarith : 2 < ν) hδ r).trans_lt htot

/-- **Gaussian covariance limit of `Real.maternCov`**: for every `σSq : ℝ`, `0 < ξ`, and `r : ℝ`,
`maternCov σSq ν ξ r → σSq * exp (-(1 / 2) * (r ^ 2 / ξ ^ 2))` as `ν → +∞`. -/
theorem tendsto_maternCov_atTop (σSq : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    Tendsto (fun ν : ℝ ↦ maternCov σSq ν ξ r) atTop
      (𝓝 (σSq * exp (-(1 / 2) * (r ^ 2 / ξ ^ 2)))) := by
  have heq : (-(1 / 2 : ℝ) * (r ^ 2 / ξ ^ 2)) = -((r / ξ) ^ 2 / 2) := by
    field_simp [hξ.ne']
  rw [heq]
  simpa only [maternCov_def] using (tendsto_maternProfile_atTop (r / ξ)).const_mul σSq

end Real

end
