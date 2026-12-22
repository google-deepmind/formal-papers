module

public import PaperLib.NumericalAnalysis.TimeIntegration.ChebyshevStabilized
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Damped Chebyshev Stage Recurrences, Vector-Space Iteration, and Uniform Consistency

General vector-space theory for damped Runge–Kutta–Chebyshev (RKC) stage recurrences, stage
abscissas, closed-form forced three-term Chebyshev recurrences, and uniform-in-stage first-order
local consistency on normed and Banach spaces.

## Main declarations

* `NumericalAnalysis.rkcCoeffMu`, `NumericalAnalysis.rkcForcedIter`,
  `NumericalAnalysis.rkc_forced_recurrence_eq`: unified forcing coefficients
  `μ̃₁ = ω₁ / ω₀` (`μ̃_j = μ_j` for `j ≥ 2`), forced three-term damped Chebyshev recurrence over
  arbitrary real vector spaces, and closed-form second-kind Chebyshev representation
  `d_j = ∑_{k=1}^j (T_k(ω₀) / T_j(ω₀)) U_{j-k}(ω₀) r_k` (with `b_j = 1 / T_j(ω₀)`).
* `NumericalAnalysis.rkcStageC`, `NumericalAnalysis.rkcStageWeight`: RKC stage abscissas `c_j`
  satisfying `0 = c₀ ≤ c_j ≤ c_s = 1` for `j ≤ s`, and strictly positive quadrature weights
  `w_{j,k} = (T_k(ω₀) / T_j(ω₀)) U_{j-k}(ω₀) μ̃_k` summing to `c_j` (`1` at `j = s`).
* `NumericalAnalysis.rkcStageIter`, `NumericalAnalysis.rkcStageIter_sub_eq_sum`,
  `NumericalAnalysis.rkcPhi`, `NumericalAnalysis.rkcStageIter_affine`: general real vector-space
  RKC stage iteration, exact stage-weight residual formula, continuous difference quotient
  `Φ_s^ε(z) = (R_s^ε(z) - 1) / z` (`Φ_s^ε(0) = 1` for `s ≥ 1`), and exact affine response
  formula `R_s^ε(h λ) y + h Φ_s^ε(h λ) b`.
* `NumericalAnalysis.norm_rkcStageIter_sub_le`,
  `NumericalAnalysis.norm_rkcStageIter_sub_euler_le`,
  `NumericalAnalysis.flowOfLipschitz_mem_closedBall_of_bound`,
  `NumericalAnalysis.norm_flowOfLipschitz_sub_le_of_ball`,
  `NumericalAnalysis.norm_localTruncationDefect_rkcStageIter_le`: uniform-in-`s` stage ball
  radius bound, `O(h²)` Euler comparison, local closed-ball flow invariance, and `O(h²)` local
  truncation defect relative to the exact autonomous ODE flow.

## References

* Giacomo Rosilho de Souza, Marcus J. Grote, Simone Pezzuto, Rolf Krause, *Explicit stabilized
  multirate methods for the monodomain model in cardiac electrophysiology*, arXiv:2401.01745
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

open MeasureTheory Polynomial Polynomial.Chebyshev

/-! ### Forced Three-Term Chebyshev Recurrence and Stage Abscissas -/

section StageCoeffs

/-- Unified RKC stage forcing coefficients: `0` at `j = 0`, `ω₁ / ω₀` at `j = 1`, and
`rkcMu s ε j` for `j ≥ 2`. -/
@[expose]
noncomputable def rkcCoeffMu (s : ℕ) (ε : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then rkcOmegaOne s ε / rkcOmegaZero s ε else rkcMu s ε j

/-- Definitional unfolding of `NumericalAnalysis.rkcCoeffMu`. -/
theorem rkcCoeffMu_def (s : ℕ) (ε : ℝ) (j : ℕ) :
    rkcCoeffMu s ε j =
      if j = 0 then 0 else if j = 1 then rkcOmegaOne s ε / rkcOmegaZero s ε else rkcMu s ε j :=
  rfl

/-- At `j = 0`, `rkcCoeffMu s ε 0 = 0`. -/
@[simp, grind =]
theorem rkcCoeffMu_zero (s : ℕ) (ε : ℝ) : rkcCoeffMu s ε 0 = 0 := by
  simp [rkcCoeffMu_def]

/-- At `j = 1`, `rkcCoeffMu s ε 1 = ω₁(s, ε) / ω₀(s, ε)`. -/
@[simp, grind =]
theorem rkcCoeffMu_one (s : ℕ) (ε : ℝ) :
    rkcCoeffMu s ε 1 = rkcOmegaOne s ε / rkcOmegaZero s ε := by
  simp [rkcCoeffMu_def]

/-- For `j ≥ 2`, `rkcCoeffMu s ε j = rkcMu s ε j`. -/
theorem rkcCoeffMu_of_two_le (s : ℕ) (ε : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    rkcCoeffMu s ε j = rkcMu s ε j := by
  have hj0 : j ≠ 0 := by omega
  have hj1 : j ≠ 1 := by omega
  simp [rkcCoeffMu_def, hj0, hj1]

/-- Strict positivity of `rkcCoeffMu s ε j` for `s ≥ 1`, `ε ≥ 0`, and `j ≥ 1`. -/
theorem rkcCoeffMu_pos {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ} (hj : 1 ≤ j) :
    0 < rkcCoeffMu s ε j := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · rw [rkcCoeffMu_one]
    exact div_pos (rkcOmegaOne_pos hs hε) (rkcOmegaZero_pos s hε)
  · rw [rkcCoeffMu_of_two_le s ε hj2, rkcMu_def]
    have hω0 : 1 ≤ rkcOmegaZero s ε := one_le_rkcOmegaZero s hε
    have hω1 : 0 < rkcOmegaOne s ε := rkcOmegaOne_pos hs hε
    have hT1 : 0 < (T ℝ (j - 1 : ℕ)).eval (rkcOmegaZero s ε) :=
      lt_of_lt_of_le zero_lt_one (one_le_eval_T_real _ hω0)
    have hT2 : 0 < (T ℝ j).eval (rkcOmegaZero s ε) :=
      lt_of_lt_of_le zero_lt_one (one_le_eval_T_real _ hω0)
    exact div_pos (mul_pos (mul_pos two_pos hω1) hT1) hT2

/-- Nonnegativity of `rkcCoeffMu s ε j` for `s ≥ 1` and `ε ≥ 0`. -/
theorem rkcCoeffMu_nonneg {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) (j : ℕ) :
    0 ≤ rkcCoeffMu s ε j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · exact (rkcCoeffMu_pos hs hε hj).le

/-- Forced three-term damped Chebyshev recurrence in a real vector space `E`:
`d 0 = 0`, `d 1 = r 1`, and `d (j + 2) = ν_{j+2} • d (j + 1) + κ_{j+2} • d j + r (j + 2)`. -/
@[expose]
noncomputable def rkcForcedIter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (ε : ℝ) (r : ℕ → E) : ℕ → E
  | 0 => 0
  | 1 => r 1
  | j + 2 =>
      rkcNu s ε (j + 2) • rkcForcedIter s ε r (j + 1) +
        rkcKappa s ε (j + 2) • rkcForcedIter s ε r j + r (j + 2)

/-- Definitional unfolding of `NumericalAnalysis.rkcForcedIter` at `j = 0`. -/
@[simp, grind =]
theorem rkcForcedIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (ε : ℝ) (r : ℕ → E) : rkcForcedIter s ε r 0 = 0 := rfl

/-- Definitional unfolding of `NumericalAnalysis.rkcForcedIter` at `j = 1`. -/
@[simp, grind =]
theorem rkcForcedIter_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (ε : ℝ) (r : ℕ → E) : rkcForcedIter s ε r 1 = r 1 := rfl

/-- Definitional recurrence equation for `NumericalAnalysis.rkcForcedIter` at `j + 2`. -/
@[simp, grind =]
theorem rkcForcedIter_add_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (ε : ℝ) (r : ℕ → E) (j : ℕ) :
    rkcForcedIter s ε r (j + 2) =
      rkcNu s ε (j + 2) • rkcForcedIter s ε r (j + 1) +
        rkcKappa s ε (j + 2) • rkcForcedIter s ε r j + r (j + 2) := rfl

/-- Definitional unfolding lemma for `NumericalAnalysis.rkcForcedIter`. -/
theorem rkcForcedIter_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (ε : ℝ) (r : ℕ → E) (j : ℕ) :
    rkcForcedIter s ε r j =
      match j with
      | 0 => 0
      | 1 => r 1
      | k + 2 =>
          rkcNu s ε (k + 2) • rkcForcedIter s ε r (k + 1) +
            rkcKappa s ε (k + 2) • rkcForcedIter s ε r k + r (k + 2) := by
  cases j with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Closed-form second-kind Chebyshev solution of any forced three-term damped RKC recurrence
over a real vector space `E` (`ε ≥ 0`):
`d j = ∑ k ∈ Finset.Icc 1 j, (T_k(ω₀) / T_j(ω₀) * U_{j - k}(ω₀)) • r k`. -/
theorem rkc_forced_recurrence_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (r d : ℕ → E) (hd0 : d 0 = 0) (hd1 : d 1 = r 1)
    (hrec : ∀ j, 2 ≤ j →
      d j = rkcNu s ε j • d (j - 1) + rkcKappa s ε j • d (j - 2) + r j) :
    ∀ j : ℕ,
      d j =
        ∑ k ∈ Finset.Icc 1 j,
          (((T ℝ k).eval (rkcOmegaZero s ε) / (T ℝ j).eval (rkcOmegaZero s ε)) *
            (U ℝ ((j : ℤ) - (k : ℤ))).eval (rkcOmegaZero s ε)) • r k := by
  set ω₀ := rkcOmegaZero s ε with hω₀_def
  have hω₀_ge : 1 ≤ ω₀ := one_le_rkcOmegaZero s hε
  have hT_ne : ∀ n : ℕ, (T ℝ n).eval ω₀ ≠ 0 := fun n ↦
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_eval_T_real n hω₀_ge))
  have hscaled : ∀ j : ℕ,
      (T ℝ j).eval ω₀ • d j =
        ∑ k ∈ Finset.Icc 1 j,
          ((T ℝ k).eval ω₀ * (U ℝ ((j : ℤ) - (k : ℤ))).eval ω₀) • r k := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => simp [hd0]
    | one =>
      simp only [hd1, Nat.cast_one, T_one, eval_X, Finset.Icc_self, Finset.sum_singleton,
        sub_self, U_zero, eval_one, mul_one]
    | more m ih0 ih1 =>
      have hstep := hrec (m + 2) (by omega)
      simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at hstep
      have hT1 := hT_ne (m + 1)
      have hTm := hT_ne m
      have hmul := congrArg ((T ℝ (m + 2 : ℕ)).eval ω₀ • ·) hstep
      rw [smul_add, smul_add, smul_smul, smul_smul, rkcNu_def, rkcKappa_def, ← hω₀_def] at hmul
      simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at hmul
      have hc1 :
          (T ℝ (m + 2 : ℕ)).eval ω₀ *
              (2 * ω₀ * (T ℝ (m + 1 : ℕ)).eval ω₀ / (T ℝ (m + 2 : ℕ)).eval ω₀) =
            2 * ω₀ * (T ℝ (m + 1 : ℕ)).eval ω₀ :=
        mul_div_cancel₀ _ (hT_ne (m + 2))
      have hc2 :
          (T ℝ (m + 2 : ℕ)).eval ω₀ * -((T ℝ m).eval ω₀ / (T ℝ (m + 2 : ℕ)).eval ω₀) =
            -(T ℝ m).eval ω₀ := by
        rw [mul_neg, mul_div_cancel₀ _ (hT_ne (m + 2))]
      rw [hc1, hc2, mul_smul, neg_smul, ih1, ih0, Finset.smul_sum] at hmul
      have hIcc_m2 : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hIcc_m1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc_m1, Finset.sum_insert (by simp)] at hmul
      rw [hIcc_m2, Finset.sum_insert (by simp), hIcc_m1, Finset.sum_insert (by simp)]
      have hlast :
          (T ℝ (m + 2 : ℕ)).eval ω₀ * (U ℝ (((m + 2 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ))).eval ω₀ =
            (T ℝ (m + 2 : ℕ)).eval ω₀ := by
        simp
      rw [hmul, hlast]
      have hsplit :
          (∑ k ∈ Finset.Icc 1 m,
              (2 * ω₀) • ((T ℝ k).eval ω₀ * (U ℝ ((m + 1 : ℤ) - (k : ℤ))).eval ω₀) • r k) +
            -(∑ k ∈ Finset.Icc 1 m,
                ((T ℝ k).eval ω₀ * (U ℝ ((m : ℤ) - (k : ℤ))).eval ω₀) • r k) =
            ∑ k ∈ Finset.Icc 1 m,
              ((T ℝ k).eval ω₀ * (U ℝ (((m + 2 : ℕ) : ℤ) - (k : ℤ))).eval ω₀) • r k := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [smul_smul, ← neg_smul, ← add_smul]
        congr 1
        have hUrec := congr_arg (Polynomial.eval ω₀) (U_add_two ℝ ((m : ℤ) - (k : ℤ)))
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hUrec
        have h1 : (m : ℤ) - (k : ℤ) + 1 = (m + 1 : ℤ) - (k : ℤ) := by omega
        have h2 : (m : ℤ) - (k : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) - (k : ℤ) := by omega
        rw [h1, h2] at hUrec
        rw [hUrec]
        ring
      have hU1 : (U ℝ (((m + 2 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ))).eval ω₀ = 2 * ω₀ := by
        have : (((m + 2 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) = 1 := by omega
        rw [this, U_one, eval_mul, eval_ofNat, eval_X]
      have hU0 : (U ℝ ((m + 1 : ℤ) - ((m + 1 : ℕ) : ℤ))).eval ω₀ = 1 := by
        have : ((m + 1 : ℤ) - ((m + 1 : ℕ) : ℤ)) = 0 := by omega
        rw [this, U_zero, eval_one]
      have hU1_m1 :
          ((T ℝ (m + 1 : ℕ)).eval ω₀ *
              (U ℝ (((m + 2 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ))).eval ω₀) • r (m + 1) =
            (2 * ω₀) •
              ((T ℝ (m + 1 : ℕ)).eval ω₀ *
                (U ℝ ((m + 1 : ℤ) - ((m + 1 : ℕ) : ℤ))).eval ω₀) • r (m + 1) := by
        rw [hU1, hU0, smul_smul]
        ring_nf
      have hm_eq :
          ((2 * ω₀) •
                ((T ℝ (m + 1 : ℕ)).eval ω₀ *
                  (U ℝ ((m + 1 : ℤ) - ((m + 1 : ℕ) : ℤ))).eval ω₀) • r (m + 1) +
              ∑ k ∈ Finset.Icc 1 m,
                (2 * ω₀) •
                  ((T ℝ k).eval ω₀ * (U ℝ ((m + 1 : ℤ) - (k : ℤ))).eval ω₀) • r k) +
            -(∑ k ∈ Finset.Icc 1 m,
                ((T ℝ k).eval ω₀ * (U ℝ ((m : ℤ) - (k : ℤ))).eval ω₀) • r k) +
            (T ℝ (m + 2 : ℕ)).eval ω₀ • r (m + 2) =
          (T ℝ (m + 2 : ℕ)).eval ω₀ • r (m + 2) +
            (((T ℝ (m + 1 : ℕ)).eval ω₀ *
                (U ℝ (((m + 2 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ))).eval ω₀) • r (m + 1) +
              ∑ k ∈ Finset.Icc 1 m,
                ((T ℝ k).eval ω₀ * (U ℝ (((m + 2 : ℕ) : ℤ) - (k : ℤ))).eval ω₀) • r k) := by
        rw [← hU1_m1]
        have heq := congrArg (· + (T ℝ (m + 2 : ℕ)).eval ω₀ • r (m + 2))
          (congrArg ((((T ℝ (m + 1 : ℕ)).eval ω₀ *
            (U ℝ (((m + 2 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ))).eval ω₀) • r (m + 1)) + ·) hsplit)
        abel_nf at heq ⊢
        exact heq
      convert hm_eq using 1
      push_cast
      rfl
  intro j
  have hsj := congrArg (((T ℝ j).eval ω₀)⁻¹ • ·) (hscaled j)
  rw [smul_smul, inv_mul_cancel₀ (hT_ne j), one_smul, Finset.smul_sum] at hsj
  rw [hsj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]
  congr 1
  ring

/-- Stage abscissa sequence `c_j` of the `s`-stage damped RKC method defined recursively via
`c₀ = 0`, `c₁ = ω₁ / ω₀`, and `c_{j+2} = ν_{j+2} c_{j+1} + κ_{j+2} c_j + μ_{j+2}`. -/
@[expose]
noncomputable def rkcStageC (s : ℕ) (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => rkcOmegaOne s ε / rkcOmegaZero s ε
  | j + 2 =>
      rkcNu s ε (j + 2) * rkcStageC s ε (j + 1) +
        rkcKappa s ε (j + 2) * rkcStageC s ε j + rkcMu s ε (j + 2)

/-- At `j = 0`, `rkcStageC s ε 0 = 0`. -/
@[simp, grind =]
theorem rkcStageC_zero (s : ℕ) (ε : ℝ) : rkcStageC s ε 0 = 0 := rfl

/-- At `j = 1`, `rkcStageC s ε 1 = ω₁(s, ε) / ω₀(s, ε)`. -/
@[simp, grind =]
theorem rkcStageC_one (s : ℕ) (ε : ℝ) :
    rkcStageC s ε 1 = rkcOmegaOne s ε / rkcOmegaZero s ε := rfl

/-- Three-term recurrence for `rkcStageC` at `j + 2`. -/
@[simp, grind =]
theorem rkcStageC_add_two (s : ℕ) (ε : ℝ) (j : ℕ) :
    rkcStageC s ε (j + 2) =
      rkcNu s ε (j + 2) * rkcStageC s ε (j + 1) +
        rkcKappa s ε (j + 2) * rkcStageC s ε j + rkcMu s ε (j + 2) := rfl

/-- Definitional unfolding of `NumericalAnalysis.rkcStageC`. -/
theorem rkcStageC_def (s : ℕ) (ε : ℝ) (j : ℕ) :
    rkcStageC s ε j =
      match j with
      | 0 => 0
      | 1 => rkcOmegaOne s ε / rkcOmegaZero s ε
      | k + 2 =>
          rkcNu s ε (k + 2) * rkcStageC s ε (k + 1) +
            rkcKappa s ε (k + 2) * rkcStageC s ε k + rkcMu s ε (k + 2) := by
  cases j with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Closed-form derivative ratio formula for stage abscissas (`ε ≥ 0`):
`rkcStageC s ε j = ω₁(s, ε) * T_j'(ω₀(s, ε)) / T_j(ω₀(s, ε))`. -/
theorem rkcStageC_eq_deriv_ratio (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (j : ℕ) :
    rkcStageC s ε j =
      rkcOmegaOne s ε * (Polynomial.derivative (T ℝ j)).eval (rkcOmegaZero s ε) /
        (T ℝ j).eval (rkcOmegaZero s ε) := by
  set ω₀ := rkcOmegaZero s ε with hω₀_def
  set ω₁ := rkcOmegaOne s ε with hω₁_def
  have hω₀_ge : 1 ≤ ω₀ := one_le_rkcOmegaZero s hε
  have hT_ne : ∀ n : ℕ, (T ℝ n).eval ω₀ ≠ 0 := fun n ↦
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_eval_T_real n hω₀_ge))
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp [hω₀_def, hω₁_def]
  | more m ih0 ih1 =>
    rw [rkcStageC_add_two, ih0, ih1, rkcNu_def, rkcKappa_def, rkcMu_def, ← hω₀_def, ← hω₁_def]
    simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
    have hTm := hT_ne m
    have hTm1 := hT_ne (m + 1)
    have hTm2 := hT_ne (m + 2)
    have hTrec := congr_arg (Polynomial.eval ω₀)
      (congr_arg Polynomial.derivative (T_add_two ℝ (m : ℤ)))
    simp only [derivative_sub, derivative_mul, derivative_ofNat, derivative_X, zero_mul,
      zero_add, eval_sub, eval_add, eval_mul, eval_one, eval_ofNat, eval_X] at hTrec
    have hm1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
    have hm2 : (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) := by omega
    rw [hm1, hm2] at hTrec
    field_simp [hTm, hTm1, hTm2]
    rw [hTrec]
    ring

/-- Consistency of the final RKC stage abscissa: `rkcStageC s ε s = 1` for `s ≥ 1`, `ε ≥ 0`. -/
@[simp, grind =]
theorem rkcStageC_self {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) : rkcStageC s ε s = 1 := by
  rw [rkcStageC_eq_deriv_ratio s hε s, rkcOmegaOne_def]
  have hω₀ : 1 ≤ rkcOmegaZero s ε := one_le_rkcOmegaZero s hε
  have hTne : (T ℝ s).eval (rkcOmegaZero s ε) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_eval_T_real s hω₀))
  have hdne : (Polynomial.derivative (T ℝ s)).eval (rkcOmegaZero s ε) ≠ 0 :=
    ne_of_gt (eval_derivative_T_real_pos_of_one_le hs hω₀)
  field_simp [hTne, hdne]

/-- Nonnegativity of `rkcStageC s ε j` for `s ≥ 1` and `ε ≥ 0`. -/
theorem rkcStageC_nonneg {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) (j : ℕ) :
    0 ≤ rkcStageC s ε j := by
  rw [rkcStageC_eq_deriv_ratio s hε j]
  have hω₀ : 1 ≤ rkcOmegaZero s ε := one_le_rkcOmegaZero s hε
  have hTpos : 0 < (T ℝ j).eval (rkcOmegaZero s ε) :=
    lt_of_lt_of_le zero_lt_one (one_le_eval_T_real j hω₀)
  have hdnonneg : 0 ≤ (Polynomial.derivative (T ℝ j)).eval (rkcOmegaZero s ε) :=
    le_trans (sq_nonneg _) (eval_derivative_T_real_ge_sq_of_one_le j hω₀)
  exact div_nonneg (mul_nonneg (rkcOmegaOne_pos hs hε).le hdnonneg) hTpos.le

private lemma tanh_mono_nonneg : MonotoneOn Real.tanh (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    exact (Real.continuous_sinh.div Real.continuous_cosh fun x ↦
      ne_of_gt (Real.cosh_pos x)).continuousOn
  · have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    exact ((Real.differentiable_sinh.div Real.differentiable_cosh fun x ↦
      ne_of_gt (Real.cosh_pos x))).differentiableOn
  · intro x _
    have hd : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
      have h := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x)
        (ne_of_gt (Real.cosh_pos x))
      have heq : (fun y ↦ Real.sinh y / Real.cosh y) = Real.tanh :=
        funext fun y ↦ (Real.tanh_eq_sinh_div_cosh y).symm
      rw [heq] at h
      convert h using 1
      have hcs : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
        simpa only [sq] using Real.cosh_sq_sub_sinh_sq x
      rw [hcs]
    rw [hd.deriv]
    positivity

/-- Monotonicity of RKC stage abscissas: `j ≤ k → rkcStageC s ε j ≤ rkcStageC s ε k`
whenever `s ≥ 1` and `ε ≥ 0`. -/
theorem rkcStageC_mono {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    Monotone (rkcStageC s ε) := by
  intro j k hjk
  by_cases hj : j = 0
  · subst hj; rw [rkcStageC_zero]; exact rkcStageC_nonneg hs hε k
  · have hk : k ≠ 0 := by omega
    rw [rkcStageC_eq_deriv_ratio s hε j, rkcStageC_eq_deriv_ratio s hε k]
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · simp only [rkcOmegaZero_zero_damping, T_eval_one, derivative_T_eval_one, Int.cast_natCast,
        div_one]
      refine mul_le_mul_of_nonneg_left ?_ (rkcOmegaOne_pos hs le_rfl).le
      exact pow_le_pow_left₀ (Nat.cast_nonneg j) (Nat.cast_le.mpr hjk) 2
    · set ω₀ := rkcOmegaZero s ε
      have hω₀_gt : 1 < ω₀ := one_lt_rkcOmegaZero hs hε_pos
      set θ := Real.arcosh ω₀
      have hθ_pos : 0 < θ := Real.arcosh_pos hω₀_gt
      have hcosh : Real.cosh θ = ω₀ := Real.cosh_arcosh hω₀_gt.le
      have hsh_pos : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ_pos
      have hratio : ∀ n : ℕ, 1 ≤ n →
          (Polynomial.derivative (T ℝ n)).eval ω₀ / (T ℝ n).eval ω₀ =
            (n : ℝ) * Real.tanh ((n : ℝ) * θ) / Real.sinh θ := by
        intro n hn
        rw [T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast]
        have hcast : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        have hT : (T ℝ n).eval ω₀ = Real.cosh ((n : ℝ) * θ) := by
          rw [← hcosh, T_real_cosh, Int.cast_natCast]
        have hU_mul : (U ℝ (n - 1 : ℕ)).eval ω₀ * Real.sinh θ = Real.sinh ((n : ℝ) * θ) := by
          have h := U_real_cosh θ ((n - 1 : ℕ) : ℤ)
          rw [hcosh, Int.cast_natCast] at h
          have hadd : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
            have : n - 1 + 1 = n := Nat.sub_add_cancel hn
            exact_mod_cast this
          rwa [hadd] at h
        have hU : (U ℝ (n - 1 : ℕ)).eval ω₀ = Real.sinh ((n : ℝ) * θ) / Real.sinh θ :=
          eq_div_of_mul_eq hsh_pos.ne' hU_mul
        rw [hT, hU, Real.tanh_eq_sinh_div_cosh]
        ring
      rw [mul_div_assoc, mul_div_assoc, hratio j (by omega), hratio k (by omega)]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hsh_pos.le)
        (rkcOmegaOne_pos hs hε).le
      have hjt_nonneg : 0 ≤ (j : ℝ) * θ := mul_nonneg (Nat.cast_nonneg j) hθ_pos.le
      have hkt_nonneg : 0 ≤ (k : ℝ) * θ := mul_nonneg (Nat.cast_nonneg k) hθ_pos.le
      have htanh_le : Real.tanh ((j : ℝ) * θ) ≤ Real.tanh ((k : ℝ) * θ) :=
        tanh_mono_nonneg hjt_nonneg hkt_nonneg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk)
          hθ_pos.le)
      have htanh_nn : 0 ≤ Real.tanh ((j : ℝ) * θ) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr hjt_nonneg) (Real.cosh_pos _).le
      exact mul_le_mul (Nat.cast_le.mpr hjk) htanh_le htanh_nn (Nat.cast_nonneg k)

/-- Upper bound `rkcStageC s ε j ≤ 1` for all `j ≤ s`, `s ≥ 1`, `ε ≥ 0`. -/
theorem rkcStageC_le_one {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ} (hj : j ≤ s) :
    rkcStageC s ε j ≤ 1 :=
  (rkcStageC_mono hs hε hj).trans_eq (rkcStageC_self hs hε)

/-- Forced-recurrence quadrature weight
`w_{j, k} = (T_k(ω₀) / T_j(ω₀)) U_{j - k}(ω₀) μ̃_k` (with `b_j = 1 / T_j(ω₀)`,
`w_{j, k} = (b_j / b_k) U_{j - k}(ω₀) μ̃_k`) of the `s`-stage damped RKC method. -/
@[expose]
noncomputable def rkcStageWeight (s : ℕ) (ε : ℝ) (j k : ℕ) : ℝ :=
  ((T ℝ k).eval (rkcOmegaZero s ε) / (T ℝ j).eval (rkcOmegaZero s ε)) *
    (U ℝ ((j : ℤ) - (k : ℤ))).eval (rkcOmegaZero s ε) * rkcCoeffMu s ε k

/-- Definitional unfolding of `NumericalAnalysis.rkcStageWeight`. -/
theorem rkcStageWeight_def (s : ℕ) (ε : ℝ) (j k : ℕ) :
    rkcStageWeight s ε j k =
      ((T ℝ k).eval (rkcOmegaZero s ε) / (T ℝ j).eval (rkcOmegaZero s ε)) *
        (U ℝ ((j : ℤ) - (k : ℤ))).eval (rkcOmegaZero s ε) * rkcCoeffMu s ε k :=
  rfl

/-- Strict positivity of `rkcStageWeight s ε j k` for `1 ≤ k ≤ j`, `s ≥ 1`, `ε ≥ 0`. -/
theorem rkcStageWeight_pos {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) {j k : ℕ}
    (hk1 : 1 ≤ k) (hkj : k ≤ j) : 0 < rkcStageWeight s ε j k := by
  rw [rkcStageWeight_def]
  have hω₀ : 1 ≤ rkcOmegaZero s ε := one_le_rkcOmegaZero s hε
  have hTk : 0 < (T ℝ k).eval (rkcOmegaZero s ε) :=
    lt_of_lt_of_le zero_lt_one (one_le_eval_T_real k hω₀)
  have hTj : 0 < (T ℝ j).eval (rkcOmegaZero s ε) :=
    lt_of_lt_of_le zero_lt_one (one_le_eval_T_real j hω₀)
  have hcast : ((j : ℤ) - (k : ℤ)) = ((j - k : ℕ) : ℤ) := by omega
  have hU : 0 < (U ℝ ((j : ℤ) - (k : ℤ))).eval (rkcOmegaZero s ε) := by
    rw [hcast]
    exact eval_U_real_pos_of_one_le (j - k) hω₀
  exact mul_pos (mul_pos (div_pos hTk hTj) hU) (rkcCoeffMu_pos hs hε hk1)

/-- Nonnegativity of `rkcStageWeight s ε j k` for `k ≤ j`, `s ≥ 1`, `ε ≥ 0`. -/
theorem rkcStageWeight_nonneg {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) {j k : ℕ}
    (hkj : k ≤ j) : 0 ≤ rkcStageWeight s ε j k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [rkcStageWeight_def]
  · exact (rkcStageWeight_pos hs hε hk1 hkj).le

/-- Stage-abscissa sum identity: `∑ k ∈ Finset.Icc 1 j, rkcStageWeight s ε j k = rkcStageC s ε j`
for all `ε ≥ 0` and `j : ℕ`. -/
theorem sum_rkcStageWeight_eq_rkcStageC (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (j : ℕ) :
    ∑ k ∈ Finset.Icc 1 j, rkcStageWeight s ε j k = rkcStageC s ε j := by
  have h := rkc_forced_recurrence_eq (s := s) hε (rkcCoeffMu s ε) (rkcStageC s ε)
    (rkcStageC_zero s ε) (by rw [rkcStageC_one, rkcCoeffMu_one])
    (fun k hk ↦ by
      have hc := rkcStageC_add_two s ε (k - 2)
      have h1 : k - 2 + 2 = k := by omega
      have h2 : k - 2 + 1 = k - 1 := by omega
      rw [h1, h2] at hc
      rw [hc, rkcCoeffMu_of_two_le s ε hk]; simp [smul_eq_mul]) j
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rkcStageWeight_def, smul_eq_mul]

/-- Partition-of-unity sum of stage weights at the final stage `s ≥ 1`:
`∑ k ∈ Finset.Icc 1 s, rkcStageWeight s ε s k = 1`. -/
theorem sum_rkcStageWeight_eq_one {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ k ∈ Finset.Icc 1 s, rkcStageWeight s ε s k = 1 :=
  (sum_rkcStageWeight_eq_rkcStageC s hε s).trans (rkcStageC_self hs hε)

end StageCoeffs

/-! ### Vector-Space RKC Stage Iteration, Affine Formula, and Uniform Consistency -/

section StageIteration

/-- General real vector-space `s`-stage damped RKC stage iteration starting from `(t, y)` with
step size `h` and right-hand side `f : ℝ → E → E`. -/
@[expose]
noncomputable def rkcStageIter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (ε h : ℝ) (f : ℝ → E → E) (t : ℝ) (y : E) : ℕ → E
  | 0 => y
  | 1 => y + (rkcCoeffMu s ε 1 * h) • f t y
  | j + 2 =>
      rkcNu s ε (j + 2) • rkcStageIter s ε h f t y (j + 1) +
        rkcKappa s ε (j + 2) • rkcStageIter s ε h f t y j +
        (rkcMu s ε (j + 2) * h) •
          f (t + rkcStageC s ε (j + 1) * h) (rkcStageIter s ε h f t y (j + 1))

/-- At stage `0`, `rkcStageIter s ε h f t y 0 = y`. -/
@[simp, grind =]
theorem rkcStageIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (ε h : ℝ) (f : ℝ → E → E) (t : ℝ) (y : E) :
    rkcStageIter s ε h f t y 0 = y := rfl

/-- At stage `1`, `rkcStageIter s ε h f t y 1 = y + (rkcCoeffMu s ε 1 * h) • f t y`. -/
@[simp, grind =]
theorem rkcStageIter_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (ε h : ℝ) (f : ℝ → E → E) (t : ℝ) (y : E) :
    rkcStageIter s ε h f t y 1 = y + (rkcCoeffMu s ε 1 * h) • f t y := rfl

/-- Stage recurrence at `j + 2` for `rkcStageIter`. -/
@[simp, grind =]
theorem rkcStageIter_add_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (ε h : ℝ) (f : ℝ → E → E) (t : ℝ) (y : E) (j : ℕ) :
    rkcStageIter s ε h f t y (j + 2) =
      rkcNu s ε (j + 2) • rkcStageIter s ε h f t y (j + 1) +
        rkcKappa s ε (j + 2) • rkcStageIter s ε h f t y j +
        (rkcMu s ε (j + 2) * h) •
          f (t + rkcStageC s ε (j + 1) * h) (rkcStageIter s ε h f t y (j + 1)) := rfl

/-- Definitional unfolding of `NumericalAnalysis.rkcStageIter`. -/
theorem rkcStageIter_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (ε h : ℝ) (f : ℝ → E → E) (t : ℝ) (y : E) (j : ℕ) :
    rkcStageIter s ε h f t y j =
      match j with
      | 0 => y
      | 1 => y + (rkcCoeffMu s ε 1 * h) • f t y
      | k + 2 =>
          rkcNu s ε (k + 2) • rkcStageIter s ε h f t y (k + 1) +
            rkcKappa s ε (k + 2) • rkcStageIter s ε h f t y k +
            (rkcMu s ε (k + 2) * h) •
              f (t + rkcStageC s ε (k + 1) * h) (rkcStageIter s ε h f t y (k + 1)) := by
  cases j with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Congruence of `rkcStageIter` under pointwise agreement of `f`. -/
theorem rkcStageIter_eq_of_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (ε h : ℝ) {f g : ℝ → E → E} (t : ℝ) (y : E)
    (hfg : ∀ τ u, f τ u = g τ u) (j : ℕ) :
    rkcStageIter s ε h f t y j = rkcStageIter s ε h g t y j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp [hfg]
  | more k ih0 ih1 => simp [ih0, ih1, hfg]

/-- Weighted-forcing expansion of the RKC stage increment `g_j - y` (`ε ≥ 0`):
`g_j - y = h • ∑ k ∈ Finset.Icc 1 j, w_{j,k} • f(t + c_{k-1} h, g_{k-1})`. -/
theorem rkcStageIter_sub_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (h : ℝ) (f : ℝ → E → E) (t : ℝ) (y : E) (j : ℕ) :
    rkcStageIter s ε h f t y j - y =
      h • ∑ k ∈ Finset.Icc 1 j,
        rkcStageWeight s ε j k •
          f (t + rkcStageC s ε (k - 1) * h) (rkcStageIter s ε h f t y (k - 1)) := by
  let g := rkcStageIter s ε h f t y
  let d : ℕ → E := fun k ↦ g k - y
  let r : ℕ → E := fun k ↦
    (rkcCoeffMu s ε k * h) • f (t + rkcStageC s ε (k - 1) * h) (g (k - 1))
  have hd0 : d 0 = 0 := by simp [d, g]
  have hd1 : d 1 = r 1 := by simp [d, r, g]
  have hrec : ∀ k, 2 ≤ k →
      d k = rkcNu s ε k • d (k - 1) + rkcKappa s ε k • d (k - 2) + r k := by
    intro k hk
    have hsum : rkcNu s ε k + rkcKappa s ε k = 1 := rkcNu_add_rkcKappa hε hk
    have hgk := rkcStageIter_add_two s ε h f t y (k - 2)
    have h1 : k - 2 + 2 = k := by omega
    have h2 : k - 2 + 1 = k - 1 := by omega
    rw [h1, h2] at hgk
    dsimp only [d, r, g]
    rw [hgk, rkcCoeffMu_of_two_le s ε hk, smul_sub, smul_sub]
    have hy : rkcNu s ε k • y + rkcKappa s ε k • y = y := by rw [← add_smul, hsum, one_smul]
    calc rkcNu s ε k • g (k - 1) + rkcKappa s ε k • g (k - 2) +
          (rkcMu s ε k * h) • f (t + rkcStageC s ε (k - 1) * h) (g (k - 1)) - y
        = rkcNu s ε k • g (k - 1) + rkcKappa s ε k • g (k - 2) +
            (rkcMu s ε k * h) • f (t + rkcStageC s ε (k - 1) * h) (g (k - 1)) -
            (rkcNu s ε k • y + rkcKappa s ε k • y) := by rw [hy]
      _ = (rkcNu s ε k • g (k - 1) - rkcNu s ε k • y) +
            (rkcKappa s ε k • g (k - 2) - rkcKappa s ε k • y) +
            (rkcMu s ε k * h) • f (t + rkcStageC s ε (k - 1) * h) (g (k - 1)) := by abel
  have hforced := rkc_forced_recurrence_eq (s := s) hε r d hd0 hd1 hrec j
  change d j = _
  rw [hforced, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [r, g]
  simp only [rkcStageWeight_def, smul_smul]
  congr 1
  ring

/-- The continuous difference quotient `Φ_s^ε(z) = (R_s^ε(z) - 1) / z` (`0` when `s = 0`, and
`1` at `z = 0` when `s ≥ 1`). -/
@[expose]
noncomputable def rkcPhi (s : ℕ) (ε z : ℝ) : ℝ :=
  if s = 0 then 0 else if z = 0 then 1 else (rkcStabilityPoly s ε z - 1) / z

/-- Definitional unfolding of `NumericalAnalysis.rkcPhi`. -/
theorem rkcPhi_def (s : ℕ) (ε z : ℝ) :
    rkcPhi s ε z =
      if s = 0 then 0 else if z = 0 then 1 else (rkcStabilityPoly s ε z - 1) / z :=
  rfl

/-- At `s = 0`, `rkcPhi 0 ε z = 0`. -/
@[simp, grind =]
theorem rkcPhi_zero_stages (ε z : ℝ) : rkcPhi 0 ε z = 0 := by
  simp [rkcPhi_def]

/-- At `z = 0` with `s ≥ 1`, `rkcPhi s ε 0 = 1`. -/
@[simp, grind =]
theorem rkcPhi_apply_zero {s : ℕ} (hs : 1 ≤ s) (ε : ℝ) : rkcPhi s ε 0 = 1 := by
  have hs0 : s ≠ 0 := by omega
  simp [rkcPhi_def, hs0]

/-- Off `z = 0` with `s ≥ 1`, `rkcPhi s ε z = (R_s^ε(z) - 1) / z`. -/
theorem rkcPhi_of_ne_zero {s : ℕ} (hs : 1 ≤ s) (ε : ℝ) {z : ℝ} (hz : z ≠ 0) :
    rkcPhi s ε z = (rkcStabilityPoly s ε z - 1) / z := by
  have hs0 : s ≠ 0 := by omega
  simp [rkcPhi_def, hs0, hz]

/-- Algebraic cancellation identity `z * rkcPhi s ε z = R_s^ε(z) - 1` for `s ≥ 1` and
`ε ≥ 0`, valid at `z = 0` as well. -/
theorem mul_rkcPhi {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) (z : ℝ) :
    z * rkcPhi s ε z = rkcStabilityPoly s ε z - 1 := by
  by_cases hz : z = 0
  · subst hz; simp [rkcStabilityPoly_zero s hε]
  · rw [rkcPhi_of_ne_zero hs ε hz, mul_div_cancel₀ _ hz]

/-- Commuted algebraic cancellation identity `rkcPhi s ε z * z = R_s^ε(z) - 1` for `s ≥ 1` and
`ε ≥ 0`. -/
theorem rkcPhi_mul {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) (z : ℝ) :
    rkcPhi s ε z * z = rkcStabilityPoly s ε z - 1 := by
  rw [mul_comm, mul_rkcPhi hs hε z]

/-- Nonnegativity of `rkcPhi s ε z` on `[-ℓ_s^ε, 0]` for `s ≥ 1` and `ε ≥ 0`. -/
theorem rkcPhi_nonneg {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) {z : ℝ}
    (hz : z ∈ Set.Icc (-rkcStabilityLimit s ε) 0) :
    0 ≤ rkcPhi s ε z := by
  rcases eq_or_lt_of_le hz.2 with rfl | hz_neg
  · rw [rkcPhi_apply_zero hs ε]; exact zero_le_one
  · rw [rkcPhi_of_ne_zero hs ε hz_neg.ne]
    have hR : rkcStabilityPoly s ε z ≤ 1 :=
      (abs_le.mp (abs_rkcStabilityPoly_le_one hs hε hz)).2
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hR) hz_neg.le

/-- Strict positivity of `rkcPhi s ε z` on `(-ℓ_s^ε, 0]` when `s ≥ 1` and `ε > 0`. -/
theorem rkcPhi_pos {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) {z : ℝ}
    (hz : z ∈ Set.Ioc (-rkcStabilityLimit s ε) 0) :
    0 < rkcPhi s ε z := by
  rcases eq_or_lt_of_le hz.2 with rfl | hz_neg
  · rw [rkcPhi_apply_zero hs ε]; exact zero_lt_one
  · rw [rkcPhi_of_ne_zero hs ε hz_neg.ne]
    have hR : rkcStabilityPoly s ε z < 1 :=
      (abs_lt.mp (abs_rkcStabilityPoly_lt_one hs hε ⟨hz.1, hz_neg⟩)).2
    exact div_pos_of_neg_of_neg (sub_neg.mpr hR) hz_neg

/-- Exact affine response of an `s`-stage damped RKC iteration (`s ≥ 1`, `ε ≥ 0`) applied to
`f(t, u) = λ • u + b` in any real vector space `E`:
`rkcStageIter s ε h (fun _ u ↦ λ • u + b) t y s = R_s^ε(h λ) • y + (Φ_s^ε(h λ) * h) • b`. -/
theorem rkcStageIter_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) (h lam : ℝ) (b : E) (t : ℝ) (y : E) :
    rkcStageIter s ε h (fun _ u ↦ lam • u + b) t y s =
      rkcStabilityPoly s ε (h * lam) • y + (rkcPhi s ε (h * lam) * h) • b := by
  by_cases hlam : lam = 0
  · subst hlam
    have hsub := rkcStageIter_sub_eq_sum s hε h (fun _ u ↦ (0 : ℝ) • u + b) t y s
    simp only [zero_smul, zero_add] at hsub
    rw [← Finset.sum_smul, sum_rkcStageWeight_eq_one hs hε, one_smul] at hsub
    have heq := eq_add_of_sub_eq hsub
    simp only [zero_smul, zero_add]
    rw [heq, mul_zero, rkcStabilityPoly_zero s hε, rkcPhi_apply_zero hs ε, one_smul, one_mul,
      add_comm]
  · set ω₀ := rkcOmegaZero s ε with hω₀_def
    set ω₁ := rkcOmegaOne s ε with hω₁_def
    set z := h * lam
    set w := ω₀ + ω₁ * z
    have hω₀_ge : 1 ≤ ω₀ := one_le_rkcOmegaZero s hε
    have hω₀_ne : ω₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hω₀_ge)
    have hT_ne : ∀ n : ℕ, (T ℝ n).eval ω₀ ≠ 0 := fun n ↦
      ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_eval_T_real n hω₀_ge))
    let g := rkcStageIter s ε h (fun _ u ↦ lam • u + b) t y
    let v : ℕ → E := fun j ↦ g j + lam⁻¹ • b
    have hv_eq : ∀ j : ℕ,
        v j = ((T ℝ j).eval w / (T ℝ j).eval ω₀) • (y + lam⁻¹ • b) := by
      intro j
      induction j using Nat.twoStepInduction with
      | zero => simp [v, g]
      | one =>
        have h1 : g 1 = y + (ω₁ / ω₀ * h) • (lam • y + b) := by
          simp [g, rkcCoeffMu_one, ← hω₀_def, ← hω₁_def]
        dsimp only [v]
        rw [h1, smul_add, smul_smul]
        have hinv : ω₁ / ω₀ * h = (ω₁ / ω₀ * z) * lam⁻¹ := by
          dsimp only [z]; field_simp [hlam]
        have hcoeff : ((ω₁ / ω₀ * h) * lam) • y = (ω₁ / ω₀ * z) • y := by
          congr 1; dsimp only [z]; ring
        have hb : (ω₁ / ω₀ * h) • b + lam⁻¹ • b = ((1 + ω₁ / ω₀ * z) * lam⁻¹) • b := by
          rw [← add_smul, hinv]; congr 1; ring
        have hw1 : (T ℝ (1 : ℤ)).eval w / (T ℝ (1 : ℤ)).eval ω₀ = 1 + ω₁ / ω₀ * z := by
          simp only [T_one, eval_X, w]
          field_simp [hω₀_ne]
        rw [Nat.cast_one, hw1, smul_add, smul_smul, ← hb, hcoeff]
        calc y + ((ω₁ / ω₀ * z) • y + (ω₁ / ω₀ * h) • b) + lam⁻¹ • b
            = (y + (ω₁ / ω₀ * z) • y) + ((ω₁ / ω₀ * h) • b + lam⁻¹ • b) := by abel
          _ = (1 + ω₁ / ω₀ * z) • y + ((ω₁ / ω₀ * h) • b + lam⁻¹ • b) := by
              rw [add_smul, one_smul]
      | more m ih0 ih1 =>
        have hstep := rkcStageIter_add_two s ε h (fun _ u ↦ lam • u + b) t y m
        have hνκ : rkcNu s ε (m + 2) + rkcKappa s ε (m + 2) = 1 :=
          rkcNu_add_rkcKappa hε (by omega)
        dsimp only [v] at ih0 ih1 ⊢
        change g (m + 2) + lam⁻¹ • b = _
        change g (m + 2) = rkcNu s ε (m + 2) • g (m + 1) + rkcKappa s ε (m + 2) • g m +
          (rkcMu s ε (m + 2) * h) • (lam • g (m + 1) + b) at hstep
        have hvstep :
            g (m + 2) + lam⁻¹ • b =
              (rkcNu s ε (m + 2) + rkcMu s ε (m + 2) * z) • (g (m + 1) + lam⁻¹ • b) +
                rkcKappa s ε (m + 2) • (g m + lam⁻¹ • b) := by
          rw [hstep, smul_add, smul_add, smul_add, add_smul, smul_smul, smul_smul, smul_smul]
          have hc_mul : rkcMu s ε (m + 2) * h * lam = rkcMu s ε (m + 2) * z := by
            dsimp only [z]; ring
          have hc_mu : (rkcMu s ε (m + 2) * z * lam⁻¹) • b = (rkcMu s ε (m + 2) * h) • b := by
            dsimp only [z]; congr 1; field_simp [hlam]
          have hc_νκ : (rkcNu s ε (m + 2) * lam⁻¹ + rkcKappa s ε (m + 2) * lam⁻¹) • b =
              lam⁻¹ • b := by
            rw [← add_mul, hνκ, one_mul]
          rw [hc_mul, ← hc_mu, ← hc_νκ]
          simp only [add_mul, add_smul]
          abel
        rw [hvstep, ih1, ih0, smul_smul, smul_smul, ← add_smul]
        congr 1
        rw [rkcNu_def, rkcKappa_def, rkcMu_def, ← hω₀_def, ← hω₁_def]
        simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
        have hTm := hT_ne m
        have hTm1 := hT_ne (m + 1)
        have hTm2 := hT_ne (m + 2)
        have hTrec := congr_arg (Polynomial.eval w) (T_add_two ℝ (m : ℤ))
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hTrec
        have hm1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
        have hm2 : (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) := by omega
        rw [hm1, hm2] at hTrec
        field_simp [hTm, hTm1, hTm2]
        rw [hTrec, show w = ω₀ + ω₁ * z by rfl]
        ring
    have hvs := hv_eq s
    dsimp only [v] at hvs
    rw [← rkcStabilityPoly_def] at hvs
    have hgs : g s = rkcStabilityPoly s ε z • y +
        ((rkcStabilityPoly s ε z - 1) * lam⁻¹) • b := by
      have hsub := eq_sub_of_add_eq hvs
      rw [hsub, smul_add, smul_smul, sub_eq_add_neg, add_assoc]
      congr 1
      rw [← neg_smul, ← add_smul]
      congr 1
      ring
    change g s = _
    rw [hgs]
    congr 2
    by_cases hh0 : h = 0
    · subst hh0; simp [z, rkcStabilityPoly_zero s hε]
    · have hz0 : z ≠ 0 := mul_ne_zero hh0 hlam
      rw [rkcPhi_of_ne_zero hs ε hz0]
      dsimp only [z]
      field_simp [hh0, hlam]

end StageIteration

/-! ### Uniform First-Order Consistency and Local Truncation Error -/

section Consistency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform-in-`s` stage ball radius estimate for an `s`-stage damped RKC iteration (`s ≥ 1`,
`ε ≥ 0`) on a closed ball around `y`. -/
theorem norm_rkcStageIter_sub_le {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε)
    {F : E → E} {y : E} {r M h : ℝ} (hM : 0 ≤ M) (hr : |h| * M ≤ r)
    (hbound : ∀ w ∈ Metric.closedBall y r, ‖F w‖ ≤ M) (t : ℝ) :
    ∀ j ≤ s,
      ‖rkcStageIter s ε h (fun _ w ↦ F w) t y j - y‖ ≤ rkcStageC s ε j * (|h| * M) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rw [rkcStageIter_sub_eq_sum s hε h (fun _ w ↦ F w) t y j, norm_smul, Real.norm_eq_abs]
    calc
      |h| * ‖∑ k ∈ Finset.Icc 1 j,
          rkcStageWeight s ε j k • F (rkcStageIter s ε h (fun _ w ↦ F w) t y (k - 1))‖
          ≤ |h| * ∑ k ∈ Finset.Icc 1 j,
              ‖rkcStageWeight s ε j k • F (rkcStageIter s ε h (fun _ w ↦ F w) t y (k - 1))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
      _ = |h| * ∑ k ∈ Finset.Icc 1 j,
            rkcStageWeight s ε j k * ‖F (rkcStageIter s ε h (fun _ w ↦ F w) t y (k - 1))‖ := by
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
            (rkcStageWeight_nonneg hs hε (Finset.mem_Icc.mp hk).2)]
      _ ≤ |h| * ∑ k ∈ Finset.Icc 1 j, rkcStageWeight s ε j k * M := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (abs_nonneg h)
          have hkj : k ≤ j := (Finset.mem_Icc.mp hk).2
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hlt : k - 1 < j := by omega
          have ihk := ih (k - 1) hlt (by omega)
          have hc_le : rkcStageC s ε (k - 1) ≤ 1 := rkcStageC_le_one hs hε (by omega)
          have hball : rkcStageIter s ε h (fun _ w ↦ F w) t y (k - 1) ∈ Metric.closedBall y r := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact ihk.trans ((mul_le_of_le_one_left (mul_nonneg (abs_nonneg h) hM) hc_le).trans hr)
          exact mul_le_mul_of_nonneg_left (hbound _ hball) (rkcStageWeight_nonneg hs hε hkj)
      _ = rkcStageC s ε j * (|h| * M) := by
          rw [← Finset.sum_mul, sum_rkcStageWeight_eq_rkcStageC s hε j]; ring

/-- Uniform-in-`s` `O(h²)` Euler comparison for `s`-stage damped RKC (`s ≥ 1`, `ε ≥ 0`):
if `‖F w‖ ≤ M` and `‖F u - F v‖ ≤ L ‖u - v‖` on `Metric.closedBall y r` with `|h| * M ≤ r`,
then `‖rkcStageIter s ε h (fun _ w ↦ F w) t y s - (y + h • F y)‖ ≤ L * M * h ^ 2`. -/
theorem norm_rkcStageIter_sub_euler_le {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε)
    {F : E → E} {y : E} {r M L h : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hr : |h| * M ≤ r)
    (hbound : ∀ w ∈ Metric.closedBall y r, ‖F w‖ ≤ M)
    (hlip : ∀ u ∈ Metric.closedBall y r, ∀ v ∈ Metric.closedBall y r, ‖F u - F v‖ ≤ L * ‖u - v‖)
    (t : ℝ) :
    ‖rkcStageIter s ε h (fun _ w ↦ F w) t y s - (y + h • F y)‖ ≤ L * M * h ^ 2 := by
  have hsub := rkcStageIter_sub_eq_sum s hε h (fun _ w ↦ F w) t y s
  have hy_mem : y ∈ Metric.closedBall y r :=
    Metric.mem_closedBall.mpr (by rw [dist_self]; exact (mul_nonneg (abs_nonneg h) hM).trans hr)
  have hdiff :
      rkcStageIter s ε h (fun _ w ↦ F w) t y s - (y + h • F y) =
        h • ∑ k ∈ Finset.Icc 1 s,
          rkcStageWeight s ε s k •
            (F (rkcStageIter s ε h (fun _ w ↦ F w) t y (k - 1)) - F y) := by
    have hFy : F y = ∑ k ∈ Finset.Icc 1 s, rkcStageWeight s ε s k • F y := by
      rw [← Finset.sum_smul, sum_rkcStageWeight_eq_one hs hε, one_smul]
    calc rkcStageIter s ε h (fun _ w ↦ F w) t y s - (y + h • F y)
        = (rkcStageIter s ε h (fun _ w ↦ F w) t y s - y) - h • F y := by abel
      _ = h • (∑ k ∈ Finset.Icc 1 s,
            rkcStageWeight s ε s k • F (rkcStageIter s ε h (fun _ w ↦ F w) t y (k - 1)) -
            ∑ k ∈ Finset.Icc 1 s, rkcStageWeight s ε s k • F y) := by
          rw [hsub, ← hFy, smul_sub]
      _ = _ := by
          congr 1
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_sub]
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  calc
    |h| * ‖∑ k ∈ Finset.Icc 1 s,
        rkcStageWeight s ε s k •
          (F (rkcStageIter s ε h (fun _ w ↦ F w) t y (k - 1)) - F y)‖
        ≤ |h| * ∑ k ∈ Finset.Icc 1 s,
            ‖rkcStageWeight s ε s k •
              (F (rkcStageIter s ε h (fun _ w ↦ F w) t y (k - 1)) - F y)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
    _ = |h| * ∑ k ∈ Finset.Icc 1 s,
          rkcStageWeight s ε s k *
            ‖F (rkcStageIter s ε h (fun _ w ↦ F w) t y (k - 1)) - F y‖ := by
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
          (rkcStageWeight_nonneg hs hε (Finset.mem_Icc.mp hk).2)]
    _ ≤ |h| * ∑ k ∈ Finset.Icc 1 s, rkcStageWeight s ε s k * (L * (|h| * M)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (abs_nonneg h)
        have hks : k ≤ s := (Finset.mem_Icc.mp hk).2
        have hiter := norm_rkcStageIter_sub_le hs hε hM hr hbound t (k - 1) (by omega)
        have hle1 : rkcStageC s ε (k - 1) ≤ 1 := rkcStageC_le_one hs hε (by omega)
        have hrad : ‖rkcStageIter s ε h (fun _ w ↦ F w) t y (k - 1) - y‖ ≤ |h| * M :=
          hiter.trans (mul_le_of_le_one_left (mul_nonneg (abs_nonneg h) hM) hle1)
        have hmem : rkcStageIter s ε h (fun _ w ↦ F w) t y (k - 1) ∈ Metric.closedBall y r := by
          rw [Metric.mem_closedBall, dist_eq_norm]; exact hrad.trans hr
        have hlipk := (hlip _ hmem _ hy_mem).trans (mul_le_mul_of_nonneg_left hrad hL)
        exact mul_le_mul_of_nonneg_left hlipk (rkcStageWeight_nonneg hs hε hks)
    _ = L * M * h ^ 2 := by
        rw [← Finset.sum_mul, sum_rkcStageWeight_eq_one hs hε, one_mul]
        calc |h| * (L * (|h| * M)) = L * M * (|h| * |h|) := by ring
          _ = L * M * h ^ 2 := by rw [← sq, sq_abs]

/-- Closed-ball trajectory invariance for `TauCeti.flowOfLipschitz`: if `‖F w‖ ≤ M` on
`Metric.closedBall y r` (`0 ≤ h`, `0 ≤ M`, `h * M ≤ r`), then the exact orbit stays inside
`Metric.closedBall y r` on `[0, h]`. -/
theorem flowOfLipschitz_mem_closedBall_of_bound [CompleteSpace E]
    {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    {y : E} {r M h : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) (hr : h * M ≤ r)
    (hbound : ∀ w ∈ Metric.closedBall y r, ‖F w‖ ≤ M) :
    ∀ τ ∈ Set.Icc 0 h, TauCeti.flowOfLipschitz F hF τ y ∈ Metric.closedBall y r := by
  let φ := TauCeti.flowOfLipschitz F hF
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · intro τ hτ
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    subst hτ0
    rw [Metric.mem_closedBall, Flow.map_zero_apply, dist_self]
    exact le_trans (by norm_num) hr
  · rcases eq_or_lt_of_le hM with rfl | hM_pos
    · have hy_mem : y ∈ Metric.closedBall y r :=
        Metric.mem_closedBall.mpr (by rw [dist_self]; linarith)
      have hFy0 : F y = 0 := norm_le_zero_iff.mp (hbound y hy_mem)
      have hconst := (TauCeti.forall_flowOfLipschitz_eq_self_iff hF y).mpr hFy0
      intro τ _
      rw [show φ τ y = y from hconst τ]
      exact hy_mem
    · have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos hh_pos hM_pos) hr
      by_contra hcontra
      push Not at hcontra
      obtain ⟨τ₁, hτ₁, hnot⟩ := hcontra
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
      let Tset : Set ℝ := {τ ∈ Set.Icc 0 h | r ≤ ‖φ τ y - y‖}
      have hT_ne : Tset.Nonempty := ⟨τ₁, hτ₁, hnot.le⟩
      have hT_bdd : BddBelow Tset := ⟨0, fun τ hτ ↦ hτ.1.1⟩
      have hφ_cont : Continuous (fun τ : ℝ ↦ φ τ y) :=
        continuous_iff_continuousAt.mpr fun t ↦
          (TauCeti.hasDerivAt_flowOfLipschitz hF y t).continuousAt
      have hnorm_cont : Continuous (fun τ : ℝ ↦ ‖φ τ y - y‖) :=
        (hφ_cont.sub continuous_const).norm
      have hT_closed : IsClosed Tset :=
        isClosed_Icc.inter (isClosed_le continuous_const hnorm_cont)
      set τ₀ : ℝ := sInf Tset
      have hτ₀_mem : τ₀ ∈ Tset := hT_closed.csInf_mem hT_ne hT_bdd
      have hτ₀_pos : 0 < τ₀ := by
        rcases eq_or_lt_of_le hτ₀_mem.1.1 with h0 | hpos
        · exfalso
          have hnorm0 := hτ₀_mem.2
          rw [← h0, show φ 0 y = y from Flow.map_zero_apply φ y, sub_self, norm_zero] at hnorm0
          linarith
        · exact hpos
      have hIco_ball : ∀ s ∈ Set.Ico 0 τ₀, φ s y ∈ Metric.closedBall y r := fun s hs ↦ by
        have hs_mem : s ∈ Set.Icc 0 h := ⟨hs.1, hs.2.le.trans hτ₀_mem.1.2⟩
        have hs_not : s ∉ Tset := notMem_of_lt_csInf hs.2 hT_bdd
        have hlt : ‖φ s y - y‖ < r := by
          by_contra hge
          push Not at hge
          exact hs_not ⟨hs_mem, hge⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hlt.le
      have hτ₀_norm_le : ‖φ τ₀ y - y‖ ≤ r := by
        by_contra hgt
        push Not at hgt
        have hδ₁ : 0 < ‖φ τ₀ y - y‖ - r := sub_pos.mpr hgt
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hnorm_cont.continuousAt _ hδ₁
        let s : ℝ := max 0 (τ₀ - min δ τ₀ / 2)
        have hs_nn : 0 ≤ s := le_max_left _ _
        have hmin_pos : 0 < min δ τ₀ := lt_min hδ_pos hτ₀_pos
        have hs_lt : s < τ₀ := max_lt hτ₀_pos (by linarith)
        have hs_dist : dist s τ₀ < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_lt.le), neg_sub]
          have h2 : τ₀ - s ≤ min δ τ₀ / 2 := by
            have := le_max_right (0 : ℝ) (τ₀ - min δ τ₀ / 2)
            linarith
          linarith [h2, hmin_pos, min_le_left δ τ₀]
        have hs_ball := hIco_ball s ⟨hs_nn, hs_lt⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at hs_ball
        have hdiff := hδ hs_dist
        rw [Real.dist_eq, abs_lt] at hdiff
        linarith
      have hIcc_ball : ∀ s ∈ Set.Icc 0 τ₀, φ s y ∈ Metric.closedBall y r := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · rw [Metric.mem_closedBall, dist_eq_norm]; exact hτ₀_norm_le
        · exact hIco_ball s ⟨hs.1, hlt⟩
      have hflow_τ₀ := TauCeti.flowOfLipschitz_eq_add_integral hF y τ₀
      have hnorm_τ₀ : ‖φ τ₀ y - y‖ ≤ τ₀ * M := by
        rw [show φ τ₀ y - y = ∫ s in (0 : ℝ)..τ₀, F (φ s y) by rw [hflow_τ₀, add_sub_cancel_left]]
        have hint : ‖∫ s in (0 : ℝ)..τ₀, F (φ s y)‖ ≤ M * |τ₀ - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
            rw [Set.uIoc_of_le hτ₀_pos.le] at hs
            exact hbound _ (hIcc_ball s ⟨hs.1.le, hs.2⟩)
        exact hint.trans_eq (by rw [sub_zero, abs_of_nonneg hτ₀_pos.le, mul_comm])
      have hr_le_τ₀M : r ≤ τ₀ * M := hτ₀_mem.2.trans hnorm_τ₀
      rcases eq_or_lt_of_le hτ₀_mem.1.2 with hτ₀_eq_h | hτ₀_lt_h
      · have hτ₁_le : τ₀ ≤ τ₁ := csInf_le hT_bdd ⟨hτ₁, hnot.le⟩
        have hτ₁_eq : τ₁ = τ₀ := le_antisymm (hτ₁.2.trans_eq hτ₀_eq_h.symm) hτ₁_le
        rw [hτ₁_eq] at hnot
        linarith
      · have hmul_lt : τ₀ * M < h * M := mul_lt_mul_of_pos_right hτ₀_lt_h hM_pos
        linarith

/-- Linear-in-time displacement bound for `TauCeti.flowOfLipschitz` on a closed ball where `F`
has norm at most `M`: `‖φ τ y - y‖ ≤ τ * M` for all `τ ∈ [0, h]`. -/
theorem norm_flowOfLipschitz_sub_le_of_ball [CompleteSpace E]
    {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    {y : E} {r M h : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) (hr : h * M ≤ r)
    (hbound : ∀ w ∈ Metric.closedBall y r, ‖F w‖ ≤ M) :
    ∀ τ ∈ Set.Icc 0 h, ‖TauCeti.flowOfLipschitz F hF τ y - y‖ ≤ τ * M := by
  have hball := flowOfLipschitz_mem_closedBall_of_bound hF hh hM hr hbound
  intro τ hτ
  rw [TauCeti.flowOfLipschitz_eq_add_integral hF y τ, add_sub_cancel_left]
  have hint : ‖∫ s in (0 : ℝ)..τ, F (TauCeti.flowOfLipschitz F hF s y)‖ ≤ M * |τ - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [Set.uIoc_of_le hτ.1] at hs
      exact hbound _ (hball s ⟨hs.1.le, hs.2.trans hτ.2⟩)
  exact hint.trans_eq (by rw [sub_zero, abs_of_nonneg hτ.1, mul_comm])

/-- Uniform-in-`s` `O(h²)` local truncation defect of `s`-stage damped RKC (`s ≥ 1`, `ε ≥ 0`)
relative to the exact autonomous ODE flow `TauCeti.flowOfLipschitz F hF`:
`‖localTruncationDefect (fun τ w ↦ rkcStageIter s ε τ (fun _ u ↦ F u) t w s)
    (TauCeti.flowOfLipschitz F hF) h y‖ ≤ (3 / 2) * (K : ℝ) * M * h ^ 2`. -/
theorem norm_localTruncationDefect_rkcStageIter_le [CompleteSpace E]
    {F : E → E} {K : NNReal} (hF : LipschitzWith K F)
    {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε)
    {y : E} {r M h : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) (hr : h * M ≤ r)
    (hbound : ∀ w ∈ Metric.closedBall y r, ‖F w‖ ≤ M) (t : ℝ) :
    ‖localTruncationDefect
        (fun τ w ↦ rkcStageIter s ε τ (fun _ u ↦ F u) t w s)
        (TauCeti.flowOfLipschitz F hF) h y‖ ≤
      (3 / 2 : ℝ) * (K : ℝ) * M * h ^ 2 := by
  rw [localTruncationDefect_apply]
  have hr_abs : |h| * M ≤ r := by rwa [abs_of_nonneg hh]
  have hlip : ∀ u ∈ Metric.closedBall y r, ∀ v ∈ Metric.closedBall y r,
      ‖F u - F v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u _ v _ ↦ by
    simpa [dist_eq_norm] using hF.dist_le_mul u v
  have hrkc := norm_rkcStageIter_sub_euler_le hs hε hM (K.coe_nonneg) hr_abs hbound hlip t
  let φ := TauCeti.flowOfLipschitz F hF
  have hflow_bound := norm_flowOfLipschitz_sub_le_of_ball hF hh hM hr hbound
  have hflow := TauCeti.flowOfLipschitz_eq_add_integral hF y h
  have hcont_flow : Continuous fun τ : ℝ ↦ φ τ y :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (TauCeti.hasDerivAt_flowOfLipschitz hF y τ).continuousAt
  have hint_F : IntervalIntegrable (fun τ ↦ F (φ τ y)) volume 0 h :=
    (hF.continuous.comp hcont_flow).intervalIntegrable 0 h
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ F y) volume 0 h :=
    continuous_const.intervalIntegrable 0 h
  have hflow_sub : φ h y - (y + h • F y) = ∫ τ in (0 : ℝ)..h, (F (φ τ y) - F y) := by
    have hconst : ∫ _ in (0 : ℝ)..h, F y = h • F y := by
      simp
    calc φ h y - (y + h • F y)
        = (φ h y - y) - h • F y := by abel
      _ = (∫ τ in (0 : ℝ)..h, F (φ τ y)) - ∫ _ in (0 : ℝ)..h, F y := by
          rw [hflow, add_sub_cancel_left, hconst]
      _ = ∫ τ in (0 : ℝ)..h, (F (φ τ y) - F y) :=
          (intervalIntegral.integral_sub hint_F hint_c).symm
  have hnorm_flow : ‖φ h y - (y + h • F y)‖ ≤ (1 / 2 : ℝ) * (K : ℝ) * M * h ^ 2 := by
    rw [hflow_sub]
    have hnorm_le : ∀ τ ∈ Set.Icc (0 : ℝ) h, ‖F (φ τ y) - F y‖ ≤ ((K : ℝ) * M) * τ := fun τ hτ ↦ by
      have h1 : ‖F (φ τ y) - F y‖ ≤ (K : ℝ) * ‖φ τ y - y‖ := by
        simpa [dist_eq_norm] using hF.dist_le_mul (φ τ y) y
      have h2 := hflow_bound τ hτ
      calc ‖F (φ τ y) - F y‖ ≤ (K : ℝ) * ‖φ τ y - y‖ := h1
        _ ≤ (K : ℝ) * (τ * M) := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
        _ = ((K : ℝ) * M) * τ := by ring
    have hint1 : IntervalIntegrable (fun τ ↦ ‖F (φ τ y) - F y‖) volume 0 h :=
      (hint_F.sub hint_c).norm
    have hint2 : IntervalIntegrable (fun τ : ℝ ↦ ((K : ℝ) * M) * τ) volume 0 h :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 h
    have hmono := intervalIntegral.integral_mono_on hh hint1 hint2 hnorm_le
    have hint_rhs : ∫ τ in (0 : ℝ)..h, ((K : ℝ) * M) * τ =
        (1 / 2 : ℝ) * (K : ℝ) * M * h ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    calc ‖∫ τ in (0 : ℝ)..h, (F (φ τ y) - F y)‖
        ≤ ∫ τ in (0 : ℝ)..h, ‖F (φ τ y) - F y‖ := intervalIntegral.norm_integral_le_integral_norm hh
      _ ≤ ∫ τ in (0 : ℝ)..h, ((K : ℝ) * M) * τ := hmono
      _ = (1 / 2 : ℝ) * (K : ℝ) * M * h ^ 2 := hint_rhs
  have hsplit : rkcStageIter s ε h (fun _ u ↦ F u) t y s - φ h y =
      (rkcStageIter s ε h (fun _ u ↦ F u) t y s - (y + h • F y)) - (φ h y - (y + h • F y)) := by
    abel
  calc ‖rkcStageIter s ε h (fun _ u ↦ F u) t y s - φ h y‖
      ≤ ‖rkcStageIter s ε h (fun _ u ↦ F u) t y s - (y + h • F y)‖ +
          ‖φ h y - (y + h • F y)‖ := hsplit ▸ norm_sub_le _ _
    _ ≤ (K : ℝ) * M * h ^ 2 + (1 / 2 : ℝ) * (K : ℝ) * M * h ^ 2 := add_le_add hrkc hnorm_flow
    _ = (3 / 2 : ℝ) * (K : ℝ) * M * h ^ 2 := by ring

end Consistency

end NumericalAnalysis
