module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Chebyshev and Liu–Morse Accelerated Gossip Polynomials

Scalar momentum parameter, polynomial recurrences, and uniform Chebyshev contraction bounds for
two-step accelerated gossip protocols:

1. **Momentum parameter (`Polynomial.chebyshevGossipMomentum`)**:
   `η(ρ) = (1 - √(1 - ρ)) / (1 + √(1 - ρ))`, its square-root formula `√η(ρ) = (1 - √(1 - ρ)) / √ρ`,
   algebraic recurrence relation `1 + η(ρ) = 2 √η(ρ) / √ρ`, and strict spectral-gap comparison
   `√(1 - √ρ) < 1 - √η(ρ)` for `0 < ρ < 1`.
2. **Liu–Morse polynomials (`Polynomial.liuMorsePoly`)**:
   the second-order scalar polynomial sequence `P_0(X) = 1`, `P_1(X) = (1 + η) X - η`,
   `P_{t+2}(X) = (1 + η) X P_{t+1}(X) - η P_t(X)`, its exact Chebyshev second-kind closed form
   `P_t(λ) = (√η)^t (U_t(λ / √ρ) - √η U_{t-1}(λ / √ρ))`, and uniform contraction bounds on
   `[0, √ρ]` yielding `|P_T(λ)|^2 ≤ 1 / 2` for `T ≥ 2 / √(1 - √ρ)` and
   `|P_T(λ)|^2 ≤ ε` for any `0 < ε` when `T ≥ max (2 / √(1 - √ρ)) (log (4 / ε) / √(1 - √ρ))`.
3. **First-kind Chebyshev gossip polynomials (`Polynomial.chebyshevGossipPoly`)**:
   the normalized rescaled Chebyshev polynomials `T_t(X / r) / T_t(1 / r)` (with fallback to `1`
   at `t = 0` and `X` at `t ≥ 1` for `r ≤ 0`), their three-term recurrence on `0 < r < 1`, and
   symmetric uniform bounds `|P_t^{Cheb}(λ)| ≤ 2 (1 - √(1 - r))^t` on `[-r, r]`, giving
   `|P_T^{Cheb}(λ)|^2 ≤ 1 / 2` for `T ≥ log (2 * √2) / √(1 - r)` and
   `|P_T^{Cheb}(λ)|^2 ≤ ε` for any `0 < ε` when `T ≥ log (4 / ε) / (2 * √(1 - r))`.

## Main declarations

* `Polynomial.chebyshevGossipMomentum`, `Polynomial.chebyshevGossipMomentum_def`,
  `Polynomial.chebyshevGossipMomentum_zero`, `Polynomial.chebyshevGossipMomentum_nonneg`,
  `Polynomial.chebyshevGossipMomentum_pos`, `Polynomial.chebyshevGossipMomentum_lt_one`,
  `Polynomial.sqrt_chebyshevGossipMomentum`, `Polynomial.one_add_chebyshevGossipMomentum_eq`,
  `Polynomial.one_sub_sqrt_chebyshevGossipMomentum_gt`.
* `Polynomial.liuMorsePoly`, `Polynomial.liuMorsePoly_zero`, `Polynomial.liuMorsePoly_one`,
  `Polynomial.liuMorsePoly_add_two`, `Polynomial.liuMorsePoly_zero_param`,
  `Polynomial.liuMorsePoly_eval_one`, `Polynomial.liuMorsePoly_eval_eq_chebyshevU`,
  `Polynomial.abs_liuMorsePoly_eval_le`, `Polynomial.liuMorse_envelope_le_geometric`,
  `Polynomial.abs_liuMorsePoly_eval_le_geometric`, `Polynomial.abs_liuMorsePoly_eval_sq_le_half`,
  `Polynomial.abs_liuMorsePoly_eval_sq_le_of_eps`.
* `Polynomial.chebyshevGossipPoly`, `Polynomial.chebyshevGossipPoly_def`,
  `Polynomial.chebyshevGossipPoly_zero`, `Polynomial.chebyshevGossipPoly_one`,
  `Polynomial.chebyshevGossipPoly_of_nonpos`, `Polynomial.chebyshevGossipPoly_add_two`,
  `Polynomial.chebyshevGossipPoly_eval_one`, `Polynomial.abs_chebyshevGossipPoly_eval_le`,
  `Polynomial.abs_chebyshevGossipPoly_eval_sq_le_half`,
  `Polynomial.abs_chebyshevGossipPoly_eval_sq_le_of_eps`.

## References

* Yan Huang, Jinming Xu, Jiming Chen, Karl Henrik Johansson, *An Optimistic Gradient Tracking
  Method for Distributed Minimax Optimization*, arXiv:2508.21431 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Polynomial

/-! ### 1. Momentum Parameter and Spectral-Gap Comparison -/

section MomentumParam

/-- Liu–Morse accelerated gossip momentum parameter
`η(ρ) = (1 - √(1 - ρ)) / (1 + √(1 - ρ))`. -/
@[expose]
noncomputable def chebyshevGossipMomentum (ρ : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - ρ)) / (1 + Real.sqrt (1 - ρ))

/-- Definitional expansion of `Polynomial.chebyshevGossipMomentum`. -/
theorem chebyshevGossipMomentum_def (ρ : ℝ) :
    chebyshevGossipMomentum ρ = (1 - Real.sqrt (1 - ρ)) / (1 + Real.sqrt (1 - ρ)) := rfl

/-- At `ρ = 0`, the accelerated gossip momentum vanishes. -/
@[simp] theorem chebyshevGossipMomentum_zero : chebyshevGossipMomentum 0 = 0 := by
  simp [chebyshevGossipMomentum]

/-- Nonnegativity of `Polynomial.chebyshevGossipMomentum ρ` for `0 ≤ ρ`. -/
theorem chebyshevGossipMomentum_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) :
    0 ≤ chebyshevGossipMomentum ρ := by
  rw [chebyshevGossipMomentum_def]
  have hs_le : Real.sqrt (1 - ρ) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (show 1 - ρ ≤ 1 by linarith)
  exact div_nonneg (by linarith) (by positivity)

/-- Positivity of `Polynomial.chebyshevGossipMomentum ρ` for `0 < ρ ≤ 1`. -/
theorem chebyshevGossipMomentum_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    0 < chebyshevGossipMomentum ρ := by
  rw [chebyshevGossipMomentum_def]
  have hs_lt : Real.sqrt (1 - ρ) < 1 := by
    simpa using Real.sqrt_lt_sqrt (by linarith) (show 1 - ρ < 1 by linarith)
  exact div_pos (by linarith) (by positivity)

/-- Upper bound `chebyshevGossipMomentum ρ < 1` for `ρ < 1`. -/
theorem chebyshevGossipMomentum_lt_one {ρ : ℝ} (h1 : ρ < 1) :
    chebyshevGossipMomentum ρ < 1 := by
  rw [chebyshevGossipMomentum_def]
  have hs_pos : 0 < Real.sqrt (1 - ρ) := Real.sqrt_pos.mpr (by linarith)
  rw [div_lt_one (by positivity)]
  linarith

/-- Square-root identity `√η(ρ) = (1 - √(1 - ρ)) / √ρ` for `0 < ρ ≤ 1`. -/
theorem sqrt_chebyshevGossipMomentum {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    Real.sqrt (chebyshevGossipMomentum ρ) = (1 - Real.sqrt (1 - ρ)) / Real.sqrt ρ := by
  set s := Real.sqrt (1 - ρ)
  have hs_le : s ≤ 1 := by simpa [s] using Real.sqrt_le_sqrt (show 1 - ρ ≤ 1 by linarith)
  have hs2 : s ^ 2 = 1 - ρ := Real.sq_sqrt (by linarith)
  have hden : (1 + s) ≠ 0 := by positivity
  have heta : chebyshevGossipMomentum ρ = ((1 - s) / Real.sqrt ρ) ^ 2 := by
    rw [chebyshevGossipMomentum_def, div_pow, Real.sq_sqrt h0.le]
    have h1s : 1 - s ^ 2 = ρ := by linarith
    calc (1 - s) / (1 + s) = (1 - s) ^ 2 / ((1 + s) * (1 - s)) := by
          have hsub : 1 - s ≠ 0 := by
            intro h0s; have : s ^ 2 = 1 := by nlinarith
            linarith
          field_simp
      _ = (1 - s) ^ 2 / ρ := by rw [show (1 + s) * (1 - s) = 1 - s ^ 2 by ring, h1s]
  rw [heta, Real.sqrt_sq (div_nonneg (by linarith) (Real.sqrt_nonneg _))]

/-- Fundamental algebraic identity `1 + η(ρ) = 2 * √η(ρ) / √ρ` for `0 < ρ ≤ 1`. -/
theorem one_add_chebyshevGossipMomentum_eq {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    1 + chebyshevGossipMomentum ρ =
      2 * Real.sqrt (chebyshevGossipMomentum ρ) / Real.sqrt ρ := by
  rw [sqrt_chebyshevGossipMomentum h0 h1, chebyshevGossipMomentum_def]
  set s := Real.sqrt (1 - ρ)
  have hs2 : s ^ 2 = 1 - ρ := Real.sq_sqrt (by linarith)
  have hr : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  have h1s : 1 + s ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt h0.le]
  calc (1 + s + (1 - s)) * ρ = 2 * ρ := by ring
    _ = 2 * (1 - s ^ 2) := by linarith
    _ = (1 - s) * (1 + s) * 2 := by ring

/-- Strict gap comparison `√(1 - √ρ) < 1 - √η(ρ)` for `0 < ρ < 1`. -/
theorem one_sub_sqrt_chebyshevGossipMomentum_gt {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Real.sqrt (1 - Real.sqrt ρ) < 1 - Real.sqrt (chebyshevGossipMomentum ρ) := by
  set r := Real.sqrt ρ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h0
  have hr_lt : r < 1 := by simpa [r] using Real.sqrt_lt_sqrt h0.le h1
  have hr2 : r ^ 2 = ρ := Real.sq_sqrt h0.le
  rw [sqrt_chebyshevGossipMomentum h0 h1.le]
  set s := Real.sqrt (1 - ρ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_lt : s < 1 := by
    calc s = Real.sqrt (1 - ρ) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  have hprod : Real.sqrt (1 + r) * Real.sqrt (1 - r) = s := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1
    rw [← hr2]
    ring
  have hsum_pos : 0 < Real.sqrt (1 + r) + Real.sqrt (1 - r) :=
    add_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  have hr1 : Real.sqrt (1 - r) ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
  have hrp : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
  have hid_num :
      (r - (1 - s)) * (Real.sqrt (1 + r) + Real.sqrt (1 - r)) = 2 * r * Real.sqrt (1 - r) := by
    calc (r - (1 - s)) * (Real.sqrt (1 + r) + Real.sqrt (1 - r))
        = (r - 1) * Real.sqrt (1 + r) + (r - 1) * Real.sqrt (1 - r)
            + s * Real.sqrt (1 + r) + s * Real.sqrt (1 - r) := by ring
      _ = (r - 1) * Real.sqrt (1 + r) - (1 - r) * Real.sqrt (1 - r)
            + (1 + r) * Real.sqrt (1 - r) + (1 - r) * Real.sqrt (1 + r) := by
          rw [← hprod, show Real.sqrt (1 + r) * Real.sqrt (1 - r) * Real.sqrt (1 + r) =
                Real.sqrt (1 + r) ^ 2 * Real.sqrt (1 - r) by ring,
            show Real.sqrt (1 + r) * Real.sqrt (1 - r) * Real.sqrt (1 - r) =
                Real.sqrt (1 + r) * Real.sqrt (1 - r) ^ 2 by ring, hr1, hrp]
          ring
      _ = 2 * r * Real.sqrt (1 - r) := by ring
  have hid : 1 - (1 - s) / r =
      2 * Real.sqrt (1 - r) / (Real.sqrt (1 + r) + Real.sqrt (1 - r)) := by
    field_simp
    linarith [hid_num]
  rw [hid]
  have hden_lt : Real.sqrt (1 + r) + Real.sqrt (1 - r) < 2 := by
    have hsq : (Real.sqrt (1 + r) + Real.sqrt (1 - r)) ^ 2 < 2 ^ 2 := by
      calc (Real.sqrt (1 + r) + Real.sqrt (1 - r)) ^ 2
          = Real.sqrt (1 + r) ^ 2 + Real.sqrt (1 - r) ^ 2
              + 2 * (Real.sqrt (1 + r) * Real.sqrt (1 - r)) := by ring
        _ = (1 + r) + (1 - r) + 2 * s := by rw [hrp, hr1, hprod]
        _ = 2 + 2 * s := by ring
        _ < 2 ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hnum_pos : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr (by linarith)
  rw [lt_div_iff₀ hsum_pos]
  nlinarith

end MomentumParam

/-! ### 2. Liu–Morse and First-Kind Chebyshev Gossip Polynomials -/

section Polynomials

/-- Polynomial sequence generating the Liu–Morse accelerated gossip iteration:
`P_0(X) = 1`, `P_1(X) = (1 + η) X - η`, `P_{t+2}(X) = (1 + η) X P_{t+1}(X) - η P_t(X)`. -/
@[expose]
noncomputable def liuMorsePoly (η : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => (1 + η) • X - C η
  | n + 2 => (1 + η) • X * liuMorsePoly η (n + 1) - C η * liuMorsePoly η n

/-- Base case `liuMorsePoly η 0 = 1`. -/
@[simp] theorem liuMorsePoly_zero (η : ℝ) : liuMorsePoly η 0 = 1 := rfl

/-- First-step case `liuMorsePoly η 1 = (1 + η) • X - C η`. -/
@[simp] theorem liuMorsePoly_one (η : ℝ) : liuMorsePoly η 1 = (1 + η) • X - C η := rfl

/-- Three-term recurrence for `Polynomial.liuMorsePoly`. -/
theorem liuMorsePoly_add_two (η : ℝ) (n : ℕ) :
    liuMorsePoly η (n + 2) = (1 + η) • X * liuMorsePoly η (n + 1) - C η * liuMorsePoly η n := rfl

/-- At zero momentum (`η = 0`), `Polynomial.liuMorsePoly 0 t = X ^ t`. -/
@[simp] theorem liuMorsePoly_zero_param (t : ℕ) : liuMorsePoly 0 t = X ^ t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | _ | n
    · simp
    · simp
    · rw [liuMorsePoly_add_two, ih (n + 1) (by omega), ih n (by omega)]
      simp [pow_succ']

/-- Consensus preservation at `X = 1`: `(liuMorsePoly η t).eval 1 = 1` for all `η` and `t`. -/
@[simp] theorem liuMorsePoly_eval_one (η : ℝ) (t : ℕ) : (liuMorsePoly η t).eval 1 = 1 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | _ | n
    · simp
    · simp
    · rw [liuMorsePoly_add_two, eval_sub, eval_mul, eval_mul, eval_smul, eval_X, eval_C,
        ih (n + 1) (by omega), ih n (by omega)]
      simp

/-- Exact Chebyshev second-kind formula for `liuMorsePoly (chebyshevGossipMomentum ρ) t`:
`P_t(λ) = (√η)^t * (U_t(λ / √ρ) - √η U_{t-1}(λ / √ρ))` when `0 < ρ ≤ 1`. -/
theorem liuMorsePoly_eval_eq_chebyshevU {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (t : ℕ) (lam : ℝ) :
    (liuMorsePoly (chebyshevGossipMomentum ρ) t).eval lam =
      (Real.sqrt (chebyshevGossipMomentum ρ)) ^ t *
        ((Chebyshev.U ℝ t).eval (lam / Real.sqrt ρ) -
          Real.sqrt (chebyshevGossipMomentum ρ) *
            (Chebyshev.U ℝ ((t : ℤ) - 1)).eval (lam / Real.sqrt ρ)) := by
  set η := chebyshevGossipMomentum ρ
  set q := Real.sqrt η
  set r := Real.sqrt ρ
  set x := lam / r
  have h1eta : 1 + η = 2 * q / r := one_add_chebyshevGossipMomentum_eq h0 h1
  have hq2 : q ^ 2 = η := Real.sq_sqrt (chebyshevGossipMomentum_nonneg h0.le)
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | _ | n
    · simp
    · simp only [Nat.zero_add, Nat.cast_one, sub_self, liuMorsePoly_one, eval_sub, eval_smul,
        eval_X, eval_C, smul_eq_mul, pow_one, Chebyshev.U_one, Chebyshev.U_zero, eval_mul,
        eval_ofNat, eval_one, mul_one]
      rw [h1eta]
      have hx : 2 * q / r * lam = 2 * q * x := by dsimp [x]; ring
      rw [hx, ← hq2]
      ring
    · rw [liuMorsePoly_add_two, eval_sub, eval_mul, eval_mul, eval_smul, eval_X, eval_C,
        smul_eq_mul, ih (n + 1) (by omega), ih n (by omega)]
      have hUn : (Chebyshev.U ℝ ((n + 2 : ℕ) : ℤ)).eval x =
          2 * x * (Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval x -
            (Chebyshev.U ℝ (n : ℤ)).eval x := by
        have h := congrArg (eval x) (Chebyshev.U_add_two ℝ (n : ℤ))
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at h
        push_cast at h ⊢
        exact h
      have hUn1 : (Chebyshev.U ℝ (((n + 2 : ℕ) : ℤ) - 1)).eval x =
          2 * x * (Chebyshev.U ℝ (((n + 1 : ℕ) : ℤ) - 1)).eval x -
            (Chebyshev.U ℝ ((n : ℤ) - 1)).eval x := by
        have h := congrArg (eval x) (Chebyshev.U_add_two ℝ ((n : ℤ) - 1))
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at h
        rw [show (((n + 2 : ℕ) : ℤ) - 1) = (n : ℤ) - 1 + 2 by omega,
          show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) - 1 + 1 by omega]
        exact h
      have hmul_x : (1 + η) * lam = 2 * q * x := by
        rw [h1eta]; dsimp [x]; ring
      rw [hmul_x, hUn, hUn1, pow_succ' q (n + 1), pow_succ' q n]
      calc 2 * q * x * (q * q ^ n * ((Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval x -
              q * (Chebyshev.U ℝ (((n + 1 : ℕ) : ℤ) - 1)).eval x)) -
            η * (q ^ n * ((Chebyshev.U ℝ (n : ℤ)).eval x -
              q * (Chebyshev.U ℝ ((n : ℤ) - 1)).eval x))
          = q ^ n * (q ^ 2 * (2 * x * (Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval x -
              q * (2 * x * (Chebyshev.U ℝ (((n + 1 : ℕ) : ℤ) - 1)).eval x)) -
              η * ((Chebyshev.U ℝ (n : ℤ)).eval x -
                q * (Chebyshev.U ℝ ((n : ℤ) - 1)).eval x)) := by ring
        _ = q ^ n * η * (2 * x * (Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval x -
              (Chebyshev.U ℝ (n : ℤ)).eval x -
              q * (2 * x * (Chebyshev.U ℝ (((n + 1 : ℕ) : ℤ) - 1)).eval x -
                (Chebyshev.U ℝ ((n : ℤ) - 1)).eval x)) := by rw [hq2]; ring
        _ = q * (q * q ^ n) *
              ((2 * x * (Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval x -
                (Chebyshev.U ℝ (n : ℤ)).eval x) -
              q * (2 * x * (Chebyshev.U ℝ (((n + 1 : ℕ) : ℤ) - 1)).eval x -
                (Chebyshev.U ℝ ((n : ℤ) - 1)).eval x)) := by rw [← hq2]; ring

private lemma abs_sin_nat_mul_le (k : ℕ) {θ : ℝ} (hθ : 0 ≤ Real.sin θ) :
    |Real.sin (k * θ)| ≤ k * Real.sin θ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]
    calc |Real.sin (k * θ) * Real.cos θ + Real.cos (k * θ) * Real.sin θ|
        ≤ |Real.sin (k * θ) * Real.cos θ| + |Real.cos (k * θ) * Real.sin θ| := abs_add_le _ _
      _ = |Real.sin (k * θ)| * |Real.cos θ| + |Real.cos (k * θ)| * |Real.sin θ| := by
          rw [abs_mul, abs_mul]
      _ ≤ (k * Real.sin θ) * 1 + 1 * Real.sin θ := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact Real.abs_cos_le_one (k * θ)
          · rw [abs_of_nonneg hθ]
      _ = (k + 1) * Real.sin θ := by ring

private lemma abs_chebyshevU_sub_mul_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (t : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(Chebyshev.U ℝ t).eval x - q * (Chebyshev.U ℝ ((t : ℤ) - 1)).eval x| ≤
      (1 - q) * t + 2 := by
  rcases t with _ | t
  · simp
  · set m := t + 1
    rcases eq_or_lt_of_le hx1 with rfl | hx_lt
    · have h1 : (Chebyshev.U ℝ (m : ℤ)).eval 1 = (m : ℝ) + 1 := by simp
      have h2 : (Chebyshev.U ℝ ((m : ℤ) - 1)).eval 1 = m := by
        have hu := Chebyshev.U_eval_one ℝ ((m : ℤ) - 1)
        push_cast at hu ⊢
        linarith
      rw [h1, h2, abs_of_nonneg (by nlinarith)]
      nlinarith
    · set θ := Real.arccos x
      have hcos : Real.cos θ = x := Real.cos_arccos (by linarith) hx1
      have hθ0 : 0 < θ := by
        by_contra hle; push Not at hle
        have hθ_eq : θ = 0 := le_antisymm hle (Real.arccos_nonneg x)
        rw [← hcos, hθ_eq, Real.cos_zero] at hx_lt
        linarith
      have hθpi2 : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hx0
      have hθpi : θ < Real.pi := lt_of_le_of_lt hθpi2 (by linarith [Real.pi_pos])
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
      have hUt : (Chebyshev.U ℝ (m : ℤ)).eval x = Real.sin (((m : ℝ) + 1) * θ) / Real.sin θ := by
        rw [← hcos]
        have hu := Chebyshev.U_real_cos θ (m : ℤ)
        push_cast at hu
        exact eq_div_of_mul_eq hsin_pos.ne' hu
      have hUtm : (Chebyshev.U ℝ ((m : ℤ) - 1)).eval x = Real.sin ((m : ℝ) * θ) / Real.sin θ := by
        rw [← hcos]
        have hu := Chebyshev.U_real_cos θ ((m : ℤ) - 1)
        push_cast at hu
        rw [sub_add_cancel] at hu
        exact eq_div_of_mul_eq hsin_pos.ne' hu
      have hU_abs : |(Chebyshev.U ℝ (m : ℤ)).eval x| ≤ (m : ℝ) + 1 := by
        rw [hUt, abs_div, abs_of_pos hsin_pos, div_le_iff₀ hsin_pos]
        simpa [Nat.cast_add, Nat.cast_one] using abs_sin_nat_mul_le (m + 1) hsin_pos.le
      set φ := θ / 2
      have hφ0 : 0 < φ := by positivity
      have hφ_le : φ ≤ Real.pi / 4 := by dsimp [φ]; linarith
      have hsinφ : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi hφ0 (lt_of_le_of_lt hφ_le (by linarith [Real.pi_pos]))
      have hcosφ : 1 / 2 ≤ Real.cos φ := by
        have h1 : Real.cos (Real.pi / 4) ≤ Real.cos φ :=
          Real.strictAntiOn_cos.antitoneOn (Set.mem_Icc.mpr ⟨hφ0.le, by
            linarith [Real.pi_pos]⟩) (Set.mem_Icc.mpr ⟨by positivity, by
              linarith [Real.pi_pos]⟩) hφ_le
        rw [Real.cos_pi_div_four] at h1
        have hsq2 : 1 ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      have hcosφ_pos : 0 < Real.cos φ := by linarith
      have hdiff : (Chebyshev.U ℝ (m : ℤ)).eval x - (Chebyshev.U ℝ ((m : ℤ) - 1)).eval x =
          Real.cos ((2 * (m : ℝ) + 1) * φ) / Real.cos φ := by
        rw [hUt, hUtm, ← sub_div]
        have hnum : Real.sin (((m : ℝ) + 1) * θ) - Real.sin ((m : ℝ) * θ) =
            2 * Real.sin φ * Real.cos ((2 * (m : ℝ) + 1) * φ) := by
          have hs := Real.sin_sub_sin (((m : ℝ) + 1) * θ) ((m : ℝ) * θ)
          have ha : (((m : ℝ) + 1) * θ + (m : ℝ) * θ) / 2 = (2 * (m : ℝ) + 1) * φ := by
            dsimp [φ]; ring
          have hb : (((m : ℝ) + 1) * θ - (m : ℝ) * θ) / 2 = φ := by
            dsimp [φ]; ring
          rw [hs, ha, hb]
        have hden : Real.sin θ = 2 * Real.sin φ * Real.cos φ := by
          have h2 : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
          rwa [show 2 * φ = θ by dsimp [φ]; ring] at h2
        rw [hnum, hden, mul_div_mul_left _ _ (by positivity)]
      have hdiff_abs :
          |(Chebyshev.U ℝ (m : ℤ)).eval x - (Chebyshev.U ℝ ((m : ℤ) - 1)).eval x| ≤ 2 := by
        rw [hdiff, abs_div, abs_of_pos hcosφ_pos, div_le_iff₀ hcosφ_pos]
        calc |Real.cos ((2 * (m : ℝ) + 1) * φ)| ≤ 1 := Real.abs_cos_le_one _
          _ ≤ 2 * Real.cos φ := by linarith
      have hsplit : (Chebyshev.U ℝ (m : ℤ)).eval x - q * (Chebyshev.U ℝ ((m : ℤ) - 1)).eval x =
          (1 - q) * (Chebyshev.U ℝ (m : ℤ)).eval x +
            q * ((Chebyshev.U ℝ (m : ℤ)).eval x - (Chebyshev.U ℝ ((m : ℤ) - 1)).eval x) := by
        ring
      rw [hsplit]
      calc |(1 - q) * (Chebyshev.U ℝ (m : ℤ)).eval x +
              q * ((Chebyshev.U ℝ (m : ℤ)).eval x - (Chebyshev.U ℝ ((m : ℤ) - 1)).eval x)|
          ≤ |(1 - q) * (Chebyshev.U ℝ (m : ℤ)).eval x| +
              |q * ((Chebyshev.U ℝ (m : ℤ)).eval x - (Chebyshev.U ℝ ((m : ℤ) - 1)).eval x)| :=
            abs_add_le _ _
        _ = (1 - q) * |(Chebyshev.U ℝ (m : ℤ)).eval x| +
              q * |(Chebyshev.U ℝ (m : ℤ)).eval x - (Chebyshev.U ℝ ((m : ℤ) - 1)).eval x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hq1), abs_of_nonneg hq0]
        _ ≤ (1 - q) * ((m : ℝ) + 1) + q * 2 := by gcongr
        _ = (1 - q) * (m : ℝ) + 1 + q := by ring
        _ ≤ (1 - q) * (m : ℝ) + 2 := by linarith

/-- Uniform envelope for the Liu–Morse polynomial on `[0, √ρ]` when `0 < ρ < 1`. -/
theorem abs_liuMorsePoly_eval_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (t : ℕ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ Real.sqrt ρ) :
    |(liuMorsePoly (chebyshevGossipMomentum ρ) t).eval lam| ≤
      ((1 - Real.sqrt (chebyshevGossipMomentum ρ)) * t + 2) *
        (Real.sqrt (chebyshevGossipMomentum ρ)) ^ t := by
  set q := Real.sqrt (chebyshevGossipMomentum ρ)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q ≤ 1 := Real.sqrt_le_one.mpr (chebyshevGossipMomentum_lt_one h1).le
  have hr_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr h0
  rw [liuMorsePoly_eval_eq_chebyshevU h0 h1.le t lam, abs_mul,
    abs_of_nonneg (pow_nonneg hq0 t), mul_comm ((1 - q) * t + 2)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 t)
  exact abs_chebyshevU_sub_mul_le hq0 hq1 t (div_nonneg hlam0 hr_pos.le)
    ((div_le_one hr_pos).mpr hlam1)

/-- Pure geometric upper bound on the Liu–Morse scalar envelope: for `0 ≤ ρ < 1` and every `t : ℕ`,
`((1 - √η(ρ)) * t + 2) * (√η(ρ)) ^ t ≤ 2 * (1 - (1 / √2) * √(1 - √ρ)) ^ t`. -/
theorem liuMorse_envelope_le_geometric {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (t : ℕ) :
    ((1 - Real.sqrt (chebyshevGossipMomentum ρ)) * t + 2) *
        (Real.sqrt (chebyshevGossipMomentum ρ)) ^ t ≤
      2 * (1 - (1 / Real.sqrt 2) * Real.sqrt (1 - Real.sqrt ρ)) ^ t := by
  set r := Real.sqrt ρ
  have hr0 : 0 ≤ r := Real.sqrt_nonneg ρ
  have hr1 : r < 1 := by simpa [r] using Real.sqrt_lt_sqrt h0 h1
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1_le_sq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hrate_nn : 0 ≤ 1 - (1 / Real.sqrt 2) * Real.sqrt (1 - r) := by
    have ha_le : Real.sqrt (1 - r) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show 1 - r ≤ 1 by linarith)
    have hinv_le : 1 / Real.sqrt 2 ≤ 1 := (div_le_one hsq2_pos).mpr h1_le_sq2
    nlinarith [Real.sqrt_nonneg (1 - r)]
  rcases h0.eq_or_lt with rfl | hρ_pos
  · simp only [chebyshevGossipMomentum_zero, Real.sqrt_zero, sub_zero, one_mul]
    cases t with
    | zero => simp
    | succ k =>
      simp only [zero_pow (Nat.succ_ne_zero k), mul_zero]
      exact mul_nonneg zero_le_two (pow_nonneg hrate_nn _)
  · set q := Real.sqrt (chebyshevGossipMomentum ρ)
    have hq_pos : 0 < q := Real.sqrt_pos.mpr (chebyshevGossipMomentum_pos hρ_pos h1.le)
    have hq_lt : q < 1 := by
      simpa [q] using Real.sqrt_lt_sqrt (chebyshevGossipMomentum_nonneg hρ_pos.le)
        (chebyshevGossipMomentum_lt_one h1)
    have h1q_pos : 0 < 1 + q := by linarith
    have hbern : 1 + (t : ℝ) * ((1 - q) / (1 + q)) ≤ (2 / (1 + q)) ^ t := by
      have h2q : 2 / (1 + q) = 1 + (1 - q) / (1 + q) := by field_simp [h1q_pos.ne']; ring
      have hge : (-2 : ℝ) ≤ (1 - q) / (1 + q) := by
        have hpos : 0 ≤ (1 - q) / (1 + q) := div_nonneg (by linarith) h1q_pos.le
        linarith
      rw [h2q]; exact one_add_mul_le_pow hge t
    have hlin : (1 - q) * t + 2 ≤ 2 * (2 / (1 + q)) ^ t := by
      have hratio : (1 : ℝ) ≤ 2 / (1 + q) := (le_div_iff₀ h1q_pos).mpr (by linarith)
      have ht1 : (1 - q) * t ≤ 2 * ((t : ℝ) * ((1 - q) / (1 + q))) := by
        calc (1 - q) * t = (1 - q) * t * 1 := by ring
          _ ≤ (1 - q) * t * (2 / (1 + q)) :=
              mul_le_mul_of_nonneg_left hratio (mul_nonneg (by linarith) (Nat.cast_nonneg t))
          _ = 2 * ((t : ℝ) * ((1 - q) / (1 + q))) := by ring
      linarith
    set s := Real.sqrt (1 - ρ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hρ_pos
    have hr2 : r ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
    have hs2 : s ^ 2 = 1 - ρ := Real.sq_sqrt (by linarith)
    have h1s_pos : 0 < 1 + s := by linarith
    have hq_alt : q = r / (1 + s) := by
      rw [show q = Real.sqrt (chebyshevGossipMomentum ρ) from rfl,
        sqrt_chebyshevGossipMomentum hρ_pos h1.le]
      change (1 - s) / r = r / (1 + s)
      field_simp [hr_pos.ne', h1s_pos.ne']
      nlinarith [hr2, hs2]
    set a := Real.sqrt (1 - r)
    set b := Real.sqrt (1 + r)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have ha2 : a ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
    have hs_ab : s = a * b := by
      dsimp only [s, a, b]
      rw [← Real.sqrt_mul (by linarith)]
      congr 1; nlinarith [hr2]
    have hgap : (1 - q) / (1 + q) = a / b := by
      have hab_pos : 0 < a + b := by linarith
      have hnum : 1 + s - r = a * (a + b) := by rw [hs_ab]; nlinarith [ha2]
      have hden : 1 + s + r = b * (a + b) := by rw [hs_ab]; nlinarith [hb2]
      rw [hq_alt]
      have hsub : 1 - r / (1 + s) = (1 + s - r) / (1 + s) := by field_simp [h1s_pos.ne']
      have hadd : 1 + r / (1 + s) = (1 + s + r) / (1 + s) := by field_simp [h1s_pos.ne']
      rw [hsub, hadd, div_div_div_cancel_right₀ h1s_pos.ne', hnum, hden,
        mul_div_mul_right a b hab_pos.ne']
    have hb_le : b ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
    have hlow : (1 / Real.sqrt 2) * a ≤ (1 - q) / (1 + q) := by
      calc (1 / Real.sqrt 2) * a = a / Real.sqrt 2 := by ring
        _ ≤ a / b := div_le_div_of_nonneg_left ha_pos.le hb_pos hb_le
        _ = (1 - q) / (1 + q) := hgap.symm
    have h2q_eq : 2 * q / (1 + q) = 1 - (1 - q) / (1 + q) := by field_simp [h1q_pos.ne']; ring
    have hrate_le : 2 * q / (1 + q) ≤ 1 - (1 / Real.sqrt 2) * a := by linarith
    calc ((1 - q) * t + 2) * q ^ t
        ≤ (2 * (2 / (1 + q)) ^ t) * q ^ t :=
          mul_le_mul_of_nonneg_right hlin (pow_nonneg hq_pos.le t)
      _ = 2 * (2 * q / (1 + q)) ^ t := by rw [mul_assoc, ← mul_pow]; congr 2; ring
      _ ≤ 2 * (1 - (1 / Real.sqrt 2) * a) ^ t :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrate_le t) zero_le_two

/-- Pure geometric uniform envelope for the Liu–Morse polynomial on `[0, √ρ]` when `0 < ρ < 1`:
`|P_t(λ)| ≤ 2 * (1 - (1 / √2) * √(1 - √ρ)) ^ t`. -/
theorem abs_liuMorsePoly_eval_le_geometric {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (t : ℕ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ Real.sqrt ρ) :
    |(liuMorsePoly (chebyshevGossipMomentum ρ) t).eval lam| ≤
      2 * (1 - (1 / Real.sqrt 2) * Real.sqrt (1 - Real.sqrt ρ)) ^ t :=
  (abs_liuMorsePoly_eval_le h0 h1 t hlam0 hlam1).trans
    (liuMorse_envelope_le_geometric h0.le h1 t)

private lemma add_two_mul_exp_neg_le_four_mul_exp_neg_two {u : ℝ} (hu : 2 ≤ u) :
    (u + 2) * Real.exp (-u) ≤ 4 * Real.exp (-2) := by
  set δ := u - 2
  have hδ : 0 ≤ δ := sub_nonneg.mpr hu
  have hexp_ge : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
  have hsplit : Real.exp (-u) = Real.exp (-2) * (Real.exp δ)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1; dsimp [δ]; ring
  have hfrac : (u + 2) * (Real.exp δ)⁻¹ ≤ 4 := by
    rw [show u + 2 = 4 + δ by dsimp [δ]; ring]
    have hexp_pos : 0 < Real.exp δ := Real.exp_pos δ
    rw [← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    calc 4 + δ ≤ 4 * (1 + δ) := by linarith
      _ ≤ 4 * Real.exp δ := by gcongr
  rw [hsplit, ← mul_assoc, mul_comm (u + 2), mul_assoc, mul_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left hfrac (Real.exp_pos (-2)).le

private lemma sixteen_mul_exp_neg_four_lt_half : (16 : ℝ) * Real.exp (-4) < 1 / 2 := by
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he4 : (32 : ℝ) < Real.exp 4 := by
    have h4 : (32 : ℝ) < (2.7 : ℝ) ^ 4 := by norm_num
    have hpow : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_natCast_mul] at hpow
    simpa using lt_trans h4 hpow
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos 4) (by norm_num)]
  linarith

private lemma abs_liuMorsePoly_eval_sq_decay {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {t : ℕ}
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ Real.sqrt ρ) :
    |(liuMorsePoly (chebyshevGossipMomentum ρ) t).eval lam| ^ 2 ≤
      ((1 - Real.sqrt (chebyshevGossipMomentum ρ)) * t + 2) ^ 2 *
        Real.exp (-2 * (1 - Real.sqrt (chebyshevGossipMomentum ρ)) * t) := by
  set q := Real.sqrt (chebyshevGossipMomentum ρ)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (chebyshevGossipMomentum_pos h0 h1.le)
  have hq_exp : q ≤ Real.exp (-(1 - q)) := by
    have h := Real.add_one_le_exp (-(1 - q))
    linarith
  have hpow : q ^ t ≤ Real.exp (-(1 - q) * t) := by
    calc q ^ t ≤ (Real.exp (-(1 - q))) ^ t := pow_le_pow_left₀ hq_pos.le hq_exp t
      _ = Real.exp (t * -(1 - q)) := (Real.exp_natCast_mul t (-(1 - q))).symm
      _ = Real.exp (-(1 - q) * t) := by ring_nf
  have h1 : |(liuMorsePoly (chebyshevGossipMomentum ρ) t).eval lam| ≤
      ((1 - q) * t + 2) * Real.exp (-(1 - q) * t) := by
    have ha := abs_liuMorsePoly_eval_le h0 h1 t hlam0 hlam1
    have hcoeff : 0 ≤ (1 - q) * t + 2 := by
      have hq_le : q ≤ 1 := Real.sqrt_le_one.mpr (chebyshevGossipMomentum_lt_one h1).le
      positivity
    exact ha.trans (mul_le_mul_of_nonneg_left hpow hcoeff)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [mul_pow, ← Real.exp_natCast_mul] at hsq
  convert hsq using 2
  ring_nf

/-- When `T ≥ 2 / √(1 - √ρ)`, the Liu–Morse polynomial satisfies
`|P_T(λ)|^2 ≤ 16 * exp (-4) < 1 / 2` uniformly on `[0, √ρ]`. -/
theorem abs_liuMorsePoly_eval_sq_le_half {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {t : ℕ}
    (ht : 2 / Real.sqrt (1 - Real.sqrt ρ) ≤ t) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ Real.sqrt ρ) :
    |(liuMorsePoly (chebyshevGossipMomentum ρ) t).eval lam| ^ 2 ≤ 1 / 2 := by
  set q := Real.sqrt (chebyshevGossipMomentum ρ)
  have hr1 : Real.sqrt ρ < 1 := by simpa using Real.sqrt_lt_sqrt h0.le h1
  have hg : Real.sqrt (1 - Real.sqrt ρ) < 1 - q := one_sub_sqrt_chebyshevGossipMomentum_gt h0 h1
  have hpos : 0 < Real.sqrt (1 - Real.sqrt ρ) := Real.sqrt_pos.mpr (by linarith)
  have hu : 2 ≤ (1 - q) * t := by
    calc 2 = Real.sqrt (1 - Real.sqrt ρ) * (2 / Real.sqrt (1 - Real.sqrt ρ)) := by field_simp
      _ ≤ (1 - q) * t := mul_le_mul hg.le ht (by positivity) (by linarith)
  have hq_le : q ≤ 1 := Real.sqrt_le_one.mpr (chebyshevGossipMomentum_lt_one h1).le
  have hpow : q ^ t ≤ Real.exp (-((1 - q) * t)) := by
    calc q ^ t ≤ (Real.exp (-(1 - q))) ^ t :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [Real.add_one_le_exp (-(1 - q))]) t
      _ = Real.exp (t * -(1 - q)) := (Real.exp_natCast_mul t (-(1 - q))).symm
      _ = Real.exp (-((1 - q) * t)) := by ring_nf
  have h1 : |(liuMorsePoly (chebyshevGossipMomentum ρ) t).eval lam| ≤
      4 * Real.exp (-2) := by
    have ha := abs_liuMorsePoly_eval_le h0 h1 t hlam0 hlam1
    have h2 : ((1 - q) * t + 2) * q ^ t ≤ ((1 - q) * t + 2) * Real.exp (-((1 - q) * t)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    exact (ha.trans h2).trans (add_two_mul_exp_neg_le_four_mul_exp_neg_two hu)
  have hsq : |(liuMorsePoly (chebyshevGossipMomentum ρ) t).eval lam| ^ 2 ≤
      16 * Real.exp (-4) := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow, ← Real.exp_natCast_mul] at hs
    convert hs using 1
    ring_nf
  exact hsq.trans sixteen_mul_exp_neg_four_lt_half.le

/-- For any target accuracy `0 < ε` and `T ≥ max (2 / √(1 - √ρ)) (log (4 / ε) / √(1 - √ρ))`, the
Liu–Morse polynomial satisfies `|P_T(λ)|^2 ≤ ε` uniformly on `[0, √ρ]`. -/
theorem abs_liuMorsePoly_eval_sq_le_of_eps {ρ ε : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hε : 0 < ε)
    {t : ℕ} (ht1 : 2 / Real.sqrt (1 - Real.sqrt ρ) ≤ t)
    (ht2 : Real.log (4 / ε) / Real.sqrt (1 - Real.sqrt ρ) ≤ t)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ Real.sqrt ρ) :
    |(liuMorsePoly (chebyshevGossipMomentum ρ) t).eval lam| ^ 2 ≤ ε := by
  rcases lt_or_ge 4 ε with hε4 | hε4
  · exact (abs_liuMorsePoly_eval_sq_le_half h0 h1 ht1 hlam0 hlam1).trans (by linarith)
  · set q := Real.sqrt (chebyshevGossipMomentum ρ)
    set u := (1 - q) * t
    have hr1 : Real.sqrt ρ < 1 := by simpa using Real.sqrt_lt_sqrt h0.le h1
    have hg : Real.sqrt (1 - Real.sqrt ρ) < 1 - q :=
      one_sub_sqrt_chebyshevGossipMomentum_gt h0 h1
    have hpos : 0 < Real.sqrt (1 - Real.sqrt ρ) := Real.sqrt_pos.mpr (by linarith)
    have h1div : 1 ≤ 4 / ε := (one_le_div hε).mpr hε4
    have hu2 : 2 ≤ u := by
      calc 2 = Real.sqrt (1 - Real.sqrt ρ) * (2 / Real.sqrt (1 - Real.sqrt ρ)) := by field_simp
        _ ≤ u := by dsimp [u]; exact mul_le_mul hg.le ht1 (by positivity) (by linarith)
    have hulog : Real.log (4 / ε) ≤ u := by
      calc Real.log (4 / ε) =
            Real.sqrt (1 - Real.sqrt ρ) * (Real.log (4 / ε) / Real.sqrt (1 - Real.sqrt ρ)) := by
            field_simp
        _ ≤ u := by
            dsimp [u]
            exact mul_le_mul hg.le ht2 (div_nonneg (Real.log_nonneg h1div) hpos.le) (by linarith)
    have hpoly : (u + 2) ≤ 4 * Real.exp (u / 2 - 1) := by
      set δ := u - 2
      have hδ : 0 ≤ δ := sub_nonneg.mpr hu2
      have hhalf : 1 + δ / 2 ≤ Real.exp (δ / 2) := by linarith [Real.add_one_le_exp (δ / 2)]
      calc u + 2 = 4 + δ := by dsimp [δ]; ring
        _ ≤ 4 * (1 + δ / 2) := by linarith
        _ ≤ 4 * Real.exp (δ / 2) := by gcongr
        _ = 4 * Real.exp (u / 2 - 1) := by congr 2; dsimp [δ]; ring
    have hsq : ((u + 2) ^ 2) * Real.exp (-2 * u) ≤ (16 * Real.exp (-2)) * Real.exp (-u) := by
      have hpoly_sq : (u + 2) ^ 2 ≤ (4 * Real.exp (u / 2 - 1)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hpoly 2
      have hpoly_rw : (4 * Real.exp (u / 2 - 1)) ^ 2 = 16 * Real.exp (u - 2) := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        congr 1 <;> ring_nf
      rw [hpoly_rw] at hpoly_sq
      calc (u + 2) ^ 2 * Real.exp (-2 * u)
          ≤ (16 * Real.exp (u - 2)) * Real.exp (-2 * u) :=
            mul_le_mul_of_nonneg_right hpoly_sq (Real.exp_pos _).le
        _ = 16 * (Real.exp (u - 2) * Real.exp (-2 * u)) := by ring
        _ = 16 * Real.exp (-2 + -u) := by rw [← Real.exp_add]; congr 2; ring
        _ = (16 * Real.exp (-2)) * Real.exp (-u) := by rw [Real.exp_add]; ring
    have hexp_u : Real.exp (-u) ≤ ε / 4 := by
      have h4pos : 0 < 4 / ε := by positivity
      have hexp_ge : 4 / ε ≤ Real.exp u := by
        calc 4 / ε = Real.exp (Real.log (4 / ε)) := (Real.exp_log h4pos).symm
          _ ≤ Real.exp u := Real.exp_le_exp.mpr hulog
      rw [Real.exp_neg]
      simpa [inv_div] using inv_anti₀ h4pos hexp_ge
    have he2 : 16 * Real.exp (-2) ≤ 4 := by
      have he : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
        pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
      rw [← Real.exp_natCast_mul] at he
      have hexp2 : (4 : ℝ) < Real.exp 2 := by norm_num at he; exact he
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 2)]
      linarith
    have hdec := abs_liuMorsePoly_eval_sq_decay h0 h1 (t := t) hlam0 hlam1
    have hmul : (16 * Real.exp (-2)) * Real.exp (-u) ≤ 4 * (ε / 4) :=
      mul_le_mul he2 hexp_u (Real.exp_pos _).le (by positivity)
    have hdec' : |(liuMorsePoly (chebyshevGossipMomentum ρ) t).eval lam| ^ 2 ≤
        (u + 2) ^ 2 * Real.exp (-2 * u) := by
      simpa [u, mul_assoc] using hdec
    exact (hdec'.trans hsq).trans (hmul.trans_eq (by ring))

/-- First-kind Chebyshev accelerated gossip polynomial `T_t(X / r) / T_t(1 / r)` for `0 < r < 1`
(falling back to `1` at `t = 0` and `X` at `t ≥ 1` when `r ≤ 0`). -/
@[expose]
noncomputable def chebyshevGossipPoly (r : ℝ) (t : ℕ) : ℝ[X] :=
  if r ≤ 0 then (if t = 0 then 1 else X)
  else ((Chebyshev.T ℝ t).eval r⁻¹)⁻¹ • ((Chebyshev.T ℝ t).comp (r⁻¹ • X))

/-- Definitional expansion of `Polynomial.chebyshevGossipPoly`. -/
theorem chebyshevGossipPoly_def (r : ℝ) (t : ℕ) :
    chebyshevGossipPoly r t =
      if r ≤ 0 then (if t = 0 then 1 else X)
      else ((Chebyshev.T ℝ t).eval r⁻¹)⁻¹ • ((Chebyshev.T ℝ t).comp (r⁻¹ • X)) := rfl

/-- Base case `chebyshevGossipPoly r 0 = 1`. -/
@[simp] theorem chebyshevGossipPoly_zero (r : ℝ) : chebyshevGossipPoly r 0 = 1 := by
  by_cases hr : r ≤ 0
  · simp [chebyshevGossipPoly, hr]
  · simp [chebyshevGossipPoly, hr]

/-- First-step identity `chebyshevGossipPoly r 1 = X` for every real `r`. -/
@[simp] theorem chebyshevGossipPoly_one (r : ℝ) : chebyshevGossipPoly r 1 = X := by
  by_cases hr : r ≤ 0
  · simp [chebyshevGossipPoly, hr]
  · have hr0 : r ≠ 0 := (lt_of_not_ge hr).ne'
    simp only [chebyshevGossipPoly, hr, ↓reduceIte, Nat.cast_one, Chebyshev.T_one, eval_X,
      X_comp, smul_smul, inv_inv, mul_inv_cancel₀ hr0, one_smul]

/-- Fallback formula `chebyshevGossipPoly r t = X` for `r ≤ 0` and `t ≠ 0`. -/
theorem chebyshevGossipPoly_of_nonpos {r : ℝ} (hr : r ≤ 0) {t : ℕ} (ht : t ≠ 0) :
    chebyshevGossipPoly r t = X := by
  simp [chebyshevGossipPoly, hr, ht]

private lemma chebyshevT_eval_gt_one {x : ℝ} (hx : 1 < x) (t : ℕ) :
    1 ≤ (Chebyshev.T ℝ t).eval x := by
  have hx1 : 1 ≤ x := hx.le
  have hcosh : Real.cosh (Real.arcosh x) = x := Real.cosh_arcosh hx1
  rw [← hcosh, Chebyshev.T_real_cosh]
  exact Real.one_le_cosh _

/-- Three-term polynomial recurrence for `Polynomial.chebyshevGossipPoly r (t + 2)` on
`0 < r < 1`. -/
theorem chebyshevGossipPoly_add_two {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (t : ℕ) :
    let c := fun k : ℕ ↦ (Chebyshev.T ℝ k).eval r⁻¹
    chebyshevGossipPoly r (t + 2) =
      (2 * c (t + 1) / (r * c (t + 2))) • (X * chebyshevGossipPoly r (t + 1)) -
        (c t / c (t + 2)) • chebyshevGossipPoly r t := by
  dsimp only
  have hrn : ¬ r ≤ 0 := not_le.mpr h0
  have hinv : 1 < r⁻¹ := (one_lt_inv₀ h0).mpr h1
  set c : ℕ → ℝ := fun k ↦ (Chebyshev.T ℝ k).eval r⁻¹
  have hc0 : c t ≠ 0 := (lt_of_lt_of_le zero_lt_one (chebyshevT_eval_gt_one hinv t)).ne'
  have hc1 : c (t + 1) ≠ 0 := (lt_of_lt_of_le zero_lt_one (chebyshevT_eval_gt_one hinv (t + 1))).ne'
  have hc2 : c (t + 2) ≠ 0 := (lt_of_lt_of_le zero_lt_one (chebyshevT_eval_gt_one hinv (t + 2))).ne'
  have hT_rec : Chebyshev.T ℝ ((t + 2 : ℕ) : ℤ) =
      2 * X * Chebyshev.T ℝ ((t + 1 : ℕ) : ℤ) - Chebyshev.T ℝ (t : ℤ) := by
    have h := Chebyshev.T_add_two ℝ (t : ℤ)
    push_cast at h ⊢
    exact h
  have hpoly : (Chebyshev.T ℝ ((t + 2 : ℕ) : ℤ)).comp (r⁻¹ • X) =
      (2 * r⁻¹) • (X * (Chebyshev.T ℝ ((t + 1 : ℕ) : ℤ)).comp (r⁻¹ • X)) -
        (Chebyshev.T ℝ (t : ℤ)).comp (r⁻¹ • X) := by
    have hc := congrArg (·.comp (r⁻¹ • X)) hT_rec
    simp only [sub_comp, mul_comp, ofNat_comp, X_comp] at hc
    rw [hc]
    congr 1
    simp only [Nat.cast_ofNat, smul_eq_C_mul, map_mul, map_ofNat, mul_assoc]
  have hcoeff1 : (c (t + 2))⁻¹ * (2 * r⁻¹) = (2 * c (t + 1) / (r * c (t + 2))) * (c (t + 1))⁻¹ := by
    field_simp [h0.ne', hc1, hc2]
  have hcoeff2 : (c (t + 2))⁻¹ = (c t / c (t + 2)) * (c t)⁻¹ := by
    field_simp [hc0, hc2]
  simp only [chebyshevGossipPoly, hrn, ↓reduceIte]
  rw [hpoly, smul_sub, smul_smul, hcoeff1, ← smul_smul, ← mul_smul_comm, hcoeff2, ← smul_smul]

/-- Normalization at `X = 1`: `(chebyshevGossipPoly r t).eval 1 = 1` for `0 ≤ r < 1`. -/
theorem chebyshevGossipPoly_eval_one {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (t : ℕ) :
    (chebyshevGossipPoly r t).eval 1 = 1 := by
  rcases h0.eq_or_lt with rfl | hpos
  · by_cases ht : t = 0 <;> simp [chebyshevGossipPoly, ht]
  · have hrn : ¬ r ≤ 0 := not_le.mpr hpos
    have hinv : 1 < r⁻¹ := (one_lt_inv₀ hpos).mpr h1
    have hTpos : 0 < (Chebyshev.T ℝ t).eval r⁻¹ :=
      lt_of_lt_of_le zero_lt_one (chebyshevT_eval_gt_one hinv t)
    simp only [chebyshevGossipPoly, hrn, ↓reduceIte, eval_smul, eval_comp, eval_X, smul_eq_mul,
      mul_one]
    exact inv_mul_cancel₀ hTpos.ne'

/-- Uniform Chebyshev contraction bound `|P_t^{Cheb}(λ)| ≤ 2 * (1 - √(1 - r))^t` on `[-r, r]`. -/
theorem abs_chebyshevGossipPoly_eval_le {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (t : ℕ) {lam : ℝ}
    (hlam : |lam| ≤ r) :
    |(chebyshevGossipPoly r t).eval lam| ≤ 2 * (1 - Real.sqrt (1 - r)) ^ t := by
  have hrn : ¬ r ≤ 0 := not_le.mpr h0
  have hinv : 1 < r⁻¹ := (one_lt_inv₀ h0).mpr h1
  have hTpos : 0 < (Chebyshev.T ℝ t).eval r⁻¹ :=
    lt_of_lt_of_le zero_lt_one (chebyshevT_eval_gt_one hinv t)
  simp only [chebyshevGossipPoly, hrn, ↓reduceIte, eval_smul, eval_comp, eval_X, smul_eq_mul]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hTpos)]
  have hnum : |(Chebyshev.T ℝ t).eval (r⁻¹ * lam)| ≤ 1 := by
    have harg : r⁻¹ * lam ∈ Set.Icc (-1 : ℝ) 1 := by
      have hab : |r⁻¹ * lam| ≤ 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr h0), ← div_eq_inv_mul]
        exact (div_le_one h0).mpr hlam
      exact abs_le.mp hab
    let θ := Real.arccos (r⁻¹ * lam)
    have hcos : Real.cos θ = r⁻¹ * lam := Real.cos_arccos harg.1 harg.2
    rw [← hcos, Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  have h1r_pos : 0 < 1 - Real.sqrt (1 - r) := by
    have hlt : Real.sqrt (1 - r) < 1 :=
      (Real.sqrt_lt_sqrt (by linarith) (show 1 - r < 1 by linarith)).trans_eq Real.sqrt_one
    linarith
  have hden : (1 / 2 : ℝ) * (1 - Real.sqrt (1 - r))⁻¹ ^ t ≤ (Chebyshev.T ℝ t).eval r⁻¹ := by
    set c := Real.arcosh r⁻¹
    have hcosh : Real.cosh c = r⁻¹ := Real.cosh_arcosh hinv.le
    have hsinh : Real.sinh c = Real.sqrt (1 - r ^ 2) / r := by
      rw [Real.sinh_arcosh hinv.le]
      have hid : r⁻¹ ^ 2 - 1 = (1 - r ^ 2) / r ^ 2 := by field_simp
      rw [hid, Real.sqrt_div (by nlinarith), Real.sqrt_sq h0.le]
    have hexp_neg : Real.exp (-c) = (1 - Real.sqrt (1 - r ^ 2)) / r := by
      rw [← Real.cosh_sub_sinh c, hcosh, hsinh, sub_div, one_div]
    have hexp_inv : Real.exp (-c) < 1 - Real.sqrt (1 - r) := by
      rw [hexp_neg]
      have hsq : Real.sqrt (r ^ 2) = r := Real.sqrt_sq h0.le
      have hlt := one_sub_sqrt_chebyshevGossipMomentum_gt (pow_pos h0 2) (by nlinarith)
      have hsq_eta : Real.sqrt (chebyshevGossipMomentum (r ^ 2)) =
          (1 - Real.sqrt (1 - r ^ 2)) / r := by
        rw [sqrt_chebyshevGossipMomentum (pow_pos h0 2) (by nlinarith), hsq]
      rw [hsq, hsq_eta] at hlt
      linarith
    have hexp_c_ge : (1 - Real.sqrt (1 - r))⁻¹ ≤ Real.exp c := by
      have hh := inv_anti₀ (Real.exp_pos (-c)) hexp_inv.le
      rwa [Real.exp_neg, inv_inv] at hh
    rw [← hcosh, Chebyshev.T_real_cosh, Real.cosh_eq]
    have hpow_ge : (1 - Real.sqrt (1 - r))⁻¹ ^ t ≤ Real.exp ((t : ℝ) * c) := by
      calc (1 - Real.sqrt (1 - r))⁻¹ ^ t ≤ (Real.exp c) ^ t :=
            pow_le_pow_left₀ (inv_pos.mpr h1r_pos).le hexp_c_ge t
        _ = Real.exp (t * c) := (Real.exp_natCast_mul t c).symm
    have heneg_nonneg : 0 ≤ Real.exp (-((t : ℝ) * c)) := (Real.exp_pos _).le
    push_cast
    linarith
  have hden_pos : 0 < (1 / 2 : ℝ) * (1 - Real.sqrt (1 - r))⁻¹ ^ t := by positivity
  have hinv_le : ((Chebyshev.T ℝ t).eval r⁻¹)⁻¹ ≤ 2 * (1 - Real.sqrt (1 - r)) ^ t := by
    have h1 := inv_anti₀ hden_pos hden
    have heq : ((1 / 2 : ℝ) * (1 - Real.sqrt (1 - r))⁻¹ ^ t)⁻¹ =
        2 * (1 - Real.sqrt (1 - r)) ^ t := by
      rw [mul_inv, inv_pow, inv_inv]; norm_num
    rwa [heq] at h1
  calc ((Chebyshev.T ℝ t).eval r⁻¹)⁻¹ * |(Chebyshev.T ℝ t).eval (r⁻¹ * lam)|
      ≤ ((Chebyshev.T ℝ t).eval r⁻¹)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hnum (inv_pos.mpr hTpos).le
    _ = ((Chebyshev.T ℝ t).eval r⁻¹)⁻¹ := mul_one _
    _ ≤ 2 * (1 - Real.sqrt (1 - r)) ^ t := hinv_le

private lemma abs_chebyshevGossipPoly_eval_sq_le_of_exp {r c : ℝ} (h0 : 0 < r) (h1 : r < 1)
    {t : ℕ} (ht : c ≤ 2 * Real.sqrt (1 - r) * t) {lam : ℝ} (hlam : |lam| ≤ r) :
    |(chebyshevGossipPoly r t).eval lam| ^ 2 ≤ 4 * Real.exp (-c) := by
  set d := Real.sqrt (1 - r)
  have hd0 : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hd1 : d < 1 := by
    calc d = Real.sqrt (1 - r) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  have hpow : (1 - d) ^ t ≤ Real.exp (-d * t) := by
    have h1d : 1 - d ≤ Real.exp (-d) := by linarith [Real.add_one_le_exp (-d)]
    calc (1 - d) ^ t ≤ (Real.exp (-d)) ^ t := pow_le_pow_left₀ (by linarith) h1d t
      _ = Real.exp (t * -d) := (Real.exp_natCast_mul t (-d)).symm
      _ = Real.exp (-d * t) := by ring_nf
  have h1 : |(chebyshevGossipPoly r t).eval lam| ≤ 2 * Real.exp (-d * t) :=
    (abs_chebyshevGossipPoly_eval_le h0 h1 t hlam).trans
      (mul_le_mul_of_nonneg_left hpow zero_le_two)
  have hsq : |(chebyshevGossipPoly r t).eval lam| ^ 2 ≤ 4 * Real.exp (-2 * (d * t)) := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow, ← Real.exp_natCast_mul] at hs
    convert hs using 1
    ring_nf
  have hexp : Real.exp (-2 * (d * t)) ≤ Real.exp (-c) :=
    Real.exp_le_exp.mpr (by linarith)
  exact hsq.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))

/-- For `T ≥ log (2 * √2) / √(1 - r)`, the Chebyshev gossip polynomial satisfies
`|P_T^{Cheb}(λ)|^2 ≤ 1 / 2` uniformly on `[-r, r]`. -/
theorem abs_chebyshevGossipPoly_eval_sq_le_half {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {t : ℕ}
    (ht : Real.log (2 * Real.sqrt 2) / Real.sqrt (1 - r) ≤ t) {lam : ℝ} (hlam : |lam| ≤ r) :
    |(chebyshevGossipPoly r t).eval lam| ^ 2 ≤ 1 / 2 := by
  have hd0 : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr (by linarith)
  have h2dt : Real.log 8 ≤ 2 * Real.sqrt (1 - r) * t := by
    have h8 : Real.log 8 = 2 * Real.log (2 * Real.sqrt 2) := by
      rw [show (8 : ℝ) = (2 * Real.sqrt 2) ^ 2 by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)], Real.log_pow]
      norm_num
    have hdt : Real.log (2 * Real.sqrt 2) ≤ Real.sqrt (1 - r) * t := by
      calc Real.log (2 * Real.sqrt 2) =
            Real.sqrt (1 - r) * (Real.log (2 * Real.sqrt 2) / Real.sqrt (1 - r)) := by field_simp
        _ ≤ Real.sqrt (1 - r) * t := mul_le_mul_of_nonneg_left ht hd0.le
    linarith
  have hle := abs_chebyshevGossipPoly_eval_sq_le_of_exp h0 h1 h2dt hlam
  rw [Real.exp_neg, Real.exp_log (by norm_num)] at hle
  linarith

/-- For any target accuracy `0 < ε` and `T ≥ log (4 / ε) / (2 * √(1 - r))`, the Chebyshev gossip
polynomial satisfies `|P_T^{Cheb}(λ)|^2 ≤ ε` uniformly on `[-r, r]`. -/
theorem abs_chebyshevGossipPoly_eval_sq_le_of_eps {r ε : ℝ} (h0 : 0 < r) (h1 : r < 1) (hε : 0 < ε)
    {t : ℕ} (ht : Real.log (4 / ε) / (2 * Real.sqrt (1 - r)) ≤ t) {lam : ℝ} (hlam : |lam| ≤ r) :
    |(chebyshevGossipPoly r t).eval lam| ^ 2 ≤ ε := by
  have hd0 : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr (by linarith)
  have h2dt : Real.log (4 / ε) ≤ 2 * Real.sqrt (1 - r) * t := by
    calc Real.log (4 / ε) =
          (2 * Real.sqrt (1 - r)) * (Real.log (4 / ε) / (2 * Real.sqrt (1 - r))) := by field_simp
      _ ≤ 2 * Real.sqrt (1 - r) * t := mul_le_mul_of_nonneg_left ht (by positivity)
  have hle := abs_chebyshevGossipPoly_eval_sq_le_of_exp h0 h1 h2dt hlam
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hle
  linarith

end Polynomials

end Polynomial
