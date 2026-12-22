module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Iterated Derivatives, Terminating Taylor Expansion, and Connection Formula for `₂F₁`

This module develops higher-order differentiation, boundary limits, terminating Taylor expansions
around `z = 1`, real Gamma duplication and half-integer reflection helpers, and an unconditional
proof under standard Lean axioms of Gauss's two-branch hypergeometric connection formula on `(0,
1)`:

1. **Smoothness, iterated derivatives, and left boundary limit**:
   `contDiffOn_ordinaryHypergeometric` on the open unit ball, the `k`-th derivative formula
   `iteratedDeriv_ordinaryHypergeometric`, and the radial limit
   `Real.tendsto_ordinaryHypergeometric_one_left` as `x → 1⁻` for `0 < c - a - b`.
2. **Terminating `₂F₁(a, -m; c; r)` around `r = 1`**: closed-form `k`-th derivative at `r = 1`
   (`iteratedDeriv_ordinaryHypergeometric_neg_natCast_right_at_one`) via Chu–Vandermonde and exact
   degree-`m` Taylor polynomial expansion around `r = 1`
   (`ordinaryHypergeometric_neg_natCast_right_taylor_one`).
3. **Real Gamma duplication and half-integer reflection**: `Real.Gamma_two_mul_eq` and
   `Real.Gamma_neg_half_odd_mul_Gamma_one_add`.
4. **Gauss's connection formula on `(0, 1)`**: `Real.ordinaryHypergeometric_connection_one_sub` for
   all `a b c : ℝ` with `∀ n : ℕ, c + n ≠ 0` and `∀ k : ℤ, c - a - b ≠ k`, proved via Abel's
   Wronskian identity for Gauss's hypergeometric ODE, Euler's reflection formula and transformation,
   inductive parameter-shift lifting by differentiation, and continuity in `(a, b, c)`.
5. **Non-vacuity witnesses**: concrete evaluations verifying `iteratedDeriv_ordinaryHypergeometric`
   and `Real.ordinaryHypergeometric_connection_one_sub`.

## Main declarations

* `Hypergeometric.contDiffOn_ordinaryHypergeometric`,
  `Hypergeometric.iteratedDeriv_ordinaryHypergeometric`,
  `Hypergeometric.iteratedDeriv_ordinaryHypergeometric_neg_natCast_right_at_one`,
  `Hypergeometric.ordinaryHypergeometric_neg_natCast_right_taylor_one`.
* `Real.tendsto_ordinaryHypergeometric_one_left`, `Real.Gamma_two_mul_eq`,
  `Real.Gamma_neg_half_odd_mul_Gamma_one_add`,
  `Real.ordinaryHypergeometric_connection_one_sub`.
* `Hypergeometric.iteratedDeriv_ordinaryHypergeometric_witness`,
  `Real.ordinaryHypergeometric_connection_one_sub_witness`.
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology Real

namespace Hypergeometric

/-! ### 1. Smoothness and Iterated Derivatives on the Unit Ball -/
section IteratedDeriv

variable {𝕂 : Type*} [RCLike 𝕂]

/-- `ordinaryHypergeometric a b c` is `C^∞` on the open unit ball `Metric.ball 0 1`. -/
theorem contDiffOn_ordinaryHypergeometric (a b c : 𝕂) {n : WithTop ℕ∞} :
    ContDiffOn 𝕂 n (ordinaryHypergeometric a b c : 𝕂 → 𝕂) (Metric.ball 0 1) :=
  ((TauCeti.analyticOnNhd_ordinaryHypergeometric 𝕂 a b c).contDiffOn
    Metric.isOpen_ball.uniqueDiffOn).of_le le_top

/-- **Iterated derivative of Gauss's hypergeometric function** on `‖z‖ < 1`: assuming
`c + n ≠ 0` for all `n : ℕ`, for every `k : ℕ`,
`iteratedDeriv k (₂F₁ a b c) z = ((a)_k * (b)_k / (c)_k) * ₂F₁(a + k, b + k; c + k; z)`. -/
theorem iteratedDeriv_ordinaryHypergeometric (a b : 𝕂) {c : 𝕂} (hc : ∀ n : ℕ, c + n ≠ 0)
    (k : ℕ) {z : 𝕂} (hz : ‖z‖ < 1) :
    iteratedDeriv k (ordinaryHypergeometric a b c) z =
      ((ascPochhammer 𝕂 k).eval a * (ascPochhammer 𝕂 k).eval b / (ascPochhammer 𝕂 k).eval c) *
        ordinaryHypergeometric (a + k) (b + k) (c + k) z := by
  induction k generalizing a b c with
  | zero => simp
  | succ k ih =>
    have hc0 : c ≠ 0 := by simpa using hc 0
    have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : 𝕂)] using hc (n + 1)
    have hd_nhd : deriv (ordinaryHypergeometric a b c) =ᶠ[𝓝 z]
        fun w ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : 𝕂) 1 by
        simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact deriv_ordinaryHypergeometric a b hc hw
    rw [iteratedDeriv_succ', hd_nhd.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
      ih (a + 1) (b + 1) hc1]
    have hck_ne : (ascPochhammer 𝕂 k).eval (c + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact hc1 j (by linear_combination hj)
    rw [TauCeti.ascPochhammer_succ_eval_left k a, TauCeti.ascPochhammer_succ_eval_left k b,
      TauCeti.ascPochhammer_succ_eval_left k c, Nat.cast_succ,
      show a + 1 + (k : 𝕂) = a + (k + 1) by ring,
      show b + 1 + (k : 𝕂) = b + (k + 1) by ring,
      show c + 1 + (k : 𝕂) = c + (k + 1) by ring]
    field_simp [hc0, hck_ne]

end IteratedDeriv

/-! ### 2. Terminating `₂F₁(a, -m; c; r)` Derivatives and Taylor Expansion at `r = 1` -/
section TerminatingTaylor

private lemma ordinaryHypergeometric_neg_natCast_right_eq_sum (a : ℝ) (m : ℕ) (c r : ℝ) :
    ordinaryHypergeometric a (-(m : ℝ)) c r =
      ∑ j ∈ range (m + 1), ordinaryHypergeometricCoefficient a (-(m : ℝ)) c j * r ^ j := by
  rw [ordinaryHypergeometric_symm, ordinaryHypergeometric_neg_natCast_eq_sum]
  exact sum_congr rfl fun j _ ↦ by simp only [ordinaryHypergeometricCoefficient]; ring

private lemma contDiffAt_const_mul_pow (α : ℝ) (j k : ℕ) (r : ℝ) :
    ContDiffAt ℝ k (fun x : ℝ ↦ α * x ^ j) r :=
  (contDiffAt_const (c := α)).mul (contDiffAt_id.pow j)

private lemma iteratedDeriv_ordinaryHypergeometric_neg_natCast_right_all (a : ℝ) (m : ℕ) {c : ℝ}
    (hc : ∀ j < m, c + j ≠ 0) (k : ℕ) (hkm : k ≤ m) (r : ℝ) :
    iteratedDeriv k (ordinaryHypergeometric a (-(m : ℝ)) c) r =
      ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (-(m : ℝ)) /
        (ascPochhammer ℝ k).eval c) *
      ordinaryHypergeometric (a + k) (-((m - k : ℕ) : ℝ)) (c + k) r := by
  have hfn : ordinaryHypergeometric a (-(m : ℝ)) c = fun x ↦
      ∑ j ∈ range (m + 1), ordinaryHypergeometricCoefficient a (-(m : ℝ)) c j * x ^ j :=
    funext (ordinaryHypergeometric_neg_natCast_right_eq_sum a m c)
  rw [hfn, iteratedDeriv_fun_sum (fun j _ ↦ contDiffAt_const_mul_pow _ j k r)]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  rw [ordinaryHypergeometric_neg_natCast_right_eq_sum, mul_sum,
    show m + 1 = k + (m - k + 1) by omega, sum_range_add]
  have hlow : ∑ j ∈ range k, ordinaryHypergeometricCoefficient a (-(m : ℝ)) c j *
      ((j.descFactorial k : ℝ) * r ^ (j - k)) = 0 :=
    sum_eq_zero fun j hj ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hj), Nat.cast_zero, zero_mul, mul_zero]
  rw [hlow, zero_add]
  refine sum_congr rfl fun i hi ↦ ?_
  have hik : i + k ≤ m := by have := mem_range.mp hi; omega
  have hck_ne : (ascPochhammer ℝ k).eval c ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, hj, hjc⟩
    exact hc j (by omega) (by linear_combination hjc)
  have hcik_ne : (ascPochhammer ℝ i).eval (c + k) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, hj, hjc⟩
    exact hc (k + j) (by omega) (by push_cast; linear_combination hjc)
  have hdesc : ((k + i).descFactorial k : ℝ) * (i ! : ℝ) = ((k + i)! : ℝ) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (k + i) k
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k + i)
    rw [Nat.add_sub_cancel_left] at h2
    exact_mod_cast (by rw [h1]; linarith : (k + i).descFactorial k * i ! = (k + i)!)
  have hfac_i : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hdesc_div : ((k + i)! : ℝ)⁻¹ * ((k + i).descFactorial k : ℝ) = (i ! : ℝ)⁻¹ := by
    rw [← hdesc]; field_simp [hfac_i]
  rw [Nat.add_sub_cancel_left]
  simp only [ordinaryHypergeometricCoefficient, TauCeti.ascPochhammer_add_eval]
  rw [show -(m : ℝ) + (k : ℝ) = -((m - k : ℕ) : ℝ) by rw [Nat.cast_sub hkm]; ring]
  have hpull : (((k + i)! : ℝ)⁻¹ * ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ i).eval (a + k)) *
      ((ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ i).eval (-((m - k : ℕ) : ℝ))) *
      ((ascPochhammer ℝ k).eval c * (ascPochhammer ℝ i).eval (c + k))⁻¹) *
      (((k + i).descFactorial k : ℝ) * r ^ i) =
    (((k + i)! : ℝ)⁻¹ * ((k + i).descFactorial k : ℝ)) *
      ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ i).eval (a + k) *
        ((ascPochhammer ℝ k).eval (-(m : ℝ)) * (ascPochhammer ℝ i).eval (-((m - k : ℕ) : ℝ))) *
        ((ascPochhammer ℝ k).eval c * (ascPochhammer ℝ i).eval (c + k))⁻¹ * r ^ i) := by ring
  rw [hpull, hdesc_div]; field_simp [hfac_i, hck_ne, hcik_ne]

/-- **Closed-form `k`-th derivative of terminating `₂F₁(a, -m; c; r)` at `r = 1`**: for `k ≤ m`
and `c + j ≠ 0` (`∀ j < m`),
`iteratedDeriv k (₂F₁ a (-m) c) 1 = ((a)_k (-m)_k / (c)_k) * ((c - a)_{m - k} / (c + k)_{m - k})`.
-/
theorem iteratedDeriv_ordinaryHypergeometric_neg_natCast_right_at_one (a : ℝ) (m k : ℕ)
    (hkm : k ≤ m) {c : ℝ} (hc : ∀ j < m, c + j ≠ 0) :
    iteratedDeriv k (ordinaryHypergeometric a (-(m : ℝ)) c) 1 =
      ((ascPochhammer ℝ k).eval a * (ascPochhammer ℝ k).eval (-(m : ℝ)) /
        (ascPochhammer ℝ k).eval c) *
      ((ascPochhammer ℝ (m - k)).eval (c - a) / (ascPochhammer ℝ (m - k)).eval (c + k)) := by
  have hc_sub : ∀ j < m - k, (c + k) + j ≠ 0 := fun j hj ↦ by
    simpa [add_assoc, ← Nat.cast_add] using hc (k + j) (by omega)
  rw [iteratedDeriv_ordinaryHypergeometric_neg_natCast_right_all a m hc k hkm 1,
    ordinaryHypergeometric_symm, ordinaryHypergeometric_neg_natCast_one (m - k) (a + k) hc_sub,
    show c + (k : ℝ) - (a + (k : ℝ)) = c - a by ring]

/-- **Exact Taylor expansion around `r = 1`** of the terminating hypergeometric polynomial
`₂F₁(a, -m; c; r)`: for every `r : ℝ`,
`₂F₁(a, -m; c; r) = ∑_{k=0}^{m} (iteratedDeriv k (₂F₁ a (-m) c) 1 / k!) * (r - 1)^k`. -/
theorem ordinaryHypergeometric_neg_natCast_right_taylor_one (a : ℝ) (m : ℕ) (c r : ℝ) :
    ordinaryHypergeometric a (-(m : ℝ)) c r =
      ∑ k ∈ range (m + 1),
        (iteratedDeriv k (ordinaryHypergeometric a (-(m : ℝ)) c) 1 / (k ! : ℝ)) *
          (r - 1) ^ k := by
  have hfn : ordinaryHypergeometric a (-(m : ℝ)) c = fun x ↦
      ∑ j ∈ range (m + 1), ordinaryHypergeometricCoefficient a (-(m : ℝ)) c j * x ^ j :=
    funext (ordinaryHypergeometric_neg_natCast_right_eq_sum a m c)
  have hpow : ∀ j ≤ m, r ^ j =
      ∑ k ∈ range (m + 1), (iteratedDeriv k (fun x : ℝ ↦ x ^ j) 1 / (k ! : ℝ)) * (r - 1) ^ k := by
    intro j hjm
    have hbin : r ^ j = ∑ k ∈ range (j + 1), (j.choose k : ℝ) * (r - 1) ^ k := by
      simpa [add_sub_cancel, one_pow, mul_one, mul_comm] using add_pow (r - 1) (1 : ℝ) j
    rw [hbin, sum_subset (range_mono (by omega : j + 1 ≤ m + 1))]
    · refine sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDeriv_pow, one_pow, mul_one, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
    · intro k _ hk_not
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_range, not_lt] at hk_not; omega), Nat.cast_zero,
        zero_mul]
  rw [ordinaryHypergeometric_neg_natCast_right_eq_sum]
  calc ∑ j ∈ range (m + 1), ordinaryHypergeometricCoefficient a (-(m : ℝ)) c j * r ^ j
      = ∑ j ∈ range (m + 1), ordinaryHypergeometricCoefficient a (-(m : ℝ)) c j *
          ∑ k ∈ range (m + 1),
            (iteratedDeriv k (fun x : ℝ ↦ x ^ j) 1 / (k ! : ℝ)) * (r - 1) ^ k :=
        sum_congr rfl fun j hj ↦ by rw [hpow j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
    _ = ∑ k ∈ range (m + 1),
          (∑ j ∈ range (m + 1), ordinaryHypergeometricCoefficient a (-(m : ℝ)) c j *
            iteratedDeriv k (fun x : ℝ ↦ x ^ j) 1) / (k ! : ℝ) * (r - 1) ^ k := by
        simp_rw [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun k _ ↦ by
          rw [sum_div, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    _ = _ := sum_congr rfl fun k _ ↦ by
        congr 2; rw [hfn, iteratedDeriv_fun_sum (fun j _ ↦ contDiffAt_const_mul_pow _ j k 1)]
        exact sum_congr rfl fun _ _ ↦ (iteratedDeriv_const_mul_field _ _).symm

end TerminatingTaylor

end Hypergeometric

namespace Real

/-! ### 3. Boundary Limit at `x → 1⁻` and Gamma Duplication / Reflection Helpers -/
section BoundaryAndGamma

/-- **Left boundary limit of `₂F₁(a, b; c; x)` at `x = 1`**: when `c + n ≠ 0` (`∀ n : ℕ`) and
`0 < c - a - b`, `₂F₁(a, b; c; x)` tends to `Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b))` as
`x → 1⁻`. -/
theorem tendsto_ordinaryHypergeometric_one_left {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b) :
    Tendsto (ordinaryHypergeometric a b c) (𝓝[<] 1)
      (𝓝 (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)))) := by
  rw [← tsum_ordinaryHypergeometricCoefficient hc hcab]
  have hdom : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n * x ^ n)
      (𝓝[<] 1) (𝓝 (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n)) := by
    refine tendsto_tsum_of_dominated_convergence
      (summable_ordinaryHypergeometricCoefficient hc hcab) (fun n ↦ ?_) ?_
    · have hpow : Tendsto (fun x : ℝ ↦ x ^ n) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ n)) :=
        (continuous_pow n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hpow.const_mul (ordinaryHypergeometricCoefficient a b c n)
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx n
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx.1]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
  refine hdom.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  exact (hasSum_ordinaryHypergeometric a b c
    (by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2)).tsum_eq

/-- **Legendre's duplication formula in isolated `Γ(2s)` form**: for every `s : ℝ`,
`Γ(2 * s) = 2 ^ (2 * s - 1) * (Γ(s) * Γ(s + 1 / 2) / Γ(1 / 2))`. -/
theorem Gamma_two_mul_eq (s : ℝ) :
    Real.Gamma (2 * s) =
      (2 : ℝ) ^ (2 * s - 1) * (Real.Gamma s * Real.Gamma (s + 1 / 2) / Real.Gamma (1 / 2)) := by
  have hsqrt_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpow : (2 : ℝ) ^ (2 * s - 1) * (2 : ℝ) ^ (1 - 2 * s) = 1 := by
    rw [← Real.rpow_add two_pos, show (2 * s - 1) + (1 - 2 * s) = 0 by ring, Real.rpow_zero]
  rw [Real.Gamma_one_half_eq, Real.Gamma_mul_Gamma_add_half s]
  calc Real.Gamma (2 * s) = Real.Gamma (2 * s) * ((2 : ℝ) ^ (2 * s - 1) * (2 : ℝ) ^ (1 - 2 * s)) :=
        by rw [hpow, mul_one]
    _ = _ := by field_simp [hsqrt_ne]

/-- **Half-integer Gamma reflection identity**: for every `m : ℕ`,
`Γ(-(2m + 1)/2) * Γ(1 + (2m + 1)/2) = (-1)^(m + 1) * π`. -/
theorem Gamma_neg_half_odd_mul_Gamma_one_add (m : ℕ) :
    Real.Gamma (-((2 * m + 1 : ℕ) : ℝ) / 2) * Real.Gamma (1 + ((2 * m + 1 : ℕ) : ℝ) / 2) =
      (-1 : ℝ) ^ (m + 1) * π := by
  have href := Real.Gamma_mul_Gamma_one_sub (-((2 * m + 1 : ℕ) : ℝ) / 2)
  rw [show 1 - -((2 * m + 1 : ℕ) : ℝ) / 2 = 1 + ((2 * m + 1 : ℕ) : ℝ) / 2 by ring] at href
  have hsin : Real.sin (π * (-((2 * m + 1 : ℕ) : ℝ) / 2)) = (-1 : ℝ) ^ (m + 1) := by
    rw [show π * (-((2 * m + 1 : ℕ) : ℝ) / 2) = -(π / 2 + (m : ℝ) * π) by push_cast; ring,
      Real.sin_neg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, pow_succ]; ring
  have hpow : ((-1 : ℝ) ^ (m + 1))⁻¹ = (-1 : ℝ) ^ (m + 1) := by
    rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, pow_mul]; norm_num
    · rw [hk, pow_add, pow_mul]; norm_num
  rw [href, hsin, div_eq_mul_inv, hpow, mul_comm]

end BoundaryAndGamma

/-! ### 4. Gauss's Two-Branch Hypergeometric Connection Formula on `(0, 1)` -/
section ConnectionFormula

private lemma mul_rpow_sub_one {t : ℝ} (ht : 0 < t) (q : ℝ) : t * t ^ (q - 1) = t ^ q := by
  calc t * t ^ (q - 1) = t ^ (1 : ℝ) * t ^ (q - 1) := by rw [Real.rpow_one]
    _ = t ^ (1 + (q - 1)) := (Real.rpow_add ht 1 (q - 1)).symm
    _ = t ^ q := by ring_nf

private lemma hasDerivAt_one_sub_rpow (p : ℝ) {x : ℝ} (hx : 0 < 1 - x) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ p) (-p * (1 - x) ^ (p - 1)) x :=
  (((hasDerivAt_id x).const_sub (1 : ℝ)).rpow_const (Or.inl hx.ne') (p := p)).congr_deriv
    (by dsimp only [id_eq]; ring)

private lemma hasDerivAt_hg_comp_one_sub (a b : ℝ) {γ : ℝ} (hγ : ∀ n : ℕ, γ + n ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ ordinaryHypergeometric a b γ (1 - t))
      (-(a * b / γ * ordinaryHypergeometric (a + 1) (b + 1) (γ + 1) (1 - x))) x := by
  have h1x : ‖(1 : ℝ) - x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx.2)]; linarith [hx.1]
  exact ((hasDerivAt_ordinaryHypergeometric a b hγ h1x).comp x
    ((hasDerivAt_id x).const_sub (1 : ℝ))).congr_deriv (by ring)

private lemma hasDerivAt_second_branch (a b c : ℝ) (hcab : ∀ k : ℤ, c - a - b ≠ k)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t ↦ (1 - t) ^ (c - a - b) *
        ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - t))
      (-(c - a - b) * (1 - x) ^ (c - a - b - 1) *
          ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - x) -
        (1 - x) ^ (c - a - b) *
          ((c - a) * (c - b) / (c - a - b + 1) *
            ordinaryHypergeometric (c - a + 1) (c - b + 1) (c - a - b + 1 + 1) (1 - x))) x := by
  have hγ : ∀ n : ℕ, (c - a - b + 1) + n ≠ 0 := fun n h ↦
    hcab (-(n + 1 : ℕ)) (by push_cast; linarith)
  exact ((hasDerivAt_one_sub_rpow (c - a - b) (sub_pos.mpr hx.2)).mul
    (hasDerivAt_hg_comp_one_sub (c - a) (c - b) hγ hx)).congr_deriv (by ring)

private lemma deriv_ordinaryHypergeometric_eventuallyEq (a b : ℝ) {c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {z : ℝ} (hz : ‖z‖ < 1) :
    deriv (ordinaryHypergeometric a b c) =ᶠ[𝓝 z]
      fun w ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℝ) 1 by
    simpa [Metric.mem_ball, dist_zero_right] using hz)] with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  exact deriv_ordinaryHypergeometric a b hc hw

private lemma hasDerivAt_ode_branch_one (a b c : ℝ) (hcab : ∀ k : ℤ, c - a - b ≠ k)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let y₁ : ℝ → ℝ := fun t ↦ ordinaryHypergeometric a b (a + b - c + 1) (1 - t)
    DifferentiableAt ℝ (deriv y₁) x ∧
    x * (1 - x) * deriv (deriv y₁) x + (c - (a + b + 1) * x) * deriv y₁ x - a * b * y₁ x = 0 := by
  intro y₁
  have hγ : ∀ n : ℕ, (a + b - c + 1) + n ≠ 0 := fun n h ↦
    hcab ((n + 1 : ℕ) : ℤ) (by push_cast; linarith)
  have hγ1 : ∀ n : ℕ, (a + b - c + 1 + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hγ (n + 1)
  have h1x : ‖(1 : ℝ) - x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hx.2)]; linarith [hx.1]
  have hd_eq : deriv y₁ =ᶠ[𝓝 x] fun t ↦ -(a * b / (a + b - c + 1) *
      ordinaryHypergeometric (a + 1) (b + 1) (a + b - c + 1 + 1) (1 - t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using
      (hasDerivAt_hg_comp_one_sub a b hγ ht).deriv
  have hd2 : HasDerivAt (deriv y₁)
      ((a * b / (a + b - c + 1)) * ((a + 1) * (b + 1) / (a + b - c + 1 + 1) *
        ordinaryHypergeometric (a + 1 + 1) (b + 1 + 1) (a + b - c + 1 + 1 + 1) (1 - x))) x :=
    ((((hasDerivAt_hg_comp_one_sub (a + 1) (b + 1) hγ1 hx).const_mul _).neg).congr_of_eventuallyEq
      hd_eq).congr_deriv (by ring)
  refine ⟨hd2.differentiableAt, ?_⟩
  have hfd2 : deriv (deriv (ordinaryHypergeometric a b (a + b - c + 1))) (1 - x) =
      deriv (deriv y₁) x := by
    rw [(deriv_ordinaryHypergeometric_eventuallyEq a b hγ h1x).deriv_eq,
      ((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hγ1 h1x).const_mul _).deriv, hd2.deriv]
  rw [← hfd2, (hasDerivAt_hg_comp_one_sub a b hγ hx).deriv,
    ← deriv_ordinaryHypergeometric a b hγ h1x]
  linear_combination ordinaryHypergeometric_ode a b hγ h1x

private lemma hasDerivAt_ode_branch_two (a b c : ℝ) (hcab : ∀ k : ℤ, c - a - b ≠ k)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let y₂ : ℝ → ℝ := fun t ↦ (1 - t) ^ (c - a - b) *
      ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - t)
    DifferentiableAt ℝ (deriv y₂) x ∧
    x * (1 - x) * deriv (deriv y₂) x + (c - (a + b + 1) * x) * deriv y₂ x - a * b * y₂ x = 0 := by
  intro y₂
  set p : ℝ := c - a - b
  set g : ℝ → ℝ := ordinaryHypergeometric (c - a) (c - b) (p + 1)
  have hγ : ∀ n : ℕ, (p + 1) + n ≠ 0 := fun n h ↦ hcab (-(n + 1 : ℕ)) (by push_cast; linarith)
  have hγ1 : ∀ n : ℕ, (p + 1 + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hγ (n + 1)
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have h1x : ‖(1 : ℝ) - x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos h1x_pos]; linarith [hx.1]
  have hd_eq : deriv y₂ =ᶠ[𝓝 x] fun t ↦ -p * (1 - t) ^ (p - 1) * g (1 - t) -
      (1 - t) ^ p * (((c - a) * (c - b) / (p + 1)) *
        ordinaryHypergeometric (c - a + 1) (c - b + 1) (p + 1 + 1) (1 - t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using
      (hasDerivAt_second_branch a b c hcab ht).deriv
  have hdg : deriv g (1 - x) = (c - a) * (c - b) / (p + 1) *
      ordinaryHypergeometric (c - a + 1) (c - b + 1) (p + 1 + 1) (1 - x) :=
    deriv_ordinaryHypergeometric (c - a) (c - b) hγ h1x
  have hg1 : HasDerivAt (fun t ↦ g (1 - t)) (-deriv g (1 - x)) x := by
    have h := hasDerivAt_hg_comp_one_sub (c - a) (c - b) hγ hx; rwa [← hdg] at h
  have hg2_val : deriv (deriv g) (1 - x) = ((c - a) * (c - b) / (p + 1)) *
      ((c - a + 1) * (c - b + 1) / (p + 1 + 1) *
        ordinaryHypergeometric (c - a + 1 + 1) (c - b + 1 + 1) (p + 1 + 1 + 1) (1 - x)) := by
    rw [(deriv_ordinaryHypergeometric_eventuallyEq (c - a) (c - b) hγ h1x).deriv_eq,
      ((hasDerivAt_ordinaryHypergeometric (c - a + 1) (c - b + 1) hγ1 h1x).const_mul _).deriv]
  have hd_g1 : HasDerivAt (fun t ↦ ((c - a) * (c - b) / (p + 1)) *
      ordinaryHypergeometric (c - a + 1) (c - b + 1) (p + 1 + 1) (1 - t))
      (-deriv (deriv g) (1 - x)) x :=
    ((hasDerivAt_hg_comp_one_sub (c - a + 1) (c - b + 1) hγ1 hx).const_mul _).congr_deriv
      (by rw [hg2_val]; ring)
  have hd2_raw : HasDerivAt (deriv y₂)
      (p * (p - 1) * (1 - x) ^ (p - 2) * g (1 - x) + 2 * p * (1 - x) ^ (p - 1) * deriv g (1 - x) +
        (1 - x) ^ p * deriv (deriv g) (1 - x)) x := by
    refine (((((hasDerivAt_one_sub_rpow (p - 1) h1x_pos).const_mul (-p)).mul hg1).sub
      ((hasDerivAt_one_sub_rpow p h1x_pos).mul hd_g1)).congr_of_eventuallyEq hd_eq).congr_deriv ?_
    rw [← hdg, show p - 1 - 1 = p - 2 by ring]; ring
  refine ⟨hd2_raw.differentiableAt, ?_⟩
  have hrp2 : (1 - x) * (1 - x) ^ (p - 2) = (1 - x) ^ (p - 1) := by
    simpa [show p - 1 - 1 = p - 2 by ring] using mul_rpow_sub_one h1x_pos (p - 1)
  have hrp1 : (1 - x) * (1 - x) ^ (p - 1) = (1 - x) ^ p := mul_rpow_sub_one h1x_pos p
  have hdy₂ : deriv y₂ x = -p * (1 - x) ^ (p - 1) * g (1 - x) - (1 - x) ^ p * deriv g (1 - x) := by
    rw [(hasDerivAt_second_branch a b c hcab hx).deriv, ← hdg]
  have hA1 : x * (1 - x) * (p * (p - 1) * (1 - x) ^ (p - 2)) -
      (c - (a + b + 1) * x) * p * (1 - x) ^ (p - 1) = -p * c * (1 - x) ^ p := by
    have h1 : x * (1 - x) * (p * (p - 1) * (1 - x) ^ (p - 2)) =
        p * (p - 1) * x * (1 - x) ^ (p - 1) := by
      linear_combination p * (p - 1) * x * hrp2
    have h2 : p * (p - 1) * x - (c - (a + b + 1) * x) * p = -p * c * (1 - x) := by
      dsimp only [p]; ring
    rw [h1, ← sub_mul, h2, mul_assoc, hrp1]
  have hB1 : x * (1 - x) * (2 * p * (1 - x) ^ (p - 1)) = 2 * p * x * (1 - x) ^ p := by
    linear_combination 2 * p * x * hrp1
  have hode := ordinaryHypergeometric_ode (c - a) (c - b) hγ h1x
  rw [hd2_raw.deriv, hdy₂]
  have hmul1 : -p * c - a * b = -(c - a) * (c - b) := by dsimp only [p]; ring
  have hmul2 : 2 * p * x - (c - (a + b + 1) * x) =
      p + 1 - (c - a + (c - b) + 1) * (1 - x) := by dsimp only [p]; ring
  linear_combination g (1 - x) * hA1 + deriv g (1 - x) * hB1 +
    ((1 - x) ^ p * g (1 - x)) * hmul1 + ((1 - x) ^ p * deriv g (1 - x)) * hmul2 +
    (1 - x) ^ p * hode

private lemma abel_wronskian_const {a b c : ℝ} {u v : ℝ → ℝ}
    (hu1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ u x)
    (hu2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv u) x)
    (hv1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ v x)
    (hv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv v) x)
    (hode_u : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      x * (1 - x) * deriv (deriv u) x + (c - (a + b + 1) * x) * deriv u x - a * b * u x = 0)
    (hode_v : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      x * (1 - x) * deriv (deriv v) x + (c - (a + b + 1) * x) * deriv v x - a * b * v x = 0) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      x ^ c * (1 - x) ^ (a + b - c + 1) * (u x * deriv v x - deriv u x * v x) = C := by
  let W : ℝ → ℝ := fun x ↦ x ^ c * (1 - x) ^ (a + b - c + 1) * (u x * deriv v x - deriv u x * v x)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt W 0 x := fun x hx ↦ by
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
    have h1x : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (a + b - c + 1))
        (-(a + b - c + 1) * (1 - x) ^ (a + b - c)) x :=
      (hasDerivAt_one_sub_rpow (a + b - c + 1) h1x_pos).congr_deriv (by ring_nf)
    have hwr : HasDerivAt (fun t ↦ u t * deriv v t - deriv u t * v t)
        (u x * deriv (deriv v) x - deriv (deriv u) x * v x) x :=
      (((hu1 x hx).hasDerivAt.mul (hv2 x hx).hasDerivAt).sub
        ((hu2 x hx).hasDerivAt.mul (hv1 x hx).hasDerivAt)).congr_deriv (by ring)
    refine (((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).mul h1x).mul hwr).congr_deriv ?_
    simp only [Pi.mul_apply]
    have h1x_eq : (1 - x) * (1 - x) ^ (a + b - c) = (1 - x) ^ (a + b - c + 1) := by
      simpa [show a + b - c + 1 - 1 = a + b - c by ring] using
        mul_rpow_sub_one h1x_pos (a + b - c + 1)
    rw [← mul_rpow_sub_one hx.1 c, ← h1x_eq]
    linear_combination x ^ (c - 1) * (1 - x) ^ (a + b - c) *
      (u x * hode_v x hx - v x * hode_u x hx)
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hderiv x hx).deriv)

private lemma tendsto_one_sub_one_left : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝 0) := by
  have h : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 := (continuous_const.sub continuous_id).continuousAt
  simpa using h.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_hg_one_sub_one_left (p q r : ℝ) :
    Tendsto (fun x : ℝ ↦ ordinaryHypergeometric p q r (1 - x)) (𝓝[<] 1) (𝓝 1) := by
  have hct : ContinuousAt (ordinaryHypergeometric p q r : ℝ → ℝ) 0 :=
    ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ p q r) 0
      (Metric.mem_ball_self zero_lt_one)).continuousAt
  simpa only [Function.comp_def, ordinaryHypergeometric_zero] using
    hct.tendsto.comp tendsto_one_sub_one_left

private lemma exists_connection_coeffs (a b c : ℝ) (hc : ∀ n : ℕ, c + n ≠ 0)
    (hcab : ∀ k : ℤ, c - a - b ≠ k) :
    ∃ A B : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ordinaryHypergeometric a b c x =
        A * ordinaryHypergeometric a b (a + b - c + 1) (1 - x) +
        B * ((1 - x) ^ (c - a - b) *
          ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - x)) := by
  let y₀ : ℝ → ℝ := ordinaryHypergeometric a b c
  let y₁ : ℝ → ℝ := fun t ↦ ordinaryHypergeometric a b (a + b - c + 1) (1 - t)
  let y₂ : ℝ → ℝ := fun t ↦ (1 - t) ^ (c - a - b) *
    ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - t)
  have hγ₁ : ∀ n : ℕ, (a + b - c + 1) + n ≠ 0 := fun n h ↦
    hcab ((n + 1 : ℕ) : ℤ) (by push_cast; linarith)
  have hnorm : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → ‖x‖ < 1 := fun hx ↦ by
    rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have hu₀1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ y₀ x := fun x hx ↦
    (hasDerivAt_ordinaryHypergeometric a b hc (hnorm hx)).differentiableAt
  have hu₀2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv y₀) x := fun x hx ↦ by
    have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hc (n + 1)
    exact (((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1 (hnorm hx)).const_mul
      _).congr_of_eventuallyEq
        (deriv_ordinaryHypergeometric_eventuallyEq a b hc (hnorm hx))).differentiableAt
  have hode₀ : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      x * (1 - x) * deriv (deriv y₀) x + (c - (a + b + 1) * x) * deriv y₀ x - a * b * y₀ x = 0 :=
    fun x hx ↦ ordinaryHypergeometric_ode a b hc (hnorm hx)
  have hu₁1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ y₁ x := fun x hx ↦
    (hasDerivAt_hg_comp_one_sub a b hγ₁ hx).differentiableAt
  have hu₂1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ y₂ x := fun x hx ↦
    (hasDerivAt_second_branch a b c hcab hx).differentiableAt
  obtain ⟨C₁₂, hC₁₂⟩ := abel_wronskian_const hu₁1
    (fun x hx ↦ (hasDerivAt_ode_branch_one a b c hcab hx).1)
    hu₂1 (fun x hx ↦ (hasDerivAt_ode_branch_two a b c hcab hx).1)
    (fun x hx ↦ (hasDerivAt_ode_branch_one a b c hcab hx).2)
    (fun x hx ↦ (hasDerivAt_ode_branch_two a b c hcab hx).2)
  obtain ⟨C₀₂, hC₀₂⟩ := abel_wronskian_const hu₀1 hu₀2 hu₂1
    (fun x hx ↦ (hasDerivAt_ode_branch_two a b c hcab hx).1)
    hode₀ (fun x hx ↦ (hasDerivAt_ode_branch_two a b c hcab hx).2)
  obtain ⟨C₁₀, hC₁₀⟩ := abel_wronskian_const hu₁1
    (fun x hx ↦ (hasDerivAt_ode_branch_one a b c hcab hx).1) hu₀1 hu₀2
    (fun x hx ↦ (hasDerivAt_ode_branch_one a b c hcab hx).2) hode₀
  have hC₁₂_val : C₁₂ = -(c - a - b) := by
    have hxc : Tendsto (fun x : ℝ ↦ x ^ c) (𝓝[<] 1) (𝓝 1) := by
      simpa using (Real.continuousAt_rpow_const (1 : ℝ) c (Or.inl one_ne_zero)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hA : Tendsto (fun x : ℝ ↦ x ^ c * (-(c - a - b) * y₁ x *
        ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - x)))
        (𝓝[<] 1) (𝓝 (-(c - a - b))) := by
      simpa [y₁] using hxc.mul
        (((tendsto_hg_one_sub_one_left a b (a + b - c + 1)).const_mul (-(c - a - b))).mul
          (tendsto_hg_one_sub_one_left (c - a) (c - b) (c - a - b + 1)))
    have hB : Tendsto (fun x : ℝ ↦ x ^ c * (1 - x) *
        (-(y₁ x * ((c - a) * (c - b) / (c - a - b + 1) *
            ordinaryHypergeometric (c - a + 1) (c - b + 1) (c - a - b + 1 + 1) (1 - x))) +
          (a * b / (a + b - c + 1) *
            ordinaryHypergeometric (a + 1) (b + 1) (a + b - c + 1 + 1) (1 - x)) *
            ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - x))) (𝓝[<] 1) (𝓝 0) := by
      simpa [y₁] using (hxc.mul tendsto_one_sub_one_left).mul
        ((((tendsto_hg_one_sub_one_left a b (a + b - c + 1)).mul
            ((tendsto_hg_one_sub_one_left (c - a + 1) (c - b + 1) (c - a - b + 1 + 1)).const_mul
              ((c - a) * (c - b) / (c - a - b + 1)))).neg).add
          (((tendsto_hg_one_sub_one_left (a + 1) (b + 1) (a + b - c + 1 + 1)).const_mul
            (a * b / (a + b - c + 1))).mul
              (tendsto_hg_one_sub_one_left (c - a) (c - b) (c - a - b + 1))))
    have hlim : Tendsto (fun x : ℝ ↦
        x ^ c * (1 - x) ^ (a + b - c + 1) * (y₁ x * deriv y₂ x - deriv y₁ x * y₂ x))
        (𝓝[<] 1) (𝓝 (-(c - a - b))) := by
      have hsum := hA.add hB; rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
      have hrp0 : (1 - x) ^ (a + b - c + 1) * (1 - x) ^ (c - a - b - 1) = 1 := by
        rw [← Real.rpow_add h1x_pos, show a + b - c + 1 + (c - a - b - 1) = 0 by ring,
          Real.rpow_zero]
      have hrp1 : (1 - x) ^ (a + b - c + 1) * (1 - x) ^ (c - a - b) = 1 - x := by
        rw [← Real.rpow_add h1x_pos, show a + b - c + 1 + (c - a - b) = 1 by ring, Real.rpow_one]
      rw [(hasDerivAt_hg_comp_one_sub a b hγ₁ hx).deriv,
        (hasDerivAt_second_branch a b c hcab hx).deriv]
      dsimp only [y₂]
      linear_combination (x ^ c * (-(c - a - b) * y₁ x *
          ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - x))) * (-hrp0) +
        (x ^ c * (-(y₁ x * ((c - a) * (c - b) / (c - a - b + 1) *
            ordinaryHypergeometric (c - a + 1) (c - b + 1) (c - a - b + 1 + 1) (1 - x))) +
          (a * b / (a + b - c + 1) *
            ordinaryHypergeometric (a + 1) (b + 1) (a + b - c + 1 + 1) (1 - x)) *
            ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - x))) * (-hrp1)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using (hC₁₂ x hx).symm)) hlim
  have hC₁₂_ne : C₁₂ ≠ 0 := by
    rw [hC₁₂_val, neg_ne_zero]; exact fun h ↦ hcab 0 (by simpa using h)
  refine ⟨C₀₂ / C₁₂, C₁₀ / C₁₂, fun x hx ↦ ?_⟩
  have hscaled : y₀ x * C₁₂ = C₀₂ * y₁ x + C₁₀ * y₂ x := by
    rw [← hC₁₂ x hx, ← hC₀₂ x hx, ← hC₁₀ x hx]; ring
  field_simp [hC₁₂_ne]; linear_combination hscaled

private lemma sin_connection_trig (a b c : ℝ) :
    Real.sin (π * (c - a)) * Real.sin (π * (c - b)) - Real.sin (π * a) * Real.sin (π * b) =
      Real.sin (π * c) * Real.sin (π * (c - a - b)) := by
  have hc1 : Real.cos (π * (c - a) - π * (c - b)) = Real.cos (π * a - π * b) := by
    rw [show π * (c - a) - π * (c - b) = -(π * a - π * b) by ring, Real.cos_neg]
  have hc2 : Real.cos (π * (c - a) + π * (c - b)) = Real.cos (π * c + π * (c - a - b)) := by
    congr 1; ring
  have hc3 : Real.cos (π * c - π * (c - a - b)) = Real.cos (π * a + π * b) := by congr 1; ring
  linear_combination (-(Real.cos_sub (π * (c - a)) (π * (c - b)) -
      Real.cos_add (π * (c - a)) (π * (c - b))) +
    (Real.cos_sub (π * a) (π * b) - Real.cos_add (π * a) (π * b)) +
    (Real.cos_sub (π * c) (π * (c - a - b)) - Real.cos_add (π * c) (π * (c - a - b))) +
    (hc1 - hc2 - hc3)) / 2

private abbrev connectionRHS (a b c x : ℝ) : ℝ :=
  (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) *
    ordinaryHypergeometric a b (a + b - c + 1) (1 - x) +
  (1 - x) ^ (c - a - b) *
    (Real.Gamma c * Real.Gamma (a + b - c) / (Real.Gamma a * Real.Gamma b)) *
    ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - x)

private lemma gamma_reflection_coeff_solve {a b c B : ℝ}
    (ha : ∀ k : ℤ, a ≠ k) (hb : ∀ k : ℤ, b ≠ k) (hc : ∀ k : ℤ, c ≠ k)
    (hca : ∀ k : ℤ, c - a ≠ k) (hcb : ∀ k : ℤ, c - b ≠ k) (hcab : ∀ k : ℤ, c - a - b ≠ k)
    (h0 : 1 =
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        (Real.Gamma (a + b - c + 1) * Real.Gamma (1 - c) /
          (Real.Gamma (b - c + 1) * Real.Gamma (a - c + 1))) +
      B * (Real.Gamma (c - a - b + 1) * Real.Gamma (1 - c) /
        (Real.Gamma (1 - b) * Real.Gamma (1 - a)))) :
    B = Real.Gamma c * Real.Gamma (a + b - c) / (Real.Gamma a * Real.Gamma b) := by
  have hsin_ne : ∀ u : ℝ, (∀ k : ℤ, u ≠ k) → Real.sin (π * u) ≠ 0 := fun u hu hsin ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    exact hu k (mul_right_cancel₀ Real.pi_ne_zero (by linarith))
  have hG_ne : ∀ u : ℝ, (∀ k : ℤ, u ≠ k) → Real.Gamma u ≠ 0 := fun u hu ↦
    Real.Gamma_ne_zero fun n hn ↦ hu (-(n : ℤ)) (by simpa using hn)
  have hnotZ_neg : ∀ u : ℝ, (∀ k : ℤ, u ≠ k) → ∀ k : ℤ, 1 - u ≠ k := fun u hu k hk ↦
    hu (1 - k) (by push_cast; linarith)
  have habc0 : a + b - c ≠ 0 := fun h ↦ hcab 0 (by push_cast; linarith)
  have hG5 : Real.Gamma (a + b - c + 1) = Real.Gamma (1 - (c - a - b)) := by congr 1; ring
  have hterm1 :
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        (Real.Gamma (a + b - c + 1) * Real.Gamma (1 - c) /
          (Real.Gamma (b - c + 1) * Real.Gamma (a - c + 1))) =
      Real.sin (π * (c - a)) * Real.sin (π * (c - b)) /
        (Real.sin (π * c) * Real.sin (π * (c - a - b))) := by
    rw [show b - c + 1 = 1 - (c - b) by ring, show a - c + 1 = 1 - (c - a) by ring, hG5]
    calc _ = ((Real.Gamma c * Real.Gamma (1 - c)) *
              (Real.Gamma (c - a - b) * Real.Gamma (1 - (c - a - b)))) /
            ((Real.Gamma (c - a) * Real.Gamma (1 - (c - a))) *
              (Real.Gamma (c - b) * Real.Gamma (1 - (c - b)))) := by ring
      _ = ((π / Real.sin (π * c)) * (π / Real.sin (π * (c - a - b)))) /
            ((π / Real.sin (π * (c - a))) * (π / Real.sin (π * (c - b)))) := by
          simp_rw [Real.Gamma_mul_Gamma_one_sub]
      _ = _ := by
          field_simp [Real.pi_ne_zero, hsin_ne _ hca, hsin_ne _ hcb, hsin_ne _ hc, hsin_ne _ hcab]
  have hterm2 : (Real.Gamma c * Real.Gamma (a + b - c) / (Real.Gamma a * Real.Gamma b)) *
      (Real.Gamma (c - a - b + 1) * Real.Gamma (1 - c) /
        (Real.Gamma (1 - b) * Real.Gamma (1 - a))) =
      -(Real.sin (π * a) * Real.sin (π * b) / (Real.sin (π * c) * Real.sin (π * (c - a - b)))) := by
    have hprod_cab : Real.Gamma (a + b - c) * Real.Gamma (c - a - b + 1) =
        -(π / Real.sin (π * (c - a - b))) := by
      have hstep : Real.Gamma (a + b - c) * Real.Gamma (c - a - b + 1) =
          -(Real.Gamma (c - a - b) * Real.Gamma (1 - (c - a - b))) := by
        apply mul_left_cancel₀ habc0
        rw [← hG5, Real.Gamma_add_one habc0, Real.Gamma_add_one (by simpa using hcab 0)]; ring
      rw [hstep, Real.Gamma_mul_Gamma_one_sub]
    calc _ = ((Real.Gamma c * Real.Gamma (1 - c)) *
              (Real.Gamma (a + b - c) * Real.Gamma (c - a - b + 1))) /
            ((Real.Gamma a * Real.Gamma (1 - a)) * (Real.Gamma b * Real.Gamma (1 - b))) := by ring
      _ = ((π / Real.sin (π * c)) * (-(π / Real.sin (π * (c - a - b))))) /
            ((π / Real.sin (π * a)) * (π / Real.sin (π * b))) := by
          rw [hprod_cab]; simp_rw [Real.Gamma_mul_Gamma_one_sub]
      _ = _ := by
          field_simp [Real.pi_ne_zero, hsin_ne _ ha, hsin_ne _ hb, hsin_ne _ hc, hsin_ne _ hcab]
  have hsum_one : Real.sin (π * (c - a)) * Real.sin (π * (c - b)) /
        (Real.sin (π * c) * Real.sin (π * (c - a - b))) +
      -(Real.sin (π * a) * Real.sin (π * b) /
        (Real.sin (π * c) * Real.sin (π * (c - a - b)))) = 1 := by
    rw [← sub_eq_add_neg, ← sub_div, sin_connection_trig,
      div_self (mul_ne_zero (hsin_ne _ hc) (hsin_ne _ hcab))]
  have hcoef_ne : Real.Gamma (c - a - b + 1) * Real.Gamma (1 - c) /
      (Real.Gamma (1 - b) * Real.Gamma (1 - a)) ≠ 0 :=
    div_ne_zero
      (mul_ne_zero (hG_ne _ fun k hk ↦ hcab (k - 1) (by push_cast; linarith))
        (hG_ne _ (hnotZ_neg _ hc)))
      (mul_ne_zero (hG_ne _ (hnotZ_neg _ hb)) (hG_ne _ (hnotZ_neg _ ha)))
  rw [hterm1] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination -h0 - hterm2 - hsum_one :
      (B - Real.Gamma c * Real.Gamma (a + b - c) / (Real.Gamma a * Real.Gamma b)) *
        (Real.Gamma (c - a - b + 1) * Real.Gamma (1 - c) /
          (Real.Gamma (1 - b) * Real.Gamma (1 - a))) = 0)).resolve_right hcoef_ne)

private lemma connection_generic_lt_one_pos {a b c : ℝ}
    (ha : ∀ k : ℤ, a ≠ k) (hb : ∀ k : ℤ, b ≠ k) (hc : ∀ k : ℤ, c ≠ k)
    (hca : ∀ k : ℤ, c - a ≠ k) (hcb : ∀ k : ℤ, c - b ≠ k) (hcab : ∀ k : ℤ, c - a - b ≠ k)
    (hc1 : c < 1) (hpos : 0 < c - a - b) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ordinaryHypergeometric a b c x = connectionRHS a b c x := by
  have hc_nat : ∀ n : ℕ, c + n ≠ 0 := fun n h ↦
    hc (-(n : ℤ)) (by simpa using eq_neg_of_add_eq_zero_left h)
  have hγ₁ : ∀ n : ℕ, (a + b - c + 1) + n ≠ 0 := fun n h ↦
    hcab ((n + 1 : ℕ) : ℤ) (by push_cast; linarith)
  have hγ₂ : ∀ n : ℕ, (c - a - b + 1) + n ≠ 0 := fun n h ↦
    hcab (-(n + 1 : ℕ)) (by push_cast; linarith)
  obtain ⟨A, B, hAB⟩ := exists_connection_coeffs a b c hc_nat hcab
  have hA_eq : A =
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
    have hrp_zero : Tendsto (fun x : ℝ ↦ (1 - x) ^ (c - a - b)) (𝓝[<] 1) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hpos.ne'] using
        (Real.continuousAt_rpow_const (0 : ℝ) (c - a - b) (Or.inr hpos.le)).tendsto.comp
          tendsto_one_sub_one_left
    have hR : Tendsto (fun x : ℝ ↦ A * ordinaryHypergeometric a b (a + b - c + 1) (1 - x) +
        B * ((1 - x) ^ (c - a - b) *
          ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - x))) (𝓝[<] 1) (𝓝 A) := by
      simpa using ((tendsto_hg_one_sub_one_left a b (a + b - c + 1)).const_mul A).add
        ((hrp_zero.mul (tendsto_hg_one_sub_one_left (c - a) (c - b) (c - a - b + 1))).const_mul B)
    exact (tendsto_nhds_unique (tendsto_ordinaryHypergeometric_one_left hc_nat hpos)
      (hR.congr' (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using
        (hAB x hx).symm))).symm
  have h1x_one_lt : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] 0) (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : ContinuousAt (fun x : ℝ ↦ 1 - x) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 1 - x < 1; linarith [Set.mem_Ioi.mp hx]
  have h0_eq : 1 =
      A * (Real.Gamma (a + b - c + 1) * Real.Gamma (1 - c) /
        (Real.Gamma (b - c + 1) * Real.Gamma (a - c + 1))) +
      B * (Real.Gamma (c - a - b + 1) * Real.Gamma (1 - c) /
        (Real.Gamma (1 - b) * Real.Gamma (1 - a))) := by
    have hL : Tendsto (ordinaryHypergeometric a b c : ℝ → ℝ) (𝓝[>] 0) (𝓝 1) := by
      have hc0 : ContinuousAt (ordinaryHypergeometric a b c : ℝ → ℝ) 0 :=
        ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c) 0
          (Metric.mem_ball_self zero_lt_one)).continuousAt
      simpa only [ordinaryHypergeometric_zero] using
        (hc0.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    have h1_lim := (tendsto_ordinaryHypergeometric_one_left hγ₁
      (by linarith : 0 < a + b - c + 1 - a - b)).comp h1x_one_lt
    have h2_lim := (tendsto_ordinaryHypergeometric_one_left hγ₂
      (by linarith : 0 < c - a - b + 1 - (c - a) - (c - b))).comp h1x_one_lt
    have hrp_one : Tendsto (fun x : ℝ ↦ (1 - x) ^ (c - a - b)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuousAt_rpow_const (1 : ℝ) (c - a - b) (Or.inl one_ne_zero)).tendsto.comp
          (h1x_one_lt.mono_right nhdsWithin_le_nhds)
    have hR := (h1_lim.const_mul A).add ((hrp_one.mul h2_lim).const_mul B)
    simp only [Function.comp_apply, one_mul] at hR
    rw [show a + b - c + 1 - a - b = 1 - c by ring, show a + b - c + 1 - a = b - c + 1 by ring,
      show a + b - c + 1 - b = a - c + 1 by ring,
      show c - a - b + 1 - (c - a) - (c - b) = 1 - c by ring,
      show c - a - b + 1 - (c - a) = 1 - b by ring,
      show c - a - b + 1 - (c - b) = 1 - a by ring] at hR
    exact tendsto_nhds_unique hL (hR.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx using (hAB x hx).symm))
  rw [hA_eq] at h0_eq
  have hB_eq := gamma_reflection_coeff_solve ha hb hc hca hcb hcab h0_eq
  intro x hx; rw [hAB x hx, hA_eq, hB_eq]; dsimp only [connectionRHS]; ring

private lemma connection_generic_lt_one {a b c : ℝ}
    (ha : ∀ k : ℤ, a ≠ k) (hb : ∀ k : ℤ, b ≠ k) (hc : ∀ k : ℤ, c ≠ k)
    (hca : ∀ k : ℤ, c - a ≠ k) (hcb : ∀ k : ℤ, c - b ≠ k) (hcab : ∀ k : ℤ, c - a - b ≠ k)
    (hc1 : c < 1) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ordinaryHypergeometric a b c x = connectionRHS a b c x := by
  rcases lt_or_gt_of_ne (by simpa using hcab 0 : c - a - b ≠ 0) with hneg | hpos
  · intro x hx
    have hc_nat : ∀ n : ℕ, c + n ≠ 0 := fun n h ↦
      hc (-(n : ℤ)) (by simpa using eq_neg_of_add_eq_zero_left h)
    have hxe := ordinaryHypergeometric_euler_transform a b hc_nat
      (by rw [abs_of_pos hx.1]; exact hx.2)
    have hstep := connection_generic_lt_one_pos (a := c - a) (b := c - b) (c := c) hca hcb hc
      (fun k hk ↦ ha k (by linarith)) (fun k hk ↦ hb k (by linarith))
      (fun k hk ↦ hcab (-k) (by push_cast; linarith)) hc1 (by linarith) x hx
    dsimp only [connectionRHS] at hstep ⊢
    rw [hxe, hstep, show c - (c - a) - (c - b) = a + b - c by ring,
      show c - (c - a) = a by ring, show c - (c - b) = b by ring,
      show (c - a) + (c - b) - c + 1 = c - a - b + 1 by ring,
      show (c - a) + (c - b) - c = c - a - b by ring]
    have hrp : (1 - x) ^ (c - a - b) * (1 - x) ^ (a + b - c) = 1 := by
      rw [← Real.rpow_add (sub_pos.mpr hx.2), show c - a - b + (a + b - c) = 0 by ring,
        Real.rpow_zero]
    linear_combination (Real.Gamma c * Real.Gamma (c - a - b) /
      (Real.Gamma (c - a) * Real.Gamma (c - b)) *
      ordinaryHypergeometric a b (a + b - c + 1) (1 - x)) * hrp
  · exact connection_generic_lt_one_pos ha hb hc hca hcb hcab hc1 hpos

private lemma hasDerivAt_second_branch_shift (p q α : ℝ) (hα : ∀ n : ℕ, (α + 1) + n ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t ↦ (1 - t) ^ (α + 1) * ordinaryHypergeometric p q (α + 2) (1 - t))
      (-(α + 1) * (1 - x) ^ α * ordinaryHypergeometric p q (α + 1) (1 - x)) x := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have h1x : ‖(1 : ℝ) - x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos h1x_pos]; linarith [hx.1]
  have hα2 : ∀ n : ℕ, (α + 2) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, show (α + 1) + ((n : ℝ) + 1) = (α + 2) + n by ring] using
      hα (n + 1)
  have hα1_ne : α + 1 ≠ 0 := by simpa using hα 0
  have hp : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (α + 1)) (-(α + 1) * (1 - x) ^ α) x :=
    (hasDerivAt_one_sub_rpow (α + 1) h1x_pos).congr_deriv (by rw [add_sub_cancel_right])
  refine (hp.mul (hasDerivAt_hg_comp_one_sub p q hα2 hx)).congr_deriv ?_
  have hrp : (1 - x) ^ (α + 1) = (1 - x) ^ α * (1 - x) := by
    rw [Real.rpow_add h1x_pos, Real.rpow_one]
  have hseries : (α + 1) * ordinaryHypergeometric p q (α + 2) (1 - x) +
      (1 - x) * (p * q / (α + 2) * ordinaryHypergeometric (p + 1) (q + 1) (α + 2 + 1) (1 - x)) =
      (α + 1) * ordinaryHypergeometric p q (α + 1) (1 - x) := by
    have hS1 := (hasSum_ordinaryHypergeometric p q (α + 2) h1x).mul_left (α + 1)
    have hS2 : HasSum (fun n : ℕ ↦ if n = 0 then 0 else (p * q / (α + 2) *
          ordinaryHypergeometricCoefficient (p + 1) (q + 1) (α + 2 + 1) (n - 1)) * (1 - x) ^ n)
        ((1 - x) * (p * q / (α + 2) *
          ordinaryHypergeometric (p + 1) (q + 1) (α + 2 + 1) (1 - x))) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
        Nat.add_sub_cancel]
      exact (((hasSum_ordinaryHypergeometric (p + 1) (q + 1) (α + 2 + 1) h1x).mul_left
        (p * q / (α + 2))).mul_left (1 - x)).congr_fun fun m ↦ by rw [pow_succ]; ring
    refine (hS1.add hS2).unique
      (((hasSum_ordinaryHypergeometric p q (α + 1) h1x).mul_left (α + 1)).congr_fun fun n ↦ ?_)
    cases n with
    | zero => simp [ordinaryHypergeometricCoefficient]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hα2_ne : α + 2 ≠ 0 := by simpa using hα2 0
      have hpoch_m : (ascPochhammer ℝ m).eval (α + 2 + 1) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
        exact hα (j + 2) (by push_cast; linear_combination hj)
      have hαm : α + 1 + ((m : ℝ) + 1) ≠ 0 := by
        simpa [add_assoc, Nat.cast_succ] using hα (m + 1)
      have hrel' : (ascPochhammer ℝ (m + 1)).eval (α + 1) =
          (α + 1) * (ascPochhammer ℝ (m + 1)).eval (α + 2) / (α + 1 + ((m : ℝ) + 1)) := by
        rw [eq_div_iff hαm]
        have h1 := TauCeti.ascPochhammer_succ_eval_left (R := ℝ) (m + 1) (α + 1)
        have h2 := ascPochhammer_succ_eval (S := ℝ) (m + 1) (α + 1)
        rw [show α + 1 + 1 = α + 2 by ring] at h1
        rw [← h1, h2]; push_cast; ring
      simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      rw [TauCeti.ascPochhammer_succ_eval_left m p,
        TauCeti.ascPochhammer_succ_eval_left m q,
        hrel', TauCeti.ascPochhammer_succ_eval_left m (α + 2)]
      field_simp [hα1_ne, hα2_ne, hpoch_m, Nat.cast_ne_zero.mpr m.factorial_ne_zero,
        (by positivity : ((m : ℝ) + 1) ≠ 0), hαm]
  rw [hrp]; linear_combination -(1 - x) ^ α * hseries

private lemma connection_generic_shift_step {a b c : ℝ}
    (ha : ∀ k : ℤ, a ≠ k) (hb : ∀ k : ℤ, b ≠ k) (hc : ∀ k : ℤ, c ≠ k)
    (hca : ∀ k : ℤ, c - a ≠ k) (hcb : ∀ k : ℤ, c - b ≠ k) (hcab : ∀ k : ℤ, c - a - b ≠ k)
    (hprev : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ordinaryHypergeometric a b c x = connectionRHS a b c x) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ordinaryHypergeometric (a + 1) (b + 1) (c + 1) x =
        connectionRHS (a + 1) (b + 1) (c + 1) x := by
  intro x hx
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc_nat : ∀ n : ℕ, c + n ≠ 0 := fun n h ↦
    hc (-(n : ℤ)) (by simpa using eq_neg_of_add_eq_zero_left h)
  have hγ₁ : ∀ n : ℕ, (a + b - c + 1) + n ≠ 0 := fun n h ↦
    hcab ((n + 1 : ℕ) : ℤ) (by push_cast; linarith)
  have hα : ∀ n : ℕ, ((c - a - b - 1) + 1) + n ≠ 0 := fun n h ↦
    hcab (-(n : ℤ)) (by push_cast; linarith)
  have hL := hasDerivAt_ordinaryHypergeometric a b hc_nat
    (by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2)
  have hR1 := (hasDerivAt_hg_comp_one_sub a b hγ₁ hx).const_mul
    (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)))
  set K₂ : ℝ := Real.Gamma c * Real.Gamma (a + b - c) / (Real.Gamma a * Real.Gamma b)
  have hR2 : HasDerivAt
      (fun t ↦ (1 - t) ^ (c - a - b) * K₂ *
        ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - t))
      (K₂ * (-(c - a - b) * (1 - x) ^ (c - a - b - 1) *
        ordinaryHypergeometric (c - a) (c - b) (c - a - b) (1 - x))) x := by
    have hbase :=
      (hasDerivAt_second_branch_shift (c - a) (c - b) (c - a - b - 1) hα hx).const_mul K₂
    refine (hbase.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · rw [show c - a - b - 1 + 1 = c - a - b by ring,
        show c - a - b - 1 + 2 = c - a - b + 1 by ring]; ring
    · rw [show c - a - b - 1 + 1 = c - a - b by ring]
  have hd_eq := hL.unique ((hR1.add hR2).congr_of_eventuallyEq
    (by filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht using hprev t ht))
  have habc_ne : a + b - c + 1 ≠ 0 := by simpa using hγ₁ 0
  have hGcab : Real.Gamma (c - a - b) = (c - a - b - 1) * Real.Gamma (c - a - b - 1) := by
    rw [← Real.Gamma_add_one (fun h ↦ hcab 1 (by push_cast; linarith))]; congr 1; ring
  have hG_ne : ∀ u : ℝ, (∀ k : ℤ, u ≠ k) → Real.Gamma u ≠ 0 := fun u hu ↦
    Real.Gamma_ne_zero fun n hn ↦ hu (-(n : ℤ)) (by simpa using hn)
  apply mul_left_cancel₀ (div_ne_zero (mul_ne_zero ha0 hb0) hc0)
  dsimp only [connectionRHS]
  rw [hd_eq, show (c + 1) - (a + 1) - (b + 1) = c - a - b - 1 by ring,
    show (c + 1) - (a + 1) = c - a by ring, show (c + 1) - (b + 1) = c - b by ring,
    show (a + 1) + (b + 1) - (c + 1) + 1 = a + b - c + 1 + 1 by ring,
    show (a + 1) + (b + 1) - (c + 1) = a + b - c + 1 by ring,
    show c - a - b - 1 + 1 = c - a - b by ring,
    Real.Gamma_add_one hc0, Real.Gamma_add_one ha0, Real.Gamma_add_one hb0, hGcab,
    Real.Gamma_add_one (fun h ↦ hcab 0 (by push_cast; linarith)),
    show c - a - b - 1 = -(a + b - c + 1) by ring]
  dsimp only [K₂]
  field_simp [ha0, hb0, hc0, habc_ne, hG_ne _ hca, hG_ne _ hcb, hG_ne _ ha, hG_ne _ hb]; ring

private lemma connection_generic {a b c : ℝ}
    (ha : ∀ k : ℤ, a ≠ k) (hb : ∀ k : ℤ, b ≠ k) (hc : ∀ k : ℤ, c ≠ k)
    (hca : ∀ k : ℤ, c - a ≠ k) (hcb : ∀ k : ℤ, c - b ≠ k) (hcab : ∀ k : ℤ, c - a - b ≠ k) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, ordinaryHypergeometric a b c x = connectionRHS a b c x := by
  obtain ⟨N, hN⟩ := exists_nat_gt c
  have hbase : ∀ k : ℕ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ordinaryHypergeometric (a - N + k) (b - N + k) (c - N + k) x =
        connectionRHS (a - N + k) (b - N + k) (c - N + k) x := by
    intro k; induction k with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      exact connection_generic_lt_one (fun j hj ↦ ha (j + N) (by push_cast; linarith))
        (fun j hj ↦ hb (j + N) (by push_cast; linarith))
        (fun j hj ↦ hc (j + N) (by push_cast; linarith))
        (fun j hj ↦ hca j (by linarith)) (fun j hj ↦ hcb j (by linarith))
        (fun j hj ↦ hcab (j - N) (by push_cast; linarith)) (by linarith)
    | succ k ih =>
      simpa only [Nat.cast_succ, add_assoc] using connection_generic_shift_step
        (a := a - N + k) (b := b - N + k) (c := c - N + k)
        (fun j hj ↦ ha (j + N - k) (by push_cast; linarith))
        (fun j hj ↦ hb (j + N - k) (by push_cast; linarith))
        (fun j hj ↦ hc (j + N - k) (by push_cast; linarith))
        (fun j hj ↦ hca j (by linarith)) (fun j hj ↦ hcb j (by linarith))
        (fun j hj ↦ hcab (j - N + k) (by push_cast; linarith)) ih
  simpa only [sub_add_cancel] using hbase N

private lemma tendsto_ascPochhammer_eval (n : ℕ) {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun k ↦ (ascPochhammer ℝ n).eval (u k)) atTop (𝓝 ((ascPochhammer ℝ n).eval a)) := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [ascPochhammer_succ_eval] using ih.mul (hu.add tendsto_const_nhds)

private lemma one_le_ascPochhammer_of_one_le (d : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ (ascPochhammer ℝ d).eval t := by
  induction d with
  | zero => simp
  | succ d ih => rw [ascPochhammer_succ_eval]; nlinarith [Nat.cast_nonneg (α := ℝ) d]

private lemma abs_ascPochhammer_le_of_abs_le {N : ℕ} (hN : (1 : ℝ) < N) {y : ℝ} (hy : |y| ≤ N)
    {M n : ℕ} (hn : n ≤ M) : |(ascPochhammer ℝ n).eval y| ≤ (ascPochhammer ℝ M).eval (N : ℝ) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 : ∀ m : ℕ, |(ascPochhammer ℝ m).eval y| ≤ (ascPochhammer ℝ m).eval (N : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
      refine mul_le_mul ih ?_ (abs_nonneg _) (ascPochhammer_pos m (N : ℝ) hN0).le
      have hm0 : |(m : ℝ)| = m := abs_of_nonneg (Nat.cast_nonneg m)
      linarith [abs_add_le y (m : ℝ)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine (h1 n).trans ?_
  rw [TauCeti.ascPochhammer_add_eval]
  exact le_mul_of_one_le_right (ascPochhammer_pos n (N : ℝ) hN0).le
    (one_le_ascPochhammer_of_one_le d (by linarith [Nat.cast_nonneg (α := ℝ) n]))

private lemma quad_ratio_step {r N n : ℝ} (hr1 : r < 1) (hN : 1 ≤ N)
    (h1 : 4 * N ^ 2 < (1 - r) * n) (h2 : 2 * N < n) :
    r * ((n + N) * (n + N)) ≤ (n + 1) * (n - N) := by
  have h3 : r * N ^ 2 ≤ N ^ 2 := by nlinarith
  have h4 : (2 * r + 1) * N * n ≤ 3 * N * n := by nlinarith
  have h5 : 4 * N ^ 2 * n ≤ (1 - r) * n ^ 2 := by nlinarith
  have h6 : 4 * N * n ≤ 4 * N ^ 2 * n := by nlinarith
  nlinarith

private lemma abs_hgCoeff_bound_of_ball {a b c r : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {u₀ v₀ w₀ : ℝ}, |u₀ - a| < η → |v₀ - b| < η → |w₀ - c| < η →
      ∀ n : ℕ, |ordinaryHypergeometricCoefficient u₀ v₀ w₀ n| ≤ C * (r⁻¹) ^ n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (|a| + 1) (max (|b| + 1) (|c| + 1)))
  have hNa : |a| + 1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNb : |b| + 1 < N := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN
  have hNc : |c| + 1 < N := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (by linarith [abs_nonneg a]) hNa
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2 * (N : ℝ)) (4 * ((N : ℝ) ^ 2) / (1 - r)))
  have hM_2N : 2 * (N : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hM_quad : 4 * ((N : ℝ) ^ 2) / (1 - r) < M := lt_of_le_of_lt (le_max_right _ _) hM
  have hM_pos : 0 < M := by exact_mod_cast (by linarith : (0 : ℝ) < M)
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j < M, δ ≤ |c + j| := by
    obtain ⟨j, _, hmin⟩ := exists_min_image (range M) (fun n ↦ |c + n|)
      (nonempty_range_iff.mpr hM_pos.ne')
    exact ⟨|c + j|, abs_pos.mpr (hc j), fun n hn ↦ hmin n (mem_range.mpr hn)⟩
  set η : ℝ := min (1 / 2) (δ / 2)
  have hmin_pos : 0 < min (δ / 2) 1 := lt_min (half_pos hδ_pos) one_pos
  have hpoch_pos : 0 < (ascPochhammer ℝ M).eval (N : ℝ) :=
    ascPochhammer_pos M (N : ℝ) (by linarith)
  set C : ℝ := ((ascPochhammer ℝ M).eval (N : ℝ) ^ 2) / ((min (δ / 2) 1) ^ M)
  refine ⟨η, C, lt_min (by norm_num) (half_pos hδ_pos), by positivity, ?_⟩
  intro u₀ v₀ w₀ hu₀ hv₀ hw₀
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η ≤ δ / 2 := min_le_right _ _
  have hu_le : |u₀| ≤ N := by linarith [abs_sub_abs_le_abs_sub u₀ a]
  have hv_le : |v₀| ≤ N := by linarith [abs_sub_abs_le_abs_sub v₀ b]
  have hw_le : |w₀| ≤ N := by linarith [abs_sub_abs_le_abs_sub w₀ c]
  have hlow_j : ∀ j < M, min (δ / 2) 1 ≤ |w₀ + j| := fun j hj ↦ by
    have h1 := hδ j hj
    have htri := abs_sub_abs_le_abs_sub (c + (j : ℝ)) (-(w₀ - c))
    rw [abs_neg, show c + (j : ℝ) - -(w₀ - c) = w₀ + j by ring] at htri
    exact (min_le_left _ _).trans (by linarith)
  have hhigh_j : ∀ j : ℕ, M ≤ j → (j : ℝ) - N ≤ |w₀ + j| := fun j _ ↦
    (by linarith [neg_abs_le w₀] : (j : ℝ) - N ≤ w₀ + j).trans (le_abs_self _)
  have hle_M : ∀ n ≤ M, |ordinaryHypergeometricCoefficient u₀ v₀ w₀ n| ≤ C * (r⁻¹) ^ n := by
    intro n hn
    have hden_c : (min (δ / 2) 1) ^ M ≤ |(ascPochhammer ℝ n).eval w₀| := by
      have h1 : ∀ m ≤ M, (min (δ / 2) 1) ^ m ≤ |(ascPochhammer ℝ m).eval w₀| := fun m hm ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ascPochhammer_succ_eval, abs_mul]
          exact mul_le_mul (ih (by omega)) (hlow_j m (by omega)) hmin_pos.le (abs_nonneg _)
      exact (pow_le_pow_of_le_one hmin_pos.le (min_le_right _ _) hn).trans (h1 n hn)
    have hbase : |ordinaryHypergeometricCoefficient u₀ v₀ w₀ n| ≤ C := by
      simp only [ordinaryHypergeometricCoefficient, abs_mul, abs_inv]
      have h1 : |(n ! : ℝ)|⁻¹ ≤ 1 := by
        rw [abs_of_pos (Nat.cast_pos.mpr n.factorial_pos)]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
      have h3 := mul_le_mul h1 (abs_ascPochhammer_le_of_abs_le hN1 hu_le hn)
        (abs_nonneg _) zero_le_one
      have h4 := mul_le_mul h3 (abs_ascPochhammer_le_of_abs_le hN1 hv_le hn)
        (abs_nonneg _) (by positivity)
      exact (mul_le_mul h4 (inv_anti₀ (pow_pos hmin_pos M) hden_c)
        (inv_nonneg.mpr (abs_nonneg _)) (by positivity)).trans_eq (by dsimp only [C]; ring)
    exact hbase.trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ ((one_le_inv₀ hr0).mpr hr1.le)))
  intro n
  by_cases hn : n ≤ M
  · exact hle_M n hn
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : M ≤ n)
    clear hn; induction d with
    | zero => simpa using hle_M M le_rfl
    | succ d ih =>
      have hmn : M ≤ M + d := by omega
      have hmnR : (M : ℝ) ≤ (M + d : ℕ) := by exact_mod_cast hmn
      have hw_pos : (0 : ℝ) < ((M + d : ℕ) : ℝ) - N := by linarith
      have hwn_ne : w₀ + ((M + d : ℕ) : ℝ) ≠ 0 :=
        abs_pos.mp (hw_pos.trans_le (hhigh_j (M + d) hmn))
      have hrec : |ordinaryHypergeometricCoefficient u₀ v₀ w₀ (M + (d + 1))| =
          |ordinaryHypergeometricCoefficient u₀ v₀ w₀ (M + d)| *
            (|u₀ + ((M + d : ℕ) : ℝ)| * |v₀ + ((M + d : ℕ) : ℝ)| /
              ((((M + d : ℕ) : ℝ) + 1) * |w₀ + ((M + d : ℕ) : ℝ)|)) := by
        rw [show M + (d + 1) = (M + d) + 1 by omega]
        simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, ascPochhammer_succ_eval,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, abs_mul, abs_inv]
        rw [abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ) + d + 1)]
        field_simp [Nat.cast_ne_zero.mpr (M + d).factorial_ne_zero,
          abs_ne_zero.mpr (by push_cast at hwn_ne; exact hwn_ne)]
      have hratio : |u₀ + ((M + d : ℕ) : ℝ)| * |v₀ + ((M + d : ℕ) : ℝ)| /
          ((((M + d : ℕ) : ℝ) + 1) * |w₀ + ((M + d : ℕ) : ℝ)|) ≤ r⁻¹ := by
        have hm_abs : |((M + d : ℕ) : ℝ)| = ((M + d : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
        have ha_bd : |u₀ + ((M + d : ℕ) : ℝ)| ≤ ((M + d : ℕ) : ℝ) + N := by
          linarith [abs_add_le u₀ ((M + d : ℕ) : ℝ)]
        have hb_bd : |v₀ + ((M + d : ℕ) : ℝ)| ≤ ((M + d : ℕ) : ℝ) + N := by
          linarith [abs_add_le v₀ ((M + d : ℕ) : ℝ)]
        have hnum := mul_le_mul ha_bd hb_bd (abs_nonneg _) (by positivity)
        have hden := mul_le_mul_of_nonneg_left (hhigh_j (M + d) hmn)
          (by positivity : (0 : ℝ) ≤ ((M + d : ℕ) : ℝ) + 1)
        have hden_pos : (0 : ℝ) < (((M + d : ℕ) : ℝ) + 1) * |w₀ + ((M + d : ℕ) : ℝ)| :=
          mul_pos (by positivity) (hw_pos.trans_le (hhigh_j (M + d) hmn))
        have h1 : 4 * (N : ℝ) ^ 2 < (1 - r) * ((M + d : ℕ) : ℝ) :=
          ((div_lt_iff₀ (sub_pos.mpr hr1)).mp hM_quad).trans_le
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmnR (sub_pos.mpr hr1).le)
        have hstep := quad_ratio_step hr1 hN1.le h1 (hM_2N.trans_le hmnR)
        rw [div_le_iff₀ hden_pos, mul_comm (r⁻¹), ← div_eq_mul_inv, le_div_iff₀ hr0, mul_comm _ r]
        exact ((mul_le_mul_of_nonneg_left hnum hr0.le).trans hstep).trans hden
      rw [hrec, show M + (d + 1) = (M + d) + 1 by omega, pow_succ, ← mul_assoc]
      exact mul_le_mul ih hratio (by positivity) (by positivity)

private lemma tendsto_ordinaryHypergeometric_param {a b c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx : |x| < 1) {u v w : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) (hw : Tendsto w atTop (𝓝 c)) :
    Tendsto (fun k ↦ ordinaryHypergeometric (u k) (v k) (w k) x) atTop
      (𝓝 (ordinaryHypergeometric a b c x)) := by
  set r : ℝ := (|x| + 1) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [abs_nonneg x]
  have hx_lt_r : |x| < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  obtain ⟨η, C, hη_pos, _, hcoeff⟩ := abs_hgCoeff_bound_of_ball (a := a) (b := b) hc hr0 hr1
  have hbound_sum : Summable (fun n : ℕ ↦ C * (|x| / r) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg (abs_nonneg x) hr0.le)
      ((div_lt_one hr0).mpr hx_lt_r)).mul_left C
  have htsum : Tendsto
      (fun k : ℕ ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient (u k) (v k) (w k) n * x ^ n)
      atTop (𝓝 (∑' n : ℕ, ordinaryHypergeometricCoefficient a b c n * x ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_
    · have hpc_ne : (ascPochhammer ℝ n).eval c ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
        exact hc j (by linear_combination hj)
      exact ((((tendsto_ascPochhammer_eval n hu).const_mul ((n ! : ℝ)⁻¹)).mul
        (tendsto_ascPochhammer_eval n hv)).mul
          ((tendsto_ascPochhammer_eval n hw).inv₀ hpc_ne)).mul_const (x ^ n)
    · have hev : ∀ {f : ℕ → ℝ} {l : ℝ}, Tendsto f atTop (𝓝 l) → ∀ᶠ k in atTop, |f k - l| < η :=
        fun hf ↦ by
          obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hf η hη_pos
          exact eventually_atTop.mpr ⟨K, fun k hk ↦ by simpa [Real.dist_eq] using hK k hk⟩
      filter_upwards [hev hu, hev hv, hev hw] with k huk hvk hwk n
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc |ordinaryHypergeometricCoefficient (u k) (v k) (w k) n| * |x| ^ n
          ≤ (C * (r⁻¹) ^ n) * |x| ^ n :=
            mul_le_mul_of_nonneg_right (hcoeff huk hvk hwk n) (pow_nonneg (abs_nonneg x) n)
        _ = C * (|x| / r) ^ n := by rw [div_eq_mul_inv, mul_pow, mul_comm (|x| ^ n)]; ring
  have hx1 : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  rw [← (hasSum_ordinaryHypergeometric a b c hx1).tsum_eq]
  exact htsum.congr fun k ↦ (hasSum_ordinaryHypergeometric (u k) (v k) (w k) hx1).tsum_eq

/-- **Gauss's two-branch hypergeometric connection formula on `(0, 1)`**: for all real `a, b, c`
with `c + n ≠ 0` (`∀ n : ℕ`) and `c - a - b ∉ ℤ`, and every `x ∈ (0, 1)`,
```
₂F₁(a, b; c; x) =
  (Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))) * ₂F₁(a, b; a + b - c + 1; 1 - x) +
  (1 - x)^(c - a - b) * (Γ(c) Γ(a + b - c) / (Γ(a) Γ(b))) *
    ₂F₁(c - a, c - b; c - a - b + 1; 1 - x).
``` -/
theorem ordinaryHypergeometric_connection_one_sub {a b c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : ∀ k : ℤ, c - a - b ≠ k) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a b c x =
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) *
        ordinaryHypergeometric a b (a + b - c + 1) (1 - x) +
      (1 - x) ^ (c - a - b) *
        (Real.Gamma c * Real.Gamma (a + b - c) / (Real.Gamma a * Real.Gamma b)) *
        ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - x) := by
  have hc_int_avoid : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ k : ℕ,
        (∀ j : ℤ, a + ε k ≠ j) ∧ (∀ j : ℤ, b + 2 * ε k ≠ j) ∧
        (∀ j : ℤ, c + 4 * ε k ≠ j) ∧ (∀ j : ℤ, (c + 4 * ε k) - (a + ε k) ≠ j) ∧
        (∀ j : ℤ, (c + 4 * ε k) - (b + 2 * ε k) ≠ j) ∧
        (∀ j : ℤ, (c + 4 * ε k) - (a + ε k) - (b + 2 * ε k) ≠ j) := by
    let bad : Set ℝ :=
      (Set.range fun j : ℤ ↦ (j : ℝ) - a) ∪ (Set.range fun j : ℤ ↦ ((j : ℝ) - b) / 2) ∪
      (Set.range fun j : ℤ ↦ ((j : ℝ) - c) / 4) ∪ (Set.range fun j : ℤ ↦ ((j : ℝ) - (c - a)) / 3) ∪
      (Set.range fun j : ℤ ↦ ((j : ℝ) - (c - b)) / 2) ∪
      (Set.range fun j : ℤ ↦ (j : ℝ) - (c - a - b))
    have hcount : bad.Countable :=
      (((((Set.countable_range _).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)
    have hex : ∀ k : ℕ, ∃ t ∈ Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)), t ∉ bad := fun k ↦ by
      have hunc : ¬ (Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1))).Countable := by
        rw [← Cardinal.le_aleph0_iff_set_countable,
          Cardinal.mk_Ioo_real (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)), not_le]
        exact Cardinal.aleph0_lt_continuum
      by_contra hall; push Not at hall; exact hunc (hcount.mono hall)
    choose ε hε_mem hε_bad using hex
    refine ⟨ε, squeeze_zero (fun k ↦ (hε_mem k).1.le) (fun k ↦ (hε_mem k).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat, fun k ↦ ?_⟩
    have hnot := hε_bad k
    refine ⟨fun j hj ↦ hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, by linarith⟩))))),
      fun j hj ↦ hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, by linarith⟩))))),
      fun j hj ↦ hnot (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, by linarith⟩)))),
      fun j hj ↦ hnot (Or.inl (Or.inl (Or.inr ⟨j, by linarith⟩))),
      fun j hj ↦ hnot (Or.inl (Or.inr ⟨j, by linarith⟩)),
      fun j hj ↦ hnot (Or.inr ⟨j, by linarith⟩)⟩
  obtain ⟨ε, hε_lim, hε_gen⟩ := hc_int_avoid
  let u : ℕ → ℝ := fun k ↦ a + ε k
  let v : ℕ → ℝ := fun k ↦ b + 2 * ε k
  let w : ℕ → ℝ := fun k ↦ c + 4 * ε k
  have hu : Tendsto u atTop (𝓝 a) := by simpa using tendsto_const_nhds.add hε_lim
  have hv : Tendsto v atTop (𝓝 b) := by simpa using tendsto_const_nhds.add (hε_lim.const_mul 2)
  have hw : Tendsto w atTop (𝓝 c) := by simpa using tendsto_const_nhds.add (hε_lim.const_mul 4)
  have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have h1x_abs : |1 - x| < 1 := by rw [abs_of_pos (sub_pos.mpr hx.2)]; linarith [hx.1]
  have hγ₁ : ∀ n : ℕ, (a + b - c + 1) + n ≠ 0 := fun n h ↦
    hcab ((n + 1 : ℕ) : ℤ) (by push_cast; linarith)
  have hγ₂ : ∀ n : ℕ, (c - a - b + 1) + n ≠ 0 := fun n h ↦
    hcab (-(n + 1 : ℕ)) (by push_cast; linarith)
  have hL := tendsto_ordinaryHypergeometric_param hc hx_abs hu hv hw
  have hR_hg1 := tendsto_ordinaryHypergeometric_param hγ₁ h1x_abs hu hv
    (((hu.add hv).sub hw).add tendsto_const_nhds)
  have hR_hg2 := tendsto_ordinaryHypergeometric_param hγ₂ h1x_abs (hw.sub hu) (hw.sub hv)
    (((hw.sub hu).sub hv).add tendsto_const_nhds)
  have hGc_cont : ContinuousAt Real.Gamma c :=
    (Real.differentiableAt_Gamma fun n hn ↦ hc n (by linear_combination hn)).continuousAt
  have hGcab_cont : ContinuousAt Real.Gamma (c - a - b) :=
    (Real.differentiableAt_Gamma fun n hn ↦ hcab (-(n : ℤ)) (by simpa using hn)).continuousAt
  have hGabc_cont : ContinuousAt Real.Gamma (a + b - c) :=
    (Real.differentiableAt_Gamma fun n hn ↦ hcab (n : ℤ) (by push_cast; linarith)).continuousAt
  have hinv : ∀ {f : ℕ → ℝ} {l : ℝ}, Tendsto f atTop (𝓝 l) →
      Tendsto (fun k ↦ (Real.Gamma (f k))⁻¹) atTop (𝓝 (Real.Gamma l)⁻¹) := fun hf ↦
    Real.continuous_inv_Gamma.continuousAt.tendsto.comp hf
  have hC1 := ((hGc_cont.tendsto.comp hw).mul
    (hGcab_cont.tendsto.comp ((hw.sub hu).sub hv))).mul
      ((hinv (hw.sub hu)).mul (hinv (hw.sub hv)))
  have hC2 := ((hGc_cont.tendsto.comp hw).mul
    (hGabc_cont.tendsto.comp ((hu.add hv).sub hw))).mul ((hinv hu).mul (hinv hv))
  have hrp : Tendsto (fun k ↦ (1 - x) ^ (w k - u k - v k)) atTop (𝓝 ((1 - x) ^ (c - a - b))) :=
    (Real.continuousAt_const_rpow (sub_pos.mpr hx.2).ne').tendsto.comp ((hw.sub hu).sub hv)
  have hR' : Tendsto (fun k ↦ connectionRHS (u k) (v k) (w k) x) atTop
      (𝓝 (connectionRHS a b c x)) := by
    convert (hC1.mul hR_hg1).add ((hrp.mul hC2).mul hR_hg2) using 1
    · funext k; simp only [connectionRHS, Function.comp_apply, div_eq_mul_inv, mul_inv]
    · simp only [connectionRHS, div_eq_mul_inv, mul_inv]
  exact tendsto_nhds_unique hL (hR'.congr fun k ↦ by
    have hg := hε_gen k
    exact (connection_generic hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.2.2.2 x hx).symm)

end ConnectionFormula

end Real

/-! ### 5. Non-Vacuity Witnesses -/
section Witnesses

/-- Concrete non-vacuity witness for `Hypergeometric.iteratedDeriv_ordinaryHypergeometric`:
for `a = 1`, `b = -1`, `c = 1/2`, `k = 1`, and `z = 1/2`, `₂F₁(1, -1; 1/2; z) = 1 - 2 z`, so its
first derivative at `1/2` equals `-2`. -/
theorem Hypergeometric.iteratedDeriv_ordinaryHypergeometric_witness :
    iteratedDeriv 1 (ordinaryHypergeometric (1 : ℝ) (-1) (1 / 2) : ℝ → ℝ) (1 / 2) = -2 := by
  have hc : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  rw [Hypergeometric.iteratedDeriv_ordinaryHypergeometric (𝕂 := ℝ) 1 (-1) hc 1 (by norm_num)]
  simp only [Nat.cast_one, ascPochhammer_one, eval_X]
  rw [ordinaryHypergeometric_symm, show (-1 : ℝ) + 1 = -((0 : ℕ) : ℝ) by norm_num,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 0]
  simp [ordinaryHypergeometricCoefficient]

/-- Concrete non-vacuity witness for `Real.ordinaryHypergeometric_connection_one_sub`:
at `a = 1`, `b = -1`, `c = 1/2`, `x = 1/2`, the hypotheses hold and both sides of the connection
formula equal `0`. -/
theorem Real.ordinaryHypergeometric_connection_one_sub_witness :
    (∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0) ∧
    (∀ k : ℤ, (1 / 2 : ℝ) - 1 - (-1) ≠ k) ∧
    ordinaryHypergeometric (1 : ℝ) (-1) (1 / 2) (1 / 2 : ℝ) = 0 ∧
    (Real.Gamma (1 / 2) * Real.Gamma ((1 / 2 : ℝ) - 1 - (-1)) /
        (Real.Gamma ((1 / 2 : ℝ) - 1) * Real.Gamma ((1 / 2 : ℝ) - (-1)))) *
      ordinaryHypergeometric (1 : ℝ) (-1) (1 + (-1) - 1 / 2 + 1) (1 - 1 / 2 : ℝ) +
    (1 - (1 / 2 : ℝ)) ^ ((1 / 2 : ℝ) - 1 - (-1)) *
      (Real.Gamma (1 / 2) * Real.Gamma (1 + (-1) - 1 / 2) /
        (Real.Gamma 1 * Real.Gamma (-1))) *
      ordinaryHypergeometric ((1 / 2 : ℝ) - 1) ((1 / 2 : ℝ) - (-1))
        ((1 / 2 : ℝ) - 1 - (-1) + 1) (1 - 1 / 2 : ℝ) = 0 := by
  have hc : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hcab : ∀ k : ℤ, (1 / 2 : ℝ) - 1 - (-1) ≠ k := fun k hk ↦ by
    have hk2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k = 1)
    omega
  have hlhs : ordinaryHypergeometric (1 : ℝ) (-1) (1 / 2) (1 / 2 : ℝ) = 0 := by
    rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by simp, ordinaryHypergeometric_symm,
      Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 1]
    simp [sum_range_succ, ordinaryHypergeometricCoefficient]
  have hconn := Real.ordinaryHypergeometric_connection_one_sub hc hcab
    (x := (1 / 2 : ℝ)) (by norm_num)
  exact ⟨hc, hcab, hlhs, hconn.symm.trans hlhs⟩

end Witnesses

end
