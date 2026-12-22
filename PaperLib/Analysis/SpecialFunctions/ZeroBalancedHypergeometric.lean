module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Contiguous Differential Identities and Zero-Balanced Gauss Hypergeometric Asymptotics

This module establishes two reusable analytic components for Gauss's ordinary hypergeometric
function `ordinaryHypergeometric` (`₂F₁`):

1. **Pole-free contiguous differential identities (`namespace Hypergeometric`)**: over any scalar
   field `𝕂` with `[RCLike 𝕂]`, on the open unit ball `‖z‖ < 1` under the non-pole hypothesis
   `∀ n : ℕ, c + n ≠ 0`, we prove the Euler step-up differential identity, its `(a - 1)` shift,
   Gauss's three-term contiguous relation in the first upper parameter (Abramowitz–Stegun 15.2.10),
   and the contiguous derivative identity expressing `z * (1 - z) * deriv (₂F₁ a b c) z` in terms
   of `₂F₁ (a - 1) b c z` and `₂F₁ a b c z` without dividing by `a` (valid including at `a = 0`).
2. **Gauss–Ramanujan zero-balanced asymptotics near `x = 1⁻` (`namespace Real`)**: for positive real
   parameters `0 < a` and `0 < b`, we bridge `Real.eulerBeta` onto `ProbabilityTheory.beta`
   (`B(a, b) = Γ(a)Γ(b)/Γ(a + b)`) and introduce `Real.zeroBalancedConst` (`-2γ - ψ(a) - ψ(b)`),
   prove the quantitative bound
   `₂F₁(a, b; a + b; x) - (zeroBalancedConst a b - log(1 - x)) / eulerBeta a b =`
   `O((1 - x) * log(1 - x))` on `𝓝[<] 1`, deduce the zero-remainder limit, `+∞` divergence, and
   `(1 - x) ^ ε` polynomial damping (`0 < ε`), and provide the closed-form witness
   `₂F₁(1, 1; 2; x) = -log(1 - x) / x` along with sharpness of `0 < ε` at `ε = 0`.

## Main declarations

* `Hypergeometric.mul_deriv_add_mul_ordinaryHypergeometric`,
  `Hypergeometric.mul_deriv_ordinaryHypergeometric_sub_one`,
  `Hypergeometric.deriv_ordinaryHypergeometric_sub_one_eq_div`,
  `Hypergeometric.ordinaryHypergeometric_contiguous_a`,
  `Hypergeometric.mul_one_sub_mul_deriv_ordinaryHypergeometric`,
  `Hypergeometric.deriv_ordinaryHypergeometric_eq_contiguous`.
* `Real.eulerBeta`, `Real.eulerBeta_eq_beta`, `Real.eulerBeta_def`, `Real.eulerBeta_symm`,
  `Real.eulerBeta_pos`, `Real.eulerBeta_one_one`, `Real.zeroBalancedConst`,
  `Real.zeroBalancedConst_def`, `Real.zeroBalancedConst_symm`,
  `Real.zeroBalancedConst_add_one_left`, `Real.zeroBalancedConst_one_one`,
  `Real.zeroBalancedConst_half_half`.
* `Real.abs_ordinaryHypergeometric_zeroBalanced_sub_le`,
  `Real.isBigO_ordinaryHypergeometric_zeroBalanced`,
  `Real.tendsto_ordinaryHypergeometric_zeroBalanced_sub_div_zero`,
  `Real.tendsto_ordinaryHypergeometric_zeroBalanced_atTop`,
  `Real.tendsto_rpow_mul_ordinaryHypergeometric_zeroBalanced_zero`,
  `Real.ordinaryHypergeometric_one_one_two`,
  `Real.not_isBoundedUnder_ordinaryHypergeometric_zeroBalanced`,
  `Real.not_tendsto_rpow_zero_mul_ordinaryHypergeometric_zeroBalanced_zero`.

## References

* Zhen-Hang Yang, *Recurrence relations of coefficients involving hypergeometric function with
  an application*, arXiv:2204.04709 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Asymptotics Nat Topology

/-! ### Part A: Contiguous Differential Identities (`namespace Hypergeometric`) -/

namespace Hypergeometric

section ContiguousDeriv

variable {𝕂 : Type*} [RCLike 𝕂]

private lemma eval_ascPochhammer_succ_left_comm {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_ne_zero_of_forall {K : Type*} [Field K] {c : K}
    (hc : ∀ n : ℕ, c + n ≠ 0) (n : ℕ) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩; exact hc k (by linear_combination hkc)

private lemma mul_succ_coeff (a b : 𝕂) {c : 𝕂} (hc0 : c ≠ 0) (n : ℕ) :
    ((n : 𝕂) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      a * b / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  simp only [ordinaryHypergeometricCoefficient, eval_ascPochhammer_succ_left_comm,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn1 : ((n : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [mul_inv, mul_inv]; field_simp [hc0, hn1]

private lemma hasSum_mul_pow_shift₁ (g : ℕ → 𝕂) (z S : 𝕂)
    (hg : HasSum (fun m : ℕ ↦ g m * z ^ m) S) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else g (n - 1) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
    Nat.add_sub_cancel]
  exact (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

private lemma add_nat_mul_coeff_eq (a b c : 𝕂) (n : ℕ) :
    (a + n) * ordinaryHypergeometricCoefficient a b c n =
      a * ordinaryHypergeometricCoefficient (a + 1) b c n := by
  have ha : (ascPochhammer 𝕂 n).eval a * (a + n) = a * (ascPochhammer 𝕂 n).eval (a + 1) := by
    rw [← ascPochhammer_succ_eval, eval_ascPochhammer_succ_left_comm]
  simp only [ordinaryHypergeometricCoefficient]
  linear_combination ((n ! : 𝕂)⁻¹ * (ascPochhammer 𝕂 n).eval b *
    ((ascPochhammer 𝕂 n).eval c)⁻¹) * ha

/-- **Step-up Euler differential identity for `₂F₁`**: on `‖z‖ < 1` with `c + n ≠ 0` (`∀ n : ℕ`),
`z * deriv (₂F₁ a b c) z + a * ₂F₁ a b c z = a * ₂F₁ (a + 1) b c z`. -/
theorem mul_deriv_add_mul_ordinaryHypergeometric (a b : 𝕂) {c z : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    z * deriv (ordinaryHypergeometric a b c) z + a * ordinaryHypergeometric a b c z =
      a * ordinaryHypergeometric (a + 1) b c z := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hf1 : HasSum
      (fun m : ℕ ↦ ((m : 𝕂) + 1) * ordinaryHypergeometricCoefficient a b c (m + 1) * z ^ m)
      (deriv (ordinaryHypergeometric a b c) z) := by
    rw [deriv_ordinaryHypergeometric a b hc hz]
    exact ((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hz).mul_left
      (a * b / c)).congr_fun fun m ↦ by rw [mul_succ_coeff a b hc0 m, mul_assoc]
  have hzf1 : HasSum (fun n : ℕ ↦ (n : 𝕂) * ordinaryHypergeometricCoefficient a b c n * z ^ n)
      (z * deriv (ordinaryHypergeometric a b c) z) :=
    (hasSum_mul_pow_shift₁ _ z _ hf1).congr_fun fun n ↦ by
      cases n <;> simp only [↓reduceIte, CharP.cast_eq_zero, zero_mul,
        Nat.succ_ne_zero, Nat.add_sub_cancel]; push_cast; ring
  have haf0 := (hasSum_ordinaryHypergeometric a b c hz).mul_left a
  have hrhs := (hasSum_ordinaryHypergeometric (a + 1) b c hz).mul_left a
  refine (hzf1.add haf0).unique (hrhs.congr_fun fun n ↦ ?_)
  linear_combination (add_nat_mul_coeff_eq a b c n) * z ^ n

/-- **Shifted upper-parameter differential identity for `₂F₁`**: on `‖z‖ < 1` with
`c + n ≠ 0` (`∀ n : ℕ`),
`z * deriv (₂F₁ (a - 1) b c) z = (a - 1) * (₂F₁ a b c z - ₂F₁ (a - 1) b c z)`. -/
theorem mul_deriv_ordinaryHypergeometric_sub_one (a b : 𝕂) {c z : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    z * deriv (ordinaryHypergeometric (a - 1) b c) z =
      (a - 1) * (ordinaryHypergeometric a b c z - ordinaryHypergeometric (a - 1) b c z) := by
  have h := mul_deriv_add_mul_ordinaryHypergeometric (a - 1) b hc hz
  rw [sub_add_cancel] at h; linear_combination h

/-- **Gauss's three-term contiguous relation in the first upper parameter**
(Abramowitz–Stegun 15.2.10): for all `a, b, c, z : 𝕂` with `c + n ≠ 0` (`∀ n : ℕ`) and
`‖z‖ < 1`,
`(c - a) * ₂F₁ (a - 1) b c z + (2 * a - c - a * z + b * z) * ₂F₁ a b c z +`
`a * (z - 1) * ₂F₁ (a + 1) b c z = 0`. -/
theorem ordinaryHypergeometric_contiguous_a (a b : 𝕂) {c z : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    (c - a) * ordinaryHypergeometric (a - 1) b c z +
      (2 * a - c - a * z + b * z) * ordinaryHypergeometric a b c z +
      a * (z - 1) * ordinaryHypergeometric (a + 1) b c z = 0 := by
  have hminus := (hasSum_ordinaryHypergeometric (a - 1) b c hz).mul_left (c - a)
  have hmid0 := (hasSum_ordinaryHypergeometric a b c hz).mul_left (2 * a - c)
  have hmidz := (hasSum_mul_pow_shift₁ _ z _ (hasSum_ordinaryHypergeometric a b c hz)).mul_left
    (b - a)
  have hplus0 := (hasSum_ordinaryHypergeometric (a + 1) b c hz).mul_left (-a)
  have hplusz := (hasSum_mul_pow_shift₁ _ z _
    (hasSum_ordinaryHypergeometric (a + 1) b c hz)).mul_left a
  have hcomb := (((hminus.add hmid0).add hmidz).add hplus0).add hplusz
  have hzero : HasSum (fun n : ℕ ↦
      (c - a) * (ordinaryHypergeometricCoefficient (a - 1) b c n * z ^ n) +
      (2 * a - c) * (ordinaryHypergeometricCoefficient a b c n * z ^ n) +
      (b - a) * (if n = 0 then 0 else ordinaryHypergeometricCoefficient a b c (n - 1) * z ^ n) +
      (-a) * (ordinaryHypergeometricCoefficient (a + 1) b c n * z ^ n) +
      a * (if n = 0 then 0 else ordinaryHypergeometricCoefficient (a + 1) b c (n - 1) * z ^ n))
      0 := by
    refine (hasSum_zero (α := 𝕂)).congr_fun fun n ↦ ?_
    cases n with
    | zero =>
      simp only [ordinaryHypergeometricCoefficient, Nat.factorial_zero, Nat.cast_one, inv_one,
        ascPochhammer_zero, eval_one, mul_one, pow_zero, ↓reduceIte]; ring
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hm1 : ((m : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hcm : c + (m : 𝕂) ≠ 0 := hc m
      have hpc_m : (ascPochhammer 𝕂 m).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hc m
      have hfac_m : (m ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have ha_sub : (ascPochhammer 𝕂 (m + 1)).eval (a - 1) =
          (a - 1) * (ascPochhammer 𝕂 m).eval a := by
        rw [eval_ascPochhammer_succ_left_comm, sub_add_cancel]
      have ha_succ1 : a * (ascPochhammer 𝕂 m).eval (a + 1) =
          (ascPochhammer 𝕂 m).eval a * (a + m) := by
        rw [← eval_ascPochhammer_succ_left_comm, ascPochhammer_succ_eval]
      have ha_succ2 : a * (ascPochhammer 𝕂 (m + 1)).eval (a + 1) =
          (ascPochhammer 𝕂 m).eval a * (a + m) * (a + (m : 𝕂) + 1) := by
        rw [← eval_ascPochhammer_succ_left_comm, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
        push_cast; ring
      have hc_inv : ((ascPochhammer 𝕂 m).eval c)⁻¹ =
          (c + m) * ((ascPochhammer 𝕂 (m + 1)).eval c)⁻¹ := by
        rw [ascPochhammer_succ_eval, mul_inv]; field_simp [hpc_m, hcm]
      have hfac_inv : (m ! : 𝕂)⁻¹ = ((m : 𝕂) + 1) * (((m + 1)! : 𝕂)⁻¹) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]; push_cast; field_simp [hm1, hfac_m]
      let Q : 𝕂 := (((m + 1)! : 𝕂)⁻¹ * (ascPochhammer 𝕂 m).eval a *
        (ascPochhammer 𝕂 m).eval b * ((ascPochhammer 𝕂 (m + 1)).eval c)⁻¹) * z ^ (m + 1)
      have ht1 : (c - a) * (ordinaryHypergeometricCoefficient (a - 1) b c (m + 1) * z ^ (m + 1)) =
          (c - a) * (a - 1) * (b + m) * Q := by
        dsimp only [ordinaryHypergeometricCoefficient, Q]; rw [ha_sub, ascPochhammer_succ_eval m b]
        ring
      have ht2 : (2 * a - c) * (ordinaryHypergeometricCoefficient a b c (m + 1) * z ^ (m + 1)) =
          (2 * a - c) * (a + m) * (b + m) * Q := by
        dsimp only [ordinaryHypergeometricCoefficient, Q]
        rw [ascPochhammer_succ_eval m a, ascPochhammer_succ_eval m b]; ring
      have ht3 : (b - a) * (ordinaryHypergeometricCoefficient a b c m * z ^ (m + 1)) =
          (b - a) * ((m : 𝕂) + 1) * (c + m) * Q := by
        dsimp only [ordinaryHypergeometricCoefficient, Q]; rw [hfac_inv, hc_inv]; ring
      have ht4 : (-a) * (ordinaryHypergeometricCoefficient (a + 1) b c (m + 1) * z ^ (m + 1)) =
          -(a + m) * (a + (m : 𝕂) + 1) * (b + m) * Q := by
        dsimp only [ordinaryHypergeometricCoefficient, Q]; rw [ascPochhammer_succ_eval m b]
        linear_combination -(((m + 1)! : 𝕂)⁻¹ * ((ascPochhammer 𝕂 m).eval b * (b + m)) *
          ((ascPochhammer 𝕂 (m + 1)).eval c)⁻¹ * z ^ (m + 1)) * ha_succ2
      have ht5 : a * (ordinaryHypergeometricCoefficient (a + 1) b c m * z ^ (m + 1)) =
          (a + m) * ((m : 𝕂) + 1) * (c + m) * Q := by
        dsimp only [ordinaryHypergeometricCoefficient, Q]; rw [hfac_inv, hc_inv]
        linear_combination (((m : 𝕂) + 1) * (((m + 1)! : 𝕂)⁻¹) * (ascPochhammer 𝕂 m).eval b *
          ((c + m) * ((ascPochhammer 𝕂 (m + 1)).eval c)⁻¹) * z ^ (m + 1)) * ha_succ1
      rw [ht1, ht2, ht3, ht4, ht5]; ring
  linear_combination hcomb.unique hzero

/-- **Pole-free contiguous derivative identity for `₂F₁`**: for all `a, b, c, z : 𝕂` (including
`a = 0`) with `c + n ≠ 0` (`∀ n : ℕ`) and `‖z‖ < 1`,
`z * (1 - z) * deriv (₂F₁ a b c) z = (c - a) * ₂F₁ (a - 1) b c z + (a - c + b * z) * ₂F₁ a b c z`.
-/
theorem mul_one_sub_mul_deriv_ordinaryHypergeometric (a b : 𝕂) {c z : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (ordinaryHypergeometric a b c) z =
      (c - a) * ordinaryHypergeometric (a - 1) b c z +
        (a - c + b * z) * ordinaryHypergeometric a b c z := by
  linear_combination (1 - z) * mul_deriv_add_mul_ordinaryHypergeometric a b hc hz -
    ordinaryHypergeometric_contiguous_a a b hc hz

/-- **Divided contiguous derivative formula for `₂F₁`** on the punctured open unit ball
(`‖z‖ < 1`, `z ≠ 0`) when `c + n ≠ 0` (`∀ n : ℕ`). -/
theorem deriv_ordinaryHypergeometric_eq_contiguous (a b : 𝕂) {c z : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    deriv (ordinaryHypergeometric a b c) z =
      ((c - a) * ordinaryHypergeometric (a - 1) b c z +
        (a - c + b * z) * ordinaryHypergeometric a b c z) / (z * (1 - z)) := by
  have h1z : 1 - z ≠ 0 := fun h ↦ by
    have hz1 : z = 1 := by linear_combination -h
    rw [hz1, norm_one] at hz; exact lt_irrefl 1 hz
  rw [eq_div_iff (mul_ne_zero hz0 h1z)]
  linear_combination mul_one_sub_mul_deriv_ordinaryHypergeometric a b hc hz

/-- **Divided shifted upper-parameter derivative formula for `₂F₁`** on the punctured open unit
ball (`‖z‖ < 1`, `z ≠ 0`) when `c + n ≠ 0` (`∀ n : ℕ`). -/
theorem deriv_ordinaryHypergeometric_sub_one_eq_div (a b : 𝕂) {c z : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    deriv (ordinaryHypergeometric (a - 1) b c) z =
      (a - 1) / z * (ordinaryHypergeometric a b c z - ordinaryHypergeometric (a - 1) b c z) := by
  rw [div_mul_eq_mul_div, eq_div_iff hz0]
  linear_combination mul_deriv_ordinaryHypergeometric_sub_one a b hc hz

end ContiguousDeriv

end Hypergeometric

/-! ### Part B: Gauss–Ramanujan Zero-Balanced Asymptotic Near `x = 1⁻` (`namespace Real`) -/

namespace Real

/-- Euler's real Beta function `B(a, b) = Γ(a) * Γ(b) / Γ(a + b)`, factored onto Mathlib's
`ProbabilityTheory.beta`. -/
@[expose] noncomputable def eulerBeta (a b : ℝ) : ℝ := ProbabilityTheory.beta a b

/-- Bridge equating `Real.eulerBeta` with Mathlib's canonical `ProbabilityTheory.beta`. -/
theorem eulerBeta_eq_beta (a b : ℝ) : eulerBeta a b = ProbabilityTheory.beta a b := by rfl

theorem eulerBeta_def (a b : ℝ) :
    eulerBeta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by rfl

/-- Symmetry of Euler's Beta function `eulerBeta a b = eulerBeta b a`. -/
theorem eulerBeta_symm (a b : ℝ) : eulerBeta a b = eulerBeta b a := by
  rw [eulerBeta_def, eulerBeta_def, mul_comm (Real.Gamma a), add_comm a]

/-- Positivity of Euler's Beta function `eulerBeta a b` for `0 < a` and `0 < b`. -/
theorem eulerBeta_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < eulerBeta a b :=
  ProbabilityTheory.beta_pos ha hb

/-- Unit-parameter evaluation `eulerBeta 1 1 = 1`. -/
@[simp] theorem eulerBeta_one_one : eulerBeta 1 1 = 1 := by
  rw [eulerBeta_def, Real.Gamma_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]; norm_num

/-- The Gauss–Ramanujan zero-balanced constant `-2 * γ - ψ(a) - ψ(b)`. -/
noncomputable def zeroBalancedConst (a b : ℝ) : ℝ :=
  -2 * Real.eulerMascheroniConstant - Real.digamma a - Real.digamma b

theorem zeroBalancedConst_def (a b : ℝ) :
    zeroBalancedConst a b = -2 * Real.eulerMascheroniConstant - Real.digamma a - Real.digamma b :=
  by rfl

/-- Symmetry of `zeroBalancedConst`: `zeroBalancedConst a b = zeroBalancedConst b a`. -/
theorem zeroBalancedConst_symm (a b : ℝ) :
    zeroBalancedConst a b = zeroBalancedConst b a := by
  rw [zeroBalancedConst_def, zeroBalancedConst_def]; ring

private lemma ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m ↦ by
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Shift recurrence `zeroBalancedConst (a + 1) b = zeroBalancedConst a b - 1 / a` for `0 < a`. -/
theorem zeroBalancedConst_add_one_left {a : ℝ} (ha : 0 < a) (b : ℝ) :
    zeroBalancedConst (a + 1) b = zeroBalancedConst a b - 1 / a := by
  rw [zeroBalancedConst_def, zeroBalancedConst_def,
    Real.digamma_apply_add_one (ne_neg_nat_of_pos ha)]; ring

/-- Unit-parameter evaluation `zeroBalancedConst 1 1 = 0`. -/
@[simp]
theorem zeroBalancedConst_one_one : zeroBalancedConst 1 1 = 0 := by
  rw [zeroBalancedConst_def, Real.digamma_one]; ring

/-- Half-parameter evaluation `zeroBalancedConst (1 / 2) (1 / 2) = 4 * Real.log 2`. -/
theorem zeroBalancedConst_half_half :
    zeroBalancedConst (1 / 2) (1 / 2) = 4 * Real.log 2 := by
  rw [zeroBalancedConst_def, Real.digamma_one_half]; ring

section ZeroBalancedHelpers

private lemma one_div_sub_one_div_eq {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    1 / x - 1 / y = (y - x) / (x * y) := by field_simp [hx, hy]

private noncomputable def zeroBalTerm (a b : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma (a + n) * Real.Gamma (b + n) / (Real.Gamma (a + b + n) * (n ! : ℝ))

private lemma zeroBalTerm_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < zeroBalTerm a b n :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity)))
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Nat.cast_pos.mpr n.factorial_pos))

private lemma eulerBeta_mul_coeff_eq_zeroBalTerm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    eulerBeta a b * ordinaryHypergeometricCoefficient a b (a + b) n = zeroBalTerm a b n := by
  have hab : 0 < a + b := add_pos ha hb
  have hGa := (Real.Gamma_pos_of_pos ha).ne'
  have hGb := (Real.Gamma_pos_of_pos hb).ne'
  have hGab := (Real.Gamma_pos_of_pos hab).ne'
  have hGabn := (Real.Gamma_pos_of_pos (by positivity : 0 < a + b + (n : ℝ))).ne'
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [eulerBeta_def, ordinaryHypergeometricCoefficient,
    ← Real.Gamma_add_nat_div_Gamma_eq a (ne_neg_nat_of_pos ha),
    ← Real.Gamma_add_nat_div_Gamma_eq b (ne_neg_nat_of_pos hb),
    ← Real.Gamma_add_nat_div_Gamma_eq (a + b) (ne_neg_nat_of_pos hab), zeroBalTerm]
  field_simp [hGa, hGb, hGab, hGabn, hfac]

private lemma mul_succ_zeroBalTerm_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ((n : ℝ) + 1) * zeroBalTerm a b (n + 1) - (n : ℝ) * zeroBalTerm a b n =
      (a * b / (a + b + n)) * zeroBalTerm a b n := by
  have han := (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg n)).ne'
  have hbn := (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg n)).ne'
  have habn : 0 < a + b + (n : ℝ) := add_pos_of_pos_of_nonneg (add_pos ha hb) (Nat.cast_nonneg n)
  have hGabn := (Real.Gamma_pos_of_pos habn).ne'
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  dsimp only [zeroBalTerm]
  rw [Nat.cast_succ, ← add_assoc a, ← add_assoc b, ← add_assoc (a + b), Real.Gamma_add_one han,
    Real.Gamma_add_one hbn, Real.Gamma_add_one habn.ne', Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp [habn.ne', hGabn, hfac, hn1]; ring

private lemma tendsto_natCast_mul_zeroBalTerm (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * zeroBalTerm a b n) atTop (𝓝 1) := by
  have heq := (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ))).mul
    ((((Real.isEquivalent_Gamma_natCast_add_one_add (a - 1)).mul
      (Real.isEquivalent_Gamma_natCast_add_one_add (b - 1))).div
      ((Real.isEquivalent_Gamma_natCast_add_one_add (a + b - 1)).mul
        (Real.isEquivalent_Gamma_natCast_add_one_add 0))))
  have heq' : (fun n : ℕ ↦ (n : ℝ) * zeroBalTerm a b n) ~[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine (heq.congr_left (Eventually.of_forall fun n ↦ ?_)).congr_right ?_
    · simp only [Pi.mul_apply, Pi.div_apply, zeroBalTerm]
      rw [add_zero, Real.Gamma_nat_eq_factorial, show (n : ℝ) + 1 + (a - 1) = a + n by ring,
        show (n : ℝ) + 1 + (b - 1) = b + n by ring,
        show (n : ℝ) + 1 + (a + b - 1) = a + b + n by ring]
    · filter_upwards [eventually_ne_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      simp only [Pi.mul_apply, Pi.div_apply, Real.rpow_zero, one_mul]
      rw [show (n : ℝ) * ((n : ℝ) ^ (a - 1) * (n ! : ℝ) * ((n : ℝ) ^ (b - 1) * (n ! : ℝ)) /
          ((n : ℝ) ^ (a + b - 1) * (n ! : ℝ) * (n ! : ℝ))) =
          (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (a - 1) * (n : ℝ) ^ (b - 1)) /
            (n : ℝ) ^ (a + b - 1) by rw [Real.rpow_one]; field_simp [hfac],
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
        show 1 + (a - 1 + (b - 1)) = a + b - 1 by ring,
        div_self (Real.rpow_pos_of_pos hn_pos _).ne']
  exact heq'.symm.tendsto_nhds tendsto_const_nhds

private lemma zeroBalTerm_sub_inv_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    -(2 * a * b) / ((n : ℝ) + 1) ^ 2 ≤ zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1) ∧
      zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1) ≤ 0 := by
  let u : ℕ → ℝ := fun m ↦ (m : ℝ) * zeroBalTerm a b m
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun m ↦ by
    have hdiff := mul_succ_zeroBalTerm_sub ha hb m
    have hpos := mul_pos (div_pos (mul_pos ha hb) (by positivity : 0 < a + b + m))
      (zeroBalTerm_pos ha hb m)
    dsimp only [u]; rw [Nat.cast_succ]; linarith
  have hu_lim : Tendsto u atTop (𝓝 1) := tendsto_natCast_mul_zeroBalTerm a b
  have hu_le_one : ∀ m : ℕ, u m ≤ 1 := fun m ↦
    ge_of_tendsto hu_lim ((eventually_ge_atTop m).mono fun _ hk ↦ hu_mono hk)
  have hstep_bound : ∀ k : ℕ, 1 ≤ k →
      u (k + 1) - u k ≤ 2 * a * b * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk_ge_one : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hdk : zeroBalTerm a b k ≤ 1 / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos, mul_comm]; exact hu_le_one k
    have hdiff : u (k + 1) - u k = (a * b / (a + b + k)) * zeroBalTerm a b k := by
      dsimp only [u]; rw [Nat.cast_succ]; exact mul_succ_zeroBalTerm_sub ha hb k
    have h1 : (a * b / (a + b + k)) * zeroBalTerm a b k ≤ (a * b / k) * (1 / (k : ℝ)) := by
      gcongr; exacts [(zeroBalTerm_pos ha hb k).le, by linarith]
    have h2 : (a * b / (k : ℝ)) * (1 / (k : ℝ)) ≤
        2 * a * b * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
      rw [one_div_sub_one_div_eq hk_pos.ne' (by positivity), add_sub_cancel_left,
        show (a * b / (k : ℝ)) * (1 / (k : ℝ)) = a * b / (k : ℝ) ^ 2 by ring,
        show 2 * a * b * (1 / ((k : ℝ) * ((k : ℝ) + 1))) =
          (2 * a * b) / ((k : ℝ) * ((k : ℝ) + 1)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos ha hb, show (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * (k : ℝ) ^ 2 by nlinarith]
    exact hdiff.trans_le (h1.trans h2)
  have htele : ∀ L : ℕ, u (n + 1 + L) - 2 * a * b / ((n : ℝ) + 1) ≤ u (n + 1) := fun L ↦ by
    have hsum_eq : u (n + 1 + L) - u (n + 1) =
        ∑ j ∈ range L, (u (n + 1 + j + 1) - u (n + 1 + j)) := by
      simpa [add_assoc] using (sum_range_sub (fun j ↦ u (n + 1 + j)) L).symm
    have hsum_le := sum_le_sum fun j (_ : j ∈ range L) ↦ hstep_bound (n + 1 + j) (by omega)
    have hrhs_eq : ∑ j ∈ range L, 2 * a * b *
          (1 / ((n + 1 + j : ℕ) : ℝ) - 1 / (((n + 1 + j : ℕ) : ℝ) + 1)) =
        2 * a * b / ((n : ℝ) + 1) - 2 * a * b / ((n : ℝ) + 1 + L) := by
      rw [← mul_sum, show 2 * a * b / ((n : ℝ) + 1) - 2 * a * b / ((n : ℝ) + 1 + L) =
        2 * a * b * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + L)) by ring]
      congr 1
      have htel := sum_range_sub' (fun j : ℕ ↦ 1 / ((n : ℝ) + 1 + j)) L
      simp only [Nat.cast_zero, add_zero] at htel; rw [← htel]
      exact sum_congr rfl fun j _ ↦ by push_cast; ring
    have hpos_tail : 0 ≤ 2 * a * b / ((n : ℝ) + 1 + L) := by positivity
    linarith [hsum_eq.trans_le (hsum_le.trans_eq hrhs_eq)]
  have hlim_shift : Tendsto (fun L : ℕ ↦ u (n + 1 + L) - 2 * a * b / ((n : ℝ) + 1))
      atTop (𝓝 (1 - 2 * a * b / ((n : ℝ) + 1))) :=
    ((hu_lim.comp (tendsto_add_atTop_nat (n + 1))).congr fun L ↦ by
      dsimp only [Function.comp_apply]; rw [Nat.add_comm]).sub_const _
  have hlow_u : 1 - 2 * a * b / ((n : ℝ) + 1) ≤ u (n + 1) :=
    le_of_tendsto hlim_shift (Eventually.of_forall htele)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hu_eq : u (n + 1) = ((n : ℝ) + 1) * zeroBalTerm a b (n + 1) := by
    dsimp only [u]; rw [Nat.cast_succ]
  refine ⟨?_, by rw [sub_nonpos, le_div_iff₀ hn1_pos, mul_comm]; linarith [hu_le_one (n + 1)]⟩
  rw [div_le_iff₀ (sq_pos_of_pos hn1_pos)]
  have hmul := mul_le_mul_of_nonneg_right hlow_u hn1_pos.le
  rw [hu_eq, sub_mul, div_mul_cancel₀ _ hn1_pos.ne', one_mul] at hmul
  have hid : (zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 2 =
      (((n : ℝ) + 1) * zeroBalTerm a b (n + 1) - 1) * ((n : ℝ) + 1) := by field_simp [hn1_pos.ne']
  nlinarith

private lemma abs_zeroBalTerm_sub_inv_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    |zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1)| ≤ (2 * a * b) / ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨hlow, hhigh⟩ := zeroBalTerm_sub_inv_bounds ha hb n
  exact abs_le.mpr ⟨by simpa [neg_div] using hlow, hhigh.trans (by positivity)⟩

private lemma summable_one_div_succ_sq : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) :=
  ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))).congr fun _ ↦ by push_cast; rfl

private lemma summable_zeroBalTerm_sub_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Summable (fun n : ℕ ↦ zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1)) :=
  Summable.of_norm_bounded (summable_one_div_succ_sq.mul_left (2 * a * b)) fun n ↦ by
    rw [Real.norm_eq_abs, mul_one_div]; exact abs_zeroBalTerm_sub_inv_le ha hb n

private noncomputable def regZeroBalSum (a b : ℝ) : ℝ :=
  zeroBalTerm a b 0 + ∑' n : ℕ, (zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1))

private lemma zeroBalTerm_add_one_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    zeroBalTerm (a + 1) b n - zeroBalTerm a b n =
      (-b * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b + 1))) *
        ordinaryHypergeometricCoefficient a b (a + b + 1) n := by
  have hab1 : 0 < a + b + 1 := by positivity
  have han : a + (n : ℝ) ≠ 0 := by positivity
  have habn : a + b + (n : ℝ) ≠ 0 := by positivity
  have hGa := (Real.Gamma_pos_of_pos ha).ne'
  have hGb := (Real.Gamma_pos_of_pos hb).ne'
  have hGab1 := (Real.Gamma_pos_of_pos hab1).ne'
  have hGabn := (Real.Gamma_pos_of_pos (by positivity : 0 < a + b + (n : ℝ))).ne'
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [ordinaryHypergeometricCoefficient,
    ← Real.Gamma_add_nat_div_Gamma_eq a (ne_neg_nat_of_pos ha),
    ← Real.Gamma_add_nat_div_Gamma_eq b (ne_neg_nat_of_pos hb),
    ← Real.Gamma_add_nat_div_Gamma_eq (a + b + 1) (ne_neg_nat_of_pos hab1)]
  dsimp only [zeroBalTerm]
  rw [show a + 1 + (n : ℝ) = (a + n) + 1 by ring,
    show a + 1 + b + (n : ℝ) = (a + b + n) + 1 by ring,
    show a + b + 1 + (n : ℝ) = (a + b + n) + 1 by ring, Real.Gamma_add_one han,
    Real.Gamma_add_one habn]
  field_simp [habn, hGa, hGb, hGab1, hGabn, hfac]; ring

private lemma regZeroBalSum_add_one_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    regZeroBalSum (a + 1) b - regZeroBalSum a b = -(1 / a) := by
  have ha1 : 0 < a + 1 := by positivity
  have hc_ne : ∀ n : ℕ, (a + b + 1) + n ≠ 0 := fun n ↦ by positivity
  have hcab : 0 < (a + b + 1) - a - b := by linarith
  let C : ℝ := -b * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b + 1))
  have hdiff_hasSum : HasSum (fun n : ℕ ↦ zeroBalTerm (a + 1) b n - zeroBalTerm a b n)
      (C * (∑' n : ℕ, ordinaryHypergeometricCoefficient a b (a + b + 1) n)) :=
    (((Real.summable_ordinaryHypergeometricCoefficient hc_ne hcab).of_abs).hasSum.mul_left
      C).congr_fun fun n ↦ zeroBalTerm_add_one_sub ha hb n
  have hrhs_val :
      C * (∑' n : ℕ, ordinaryHypergeometricCoefficient a b (a + b + 1) n) = -(1 / a) := by
    rw [Real.tsum_ordinaryHypergeometricCoefficient hc_ne hcab,
      show a + b + 1 - a - b = 1 by ring, show a + b + 1 - a = b + 1 by ring,
      show a + b + 1 - b = a + 1 by ring, Real.Gamma_one, Real.Gamma_add_one ha.ne',
      Real.Gamma_add_one hb.ne']
    have hGa := (Real.Gamma_pos_of_pos ha).ne'
    have hGb := (Real.Gamma_pos_of_pos hb).ne'
    have hGab1 := (Real.Gamma_pos_of_pos (by positivity : 0 < a + b + 1)).ne'
    dsimp only [C]; field_simp [ha.ne', hb.ne', hGa, hGb, hGab1]
  rw [hrhs_val] at hdiff_hasSum
  have hsplit := (hasSum_nat_add_iff' 1).mpr hdiff_hasSum
  simp only [range_one, sum_singleton] at hsplit
  have hsub_tsum : (∑' n : ℕ, (zeroBalTerm (a + 1) b (n + 1) - zeroBalTerm a b (n + 1))) =
      (∑' n : ℕ, (zeroBalTerm (a + 1) b (n + 1) - 1 / ((n : ℝ) + 1))) -
        (∑' n : ℕ, (zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1))) := by
    rw [← (summable_zeroBalTerm_sub_inv ha1 hb).tsum_sub (summable_zeroBalTerm_sub_inv ha hb)]
    exact tsum_congr fun n ↦ by ring
  dsimp only [regZeroBalSum]; linarith [hsub_tsum, hsplit.tsum_eq]

private lemma zeroBalTerm_one_left {b : ℝ} (hb : 0 < b) (k : ℕ) :
    zeroBalTerm 1 b k = 1 / (b + k) := by
  have hbk : b + (k : ℝ) ≠ 0 := by positivity
  have hGbk := (Real.Gamma_pos_of_pos (by positivity : 0 < b + (k : ℝ))).ne'
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [zeroBalTerm, show (1 : ℝ) + k = (k : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial,
    show 1 + b + (k : ℝ) = (b + k) + 1 by ring, Real.Gamma_add_one hbk]
  field_simp [hbk, hGbk, hfac]

private lemma hasSum_gaussSeries_real {b : ℝ} (hb : 0 < b) :
    HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) - 1 / (b + k))
      (Real.digamma b + Real.eulerMascheroniConstant) := by
  rw [← Complex.hasSum_ofReal]
  have hs : ∀ m : ℕ, (b : ℂ) ≠ -(m : ℂ) := fun m hm ↦
    ne_neg_nat_of_pos hb m (by exact_mod_cast hm)
  have hsumC := (Complex.summable_gaussSeries (b : ℂ)).hasSum
  have heq := Complex.digamma_eq_gaussSeries hs
  rw [Complex.digamma_ofReal] at heq
  have htarget : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((b : ℂ) + n))) =
      ((Real.digamma b + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    push_cast; linear_combination -heq
  rw [htarget] at hsumC; exact hsumC.congr_fun fun k ↦ by push_cast; rfl

private lemma regZeroBalSum_one_left {b : ℝ} (hb : 0 < b) :
    regZeroBalSum 1 b = zeroBalancedConst 1 b := by
  have hpart : ∀ N : ℕ, zeroBalTerm 1 b 0 +
      ∑ n ∈ range N, (zeroBalTerm 1 b (n + 1) - 1 / ((n : ℝ) + 1)) =
      1 / (b + N) - ∑ k ∈ range N, (1 / ((k : ℝ) + 1) - 1 / (b + k)) := fun N ↦ by
    simp_rw [zeroBalTerm_one_left hb]
    have h1 := sum_range_succ' (fun k : ℕ ↦ 1 / (b + k)) N
    have h2 := sum_range_succ (fun k : ℕ ↦ 1 / (b + k)) N
    simp only [Nat.cast_zero, add_zero] at h1 ⊢
    rw [sum_sub_distrib, sum_sub_distrib]; linarith
  have hinv_lim : Tendsto (fun N : ℕ ↦ 1 / (b + (N : ℝ))) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left atTop b tendsto_natCast_atTop_atTop)
  have hrhs_lim : Tendsto (fun N : ℕ ↦
      1 / (b + (N : ℝ)) - ∑ k ∈ range N, (1 / ((k : ℝ) + 1) - 1 / (b + k))) atTop
      (𝓝 (-(Real.digamma b + Real.eulerMascheroniConstant))) := by
    simpa using hinv_lim.sub (hasSum_gaussSeries_real hb).tendsto_sum_nat
  have hlhs_lim :=
    (summable_zeroBalTerm_sub_inv zero_lt_one hb).hasSum.tendsto_sum_nat.const_add
      (zeroBalTerm 1 b 0)
  have hval := tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun N ↦ (hpart N).symm)
  rw [show regZeroBalSum 1 b = _ from hval, zeroBalancedConst_def, Real.digamma_one]; ring

private lemma regZeroBalSum_nat_add_one {b : ℝ} (hb : 0 < b) (M : ℕ) :
    regZeroBalSum ((M : ℝ) + 1) b = zeroBalancedConst ((M : ℝ) + 1) b := by
  induction M with
  | zero => simpa using regZeroBalSum_one_left hb
  | succ k ih =>
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [Nat.cast_succ]
    linarith [regZeroBalSum_add_one_left hk1 hb, zeroBalancedConst_add_one_left hk1 b]

private lemma regZeroBalSum_sub_zeroBalancedConst_add_nat {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (N : ℕ) : regZeroBalSum (a + N) b - zeroBalancedConst (a + N) b =
      regZeroBalSum a b - zeroBalancedConst a b := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hak : 0 < a + (k : ℝ) := by positivity
    rw [Nat.cast_succ, ← add_assoc]
    linarith [regZeroBalSum_add_one_left hak hb, zeroBalancedConst_add_one_left hak b]

private lemma antitoneOn_Gamma_div_Gamma_add {b : ℝ} (hb : 0 < b) :
    AntitoneOn (fun u : ℝ ↦ Real.Gamma u / Real.Gamma (u + b)) (Set.Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun u ↦ (Real.log ∘ Real.Gamma) u - (Real.log ∘ Real.Gamma) (u + b)
  have hg_anti : AntitoneOn g (Set.Ioi (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi (0 : ℝ))
      (f' := fun u ↦ Real.digamma u - Real.digamma (u + b)) ?_ ?_ ?_
    · intro u hu
      exact ((Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos hu)).sub
        ((Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos (add_pos hu hb))).comp u
          ((hasDerivAt_id u).add_const b))).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Ioi] at hu
      exact ((Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos hu)).sub
        (((Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos (add_pos hu hb))).comp u
          ((hasDerivAt_id u).add_const b)).congr_deriv (mul_one _))).hasDerivWithinAt
    · intro u hu; rw [interior_Ioi] at hu
      exact sub_nonpos.mpr (Real.monotoneOn_digamma hu (add_pos hu hb) (by linarith))
  intro u hu v hv huv
  change Real.Gamma v / Real.Gamma (v + b) ≤ Real.Gamma u / Real.Gamma (u + b)
  have hge : ∀ w : ℝ, 0 < w → Real.exp (g w) = Real.Gamma w / Real.Gamma (w + b) := fun w hw ↦ by
    dsimp only [g, Function.comp_apply]
    rw [Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos hw),
      Real.exp_log (Real.Gamma_pos_of_pos (add_pos hw hb))]
  rw [← hge v hv, ← hge u hu]
  exact Real.exp_le_exp.mpr (hg_anti hu hv huv)

private lemma antitoneOn_zeroBalTerm {b : ℝ} (hb : 0 < b) (n : ℕ) :
    AntitoneOn (fun u : ℝ ↦ zeroBalTerm u b n) (Set.Ioi (0 : ℝ)) := by
  intro u hu v hv huv
  change zeroBalTerm v b n ≤ zeroBalTerm u b n
  have hun : (0 : ℝ) < u + n := by linarith [Set.mem_Ioi.mp hu, Nat.cast_nonneg (α := ℝ) n]
  have hvn : (0 : ℝ) < v + n := by linarith [Set.mem_Ioi.mp hv, Nat.cast_nonneg (α := ℝ) n]
  have hratio : Real.Gamma (v + n) / Real.Gamma (v + n + b) ≤
      Real.Gamma (u + n) / Real.Gamma (u + n + b) :=
    antitoneOn_Gamma_div_Gamma_add hb hun hvn (by linarith)
  have heq : ∀ w : ℝ, zeroBalTerm w b n =
      (Real.Gamma (w + n) / Real.Gamma (w + n + b)) * (Real.Gamma (b + n) / (n ! : ℝ)) :=
    fun w ↦ by
      dsimp only [zeroBalTerm]
      rw [show w + b + (n : ℝ) = w + n + b by ring, div_mul_div_comm,
        mul_comm (Real.Gamma (w + n)), mul_comm (Real.Gamma (b + n))]
  rw [heq v, heq u]
  exact mul_le_mul_of_nonneg_right hratio
    (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Nat.cast_nonneg _))

private lemma antitoneOn_regZeroBalSum {b : ℝ} (hb : 0 < b) :
    AntitoneOn (fun u : ℝ ↦ regZeroBalSum u b) (Set.Ioi (0 : ℝ)) := by
  intro u hu v hv huv
  change regZeroBalSum v b ≤ regZeroBalSum u b
  have h0 := antitoneOn_zeroBalTerm hb 0 hu hv huv
  have htsum := (summable_zeroBalTerm_sub_inv hv hb).tsum_le_tsum
    (fun n ↦ sub_le_sub_right (antitoneOn_zeroBalTerm hb (n + 1) hu hv huv) _)
    (summable_zeroBalTerm_sub_inv hu hb)
  dsimp only [regZeroBalSum]; linarith

private lemma regZeroBalSum_eq_zeroBalancedConst {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    regZeroBalSum a b = zeroBalancedConst a b := by
  have hbound : ∀ N : ℕ, |regZeroBalSum a b - zeroBalancedConst a b| ≤ 1 / ((N : ℝ) + 1) := by
    intro N
    let M : ℕ := ⌊a + ((N + 1 : ℕ) : ℝ)⌋₊
    have hN1_le_M : N + 1 ≤ M := Nat.le_floor (by linarith)
    have hM_pos_nat : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM_pos_nat
    have haN_pos : (0 : ℝ) < a + ((N + 1 : ℕ) : ℝ) := by positivity
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hM_le : (M : ℝ) ≤ a + ((N + 1 : ℕ) : ℝ) := Nat.floor_le haN_pos.le
    have haN_le : a + ((N + 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hCM : regZeroBalSum (M : ℝ) b = zeroBalancedConst (M : ℝ) b := by
      rw [show (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 by
        exact_mod_cast (Nat.sub_add_cancel hM_pos_nat).symm]
      exact regZeroBalSum_nat_add_one hb (M - 1)
    have hC_low : zeroBalancedConst ((M : ℝ) + 1) b ≤
        regZeroBalSum (a + ((N + 1 : ℕ) : ℝ)) b := by
      rw [← regZeroBalSum_nat_add_one hb M]
      exact antitoneOn_regZeroBalSum hb haN_pos hM1_pos haN_le
    have hC_high : regZeroBalSum (a + ((N + 1 : ℕ) : ℝ)) b ≤ zeroBalancedConst (M : ℝ) b := by
      rw [← hCM]; exact antitoneOn_regZeroBalSum hb hM_pos haN_pos hM_le
    have hZ_low : zeroBalancedConst ((M : ℝ) + 1) b ≤
        zeroBalancedConst (a + ((N + 1 : ℕ) : ℝ)) b := by
      rw [zeroBalancedConst_def, zeroBalancedConst_def]
      linarith [Real.monotoneOn_digamma haN_pos hM1_pos haN_le]
    have hZ_high : zeroBalancedConst (a + ((N + 1 : ℕ) : ℝ)) b ≤ zeroBalancedConst (M : ℝ) b := by
      rw [zeroBalancedConst_def, zeroBalancedConst_def]
      linarith [Real.monotoneOn_digamma hM_pos haN_pos hM_le]
    have hwidth : zeroBalancedConst (M : ℝ) b - zeroBalancedConst ((M : ℝ) + 1) b =
        1 / (M : ℝ) := by rw [zeroBalancedConst_add_one_left hM_pos b]; ring
    have hinv_le : 1 / (M : ℝ) ≤ 1 / ((N : ℝ) + 1) := by gcongr; exact_mod_cast hN1_le_M
    rw [← regZeroBalSum_sub_zeroBalancedConst_add_nat ha hb (N + 1), abs_le]
    refine ⟨?_, ?_⟩ <;> linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hbound)))

private lemma one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - x ^ m ≤ (m : ℝ) * (1 - x) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 1 - x ^ (k + 1) = (1 - x) + x * (1 - x ^ k) := by rw [pow_succ']; ring
    have h3 := mul_le_mul hx1 ih (sub_nonneg.mpr (pow_le_one₀ hx0 hx1)) zero_le_one
    rw [h1, Nat.cast_succ]; linarith

private lemma tsum_one_sub_pow_div_sq_le {x : ℝ} (hx : x ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (∑' n : ℕ, (1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ 2) ≤
      (3 / Real.log 2 + 1) * |(1 - x) * Real.log (1 - x)| := by
  rcases hx with ⟨hx_low, hx_high⟩
  have hx0 : 0 ≤ x := by linarith
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_high
  have hy_gt : (2 : ℝ) < 1 / (1 - x) := by rw [lt_div_iff₀ h1x_pos]; linarith
  let K : ℕ := ⌊1 / (1 - x)⌋₊
  have hK_ge2 : 2 ≤ K := Nat.le_floor hy_gt.le
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hf_sum : Summable (fun n : ℕ ↦ (1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun n ↦ div_nonneg (sub_nonneg.mpr (pow_le_one₀ hx0 hx_high.le)) (by positivity))
      (fun n ↦ by have := pow_nonneg hx0 (n + 1); gcongr; linarith) summable_one_div_succ_sq
  rw [← hf_sum.sum_add_tsum_nat_add K]
  have hhead : ∑ n ∈ range K, (1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ 2 ≤
      (1 - x) * (1 - Real.log (1 - x)) := by
    have hterm : ∀ n ∈ range K,
        (1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ 2 ≤ (1 - x) * (1 / ((n : ℝ) + 1)) := fun n _ ↦ by
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpow := one_sub_pow_le_mul hx0 hx_high.le (n + 1)
      rw [Nat.cast_succ] at hpow
      calc (1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ 2
          ≤ (((n : ℝ) + 1) * (1 - x)) / ((n : ℝ) + 1) ^ 2 := by gcongr
        _ = (1 - x) * (1 / ((n : ℝ) + 1)) := by field_simp [hn1_pos.ne']
    have hfloor : (harmonic K : ℝ) ≤ 1 - Real.log (1 - x) := by
      have hf := harmonic_floor_le_one_add_log (1 / (1 - x)) (by linarith)
      rwa [show Real.log (1 / (1 - x)) = -Real.log (1 - x) by rw [one_div, Real.log_inv],
        ← sub_eq_add_neg] at hf
    calc ∑ n ∈ range K, (1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ 2
        ≤ (1 - x) * ∑ n ∈ range K, (1 / ((n : ℝ) + 1)) :=
          (sum_le_sum hterm).trans_eq (mul_sum ..).symm
      _ = (1 - x) * (harmonic K : ℝ) := by simp [harmonic]
      _ ≤ (1 - x) * (1 - Real.log (1 - x)) := mul_le_mul_of_nonneg_left hfloor h1x_pos.le
  have htail : (∑' j : ℕ, (1 - x ^ (j + K + 1)) / (((j + K : ℕ) : ℝ) + 1) ^ 2) ≤ 2 * (1 - x) := by
    have htele : HasSum
        (fun j : ℕ ↦ 1 / ((K : ℝ) + j) - 1 / ((K : ℝ) + (j + 1 : ℕ))) (1 / (K : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm]
      · have hpart : (fun L : ℕ ↦
            ∑ j ∈ range L, (1 / ((K : ℝ) + j) - 1 / ((K : ℝ) + (j + 1 : ℕ)))) =
            fun L : ℕ ↦ 1 / (K : ℝ) - 1 / ((K : ℝ) + L) := funext fun L ↦ by
          simpa only [Nat.cast_zero, add_zero] using
            sum_range_sub' (fun j : ℕ ↦ 1 / ((K : ℝ) + j)) L
        have hlim : Tendsto (fun L : ℕ ↦ 1 / ((K : ℝ) + L)) atTop (𝓝 0) := by
          simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_left atTop (K : ℝ) tendsto_natCast_atTop_atTop)
        rw [hpart]; simpa using tendsto_const_nhds.sub hlim
      · refine Summable.of_nonneg_of_le (fun j ↦ norm_nonneg _) (fun j ↦ ?_)
          ((summable_nat_add_iff K).mpr
            (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))))
        have hpos1 : (0 : ℝ) < (K : ℝ) + j := by positivity
        have hpos2 : (0 : ℝ) < (K : ℝ) + (j + 1 : ℕ) := by positivity
        rw [Real.norm_eq_abs, one_div_sub_one_div_eq hpos1.ne' hpos2.ne',
          show (K : ℝ) + ↑(j + 1) - ((K : ℝ) + j) = 1 by push_cast; ring,
          abs_of_pos (by positivity)]
        push_cast; gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have htsum_le1 :
        (∑' j : ℕ, (1 - x ^ (j + K + 1)) / (((j + K : ℕ) : ℝ) + 1) ^ 2) ≤ 1 / (K : ℝ) := by
      rw [← htele.tsum_eq]
      refine (hf_sum.comp_injective (add_left_injective K)).tsum_le_tsum (fun j ↦ ?_) htele.summable
      change (1 - x ^ (j + K + 1)) / (((j + K : ℕ) : ℝ) + 1) ^ 2 ≤
        1 / ((K : ℝ) + j) - 1 / ((K : ℝ) + (j + 1 : ℕ))
      have hpos1 : (0 : ℝ) < (K : ℝ) + j := by positivity
      have hpos2 : (0 : ℝ) < (K : ℝ) + (j + 1 : ℕ) := by positivity
      rw [one_div_sub_one_div_eq hpos1.ne' hpos2.ne',
        show (K : ℝ) + ↑(j + 1) - ((K : ℝ) + j) = 1 by push_cast; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      have h1 : 1 - x ^ (j + K + 1) ≤ 1 := by linarith [pow_nonneg hx0 (j + K + 1)]
      have h2 : ((K : ℝ) + j) * ((K : ℝ) + ((j : ℝ) + 1)) ≤ ((j : ℝ) + K + 1) ^ 2 := by nlinarith
      simpa only [one_mul] using mul_le_mul h1 h2 (by positivity) zero_le_one
    have hK1_le : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      linarith
    have hdiv : 1 / (1 - x) ≤ 2 * (K : ℝ) := (Nat.lt_floor_add_one _).le.trans hK1_le
    rw [div_le_iff₀ h1x_pos] at hdiv
    exact htsum_le1.trans ((div_le_iff₀ hK_pos).mpr (by linarith))
  have hlog_neg : Real.log (1 - x) < -Real.log 2 := by
    have h := Real.log_lt_log h1x_pos (by linarith : 1 - x < 1 / 2)
    rwa [one_div, Real.log_inv] at h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbound3 : 3 + (-Real.log (1 - x)) ≤ (3 / Real.log 2 + 1) * (-Real.log (1 - x)) := by
    have h3 : 3 ≤ (3 / Real.log 2) * (-Real.log (1 - x)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith
    linarith
  rw [abs_mul, abs_of_pos h1x_pos, abs_of_neg (by linarith)]
  calc (∑ n ∈ range K, (1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ 2) +
        (∑' j : ℕ, (1 - x ^ (j + K + 1)) / (((j + K : ℕ) : ℝ) + 1) ^ 2)
      ≤ (1 - x) * (1 - Real.log (1 - x)) + 2 * (1 - x) := add_le_add hhead htail
    _ = (1 - x) * (3 + (-Real.log (1 - x))) := by ring
    _ ≤ (1 - x) * ((3 / Real.log 2 + 1) * (-Real.log (1 - x))) :=
        mul_le_mul_of_nonneg_left hbound3 h1x_pos.le
    _ = (3 / Real.log 2 + 1) * ((1 - x) * (-Real.log (1 - x))) := by ring

end ZeroBalancedHelpers

/-- **Quantitative Gauss–Ramanujan zero-balanced remainder bound on `(1 / 2, 1)`**: for `0 < a`,
`0 < b`, and `x ∈ Set.Ioo (1 / 2 : ℝ) 1`,
`|₂F₁ a b (a + b) x - (zeroBalancedConst a b - log(1 - x)) / eulerBeta a b| ≤`
`(2 * a * b * (3 / log 2 + 1) / eulerBeta a b) * |(1 - x) * log(1 - x)|`. -/
theorem abs_ordinaryHypergeometric_zeroBalanced_sub_le {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    |ordinaryHypergeometric a b (a + b) x -
        (zeroBalancedConst a b - Real.log (1 - x)) / eulerBeta a b| ≤
      (2 * a * b * (3 / Real.log 2 + 1) / eulerBeta a b) * |(1 - x) * Real.log (1 - x)| := by
  rcases hx with ⟨hx_low, hx_high⟩
  have hx0 : 0 ≤ x := by linarith
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx_high⟩
  have hB_pos : 0 < eulerBeta a b := eulerBeta_pos ha hb
  have hd_shift := (hasSum_nat_add_iff' 1).mpr
    (((hasSum_ordinaryHypergeometric a b (a + b)
      (by simpa [Real.norm_eq_abs] using hx_abs)).mul_left (eulerBeta a b)).congr_fun
      fun n ↦ by rw [← mul_assoc, eulerBeta_mul_coeff_eq_zeroBalTerm ha hb n])
  simp only [range_one, sum_singleton, pow_zero, mul_one] at hd_shift
  have hr_pow : HasSum
      (fun n : ℕ ↦ (zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1)) * x ^ (n + 1))
      (eulerBeta a b * ordinaryHypergeometric a b (a + b) x - zeroBalTerm a b 0 +
        Real.log (1 - x)) := by
    have h : HasSum (fun n : ℕ ↦ (zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1)) * x ^ (n + 1))
        (eulerBeta a b * ordinaryHypergeometric a b (a + b) x - zeroBalTerm a b 0 -
          (-Real.log (1 - x))) :=
      (hd_shift.sub (Real.hasSum_pow_div_log_of_abs_lt_one hx_abs)).congr_fun fun n ↦ by ring
    rwa [sub_neg_eq_add] at h
  have hrem_hasSum : HasSum
      (fun n : ℕ ↦ (zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1)) * (x ^ (n + 1) - 1))
      (eulerBeta a b * ordinaryHypergeometric a b (a + b) x -
        (zeroBalancedConst a b - Real.log (1 - x))) := by
    have hsub : HasSum
        (fun n : ℕ ↦ (zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1)) * (x ^ (n + 1) - 1))
        (eulerBeta a b * ordinaryHypergeometric a b (a + b) x - zeroBalTerm a b 0 +
          Real.log (1 - x) - ∑' n : ℕ, (zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1))) :=
      (hr_pow.sub (summable_zeroBalTerm_sub_inv ha hb).hasSum).congr_fun fun n ↦ by ring
    have htarget : eulerBeta a b * ordinaryHypergeometric a b (a + b) x - zeroBalTerm a b 0 +
        Real.log (1 - x) - (∑' n : ℕ, (zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1))) =
        eulerBeta a b * ordinaryHypergeometric a b (a + b) x -
          (zeroBalancedConst a b - Real.log (1 - x)) := by
      rw [← regZeroBalSum_eq_zeroBalancedConst ha hb]; dsimp only [regZeroBalSum]; ring
    rwa [htarget] at hsub
  have hmaj_sum : Summable (fun n : ℕ ↦ (2 * a * b) * ((1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ 2)) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by positivity)
        (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hx0 hx_high.le)) (by positivity)))
      (fun n ↦ by have := pow_nonneg hx0 (n + 1); gcongr; linarith)
      (summable_one_div_succ_sq.mul_left (2 * a * b))
  have hterm_bound : ∀ n : ℕ,
      ‖(zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1)) * (x ^ (n + 1) - 1)‖ ≤
        (2 * a * b) * ((1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ 2) := fun n ↦ by
    have h1x_nn : 0 ≤ 1 - x ^ (n + 1) := sub_nonneg.mpr (pow_le_one₀ hx0 hx_high.le)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      show |x ^ (n + 1) - 1| = 1 - x ^ (n + 1) by rw [← abs_neg, neg_sub, abs_of_nonneg h1x_nn]]
    exact (mul_le_mul_of_nonneg_right (abs_zeroBalTerm_sub_inv_le ha hb n) h1x_nn).trans_eq
      (by ring)
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bound hmaj_sum
  have hscaled_diff : |eulerBeta a b * ordinaryHypergeometric a b (a + b) x -
        (zeroBalancedConst a b - Real.log (1 - x))| ≤
      (2 * a * b * (3 / Real.log 2 + 1)) * |(1 - x) * Real.log (1 - x)| := by
    rw [← hrem_hasSum.tsum_eq, ← Real.norm_eq_abs]
    calc ‖∑' n : ℕ, (zeroBalTerm a b (n + 1) - 1 / ((n : ℝ) + 1)) * (x ^ (n + 1) - 1)‖
        ≤ ∑' n : ℕ, (2 * a * b) * ((1 - x ^ (n + 1)) / ((n : ℝ) + 1) ^ 2) :=
          (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_bound hmaj_sum)
      _ ≤ (2 * a * b) * ((3 / Real.log 2 + 1) * |(1 - x) * Real.log (1 - x)|) := by
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (tsum_one_sub_pow_div_sq_le ⟨hx_low, hx_high⟩)
            (by positivity)
      _ = (2 * a * b * (3 / Real.log 2 + 1)) * |(1 - x) * Real.log (1 - x)| := by ring
  rw [show ordinaryHypergeometric a b (a + b) x -
      (zeroBalancedConst a b - Real.log (1 - x)) / eulerBeta a b =
    (eulerBeta a b * ordinaryHypergeometric a b (a + b) x -
      (zeroBalancedConst a b - Real.log (1 - x))) / eulerBeta a b by field_simp [hB_pos.ne'],
    abs_div, abs_of_pos hB_pos, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hscaled_diff hB_pos.le

/-- **Gauss–Ramanujan zero-balanced asymptotic expansion near `x = 1⁻`**: for `0 < a` and
`0 < b`,
`₂F₁ a b (a + b) x - (zeroBalancedConst a b - log(1 - x)) / eulerBeta a b =`
`O[𝓝[<] 1]((1 - x) * log(1 - x))`. -/
theorem isBigO_ordinaryHypergeometric_zeroBalanced {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun x : ℝ ↦ ordinaryHypergeometric a b (a + b) x -
        (zeroBalancedConst a b - Real.log (1 - x)) / eulerBeta a b)
      =O[𝓝[<] (1 : ℝ)] (fun x : ℝ ↦ (1 - x) * Real.log (1 - x)) := by
  refine Asymptotics.IsBigO.of_bound (2 * a * b * (3 / Real.log 2 + 1) / eulerBeta a b) ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
  simpa only [Real.norm_eq_abs] using abs_ordinaryHypergeometric_zeroBalanced_sub_le ha hb hx

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
      have hc : Continuous (fun x : ℝ ↦ (1 : ℝ) - x) := continuous_const.sub continuous_id
      simpa using hc.tendsto (1 : ℝ) |>.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_pos.mpr (Set.mem_Iio.mp hx))

/-- **Zero-remainder limit for zero-balanced `₂F₁` at `x = 1⁻`**: for `0 < a` and `0 < b`,
`₂F₁ a b (a + b) x - (zeroBalancedConst a b - log(1 - x)) / eulerBeta a b → 0` as `x → 1⁻`. -/
theorem tendsto_ordinaryHypergeometric_zeroBalanced_sub_div_zero {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ ordinaryHypergeometric a b (a + b) x -
        (zeroBalancedConst a b - Real.log (1 - x)) / eulerBeta a b)
      (𝓝[<] (1 : ℝ)) (𝓝 0) :=
  (isBigO_ordinaryHypergeometric_zeroBalanced ha hb).trans_tendsto
    (((tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp tendsto_one_sub_nhdsLT_one).congr
      fun _ ↦ by simp [Function.comp_apply, mul_comm])

/-- **Logarithmic divergence of zero-balanced `₂F₁` at `x = 1⁻`**: for `0 < a` and `0 < b`,
`₂F₁ a b (a + b) x → +∞` as `x → 1⁻`. -/
theorem tendsto_ordinaryHypergeometric_zeroBalanced_atTop {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ ordinaryHypergeometric a b (a + b) x) (𝓝[<] (1 : ℝ)) atTop := by
  have hlog : Tendsto (fun x : ℝ ↦ -Real.log (1 - x)) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_one_sub_nhdsLT_one)
  have hlead : Tendsto (fun x : ℝ ↦ (zeroBalancedConst a b - Real.log (1 - x)) / eulerBeta a b)
      (𝓝[<] (1 : ℝ)) atTop :=
    ((tendsto_atTop_add_const_left _ (zeroBalancedConst a b) hlog).congr
      fun _ ↦ by ring).atTop_div_const (eulerBeta_pos ha hb)
  exact (hlead.atTop_add (tendsto_ordinaryHypergeometric_zeroBalanced_sub_div_zero ha hb)).congr
    fun _ ↦ by ring

/-- **Polynomial damping limit for zero-balanced `₂F₁` at `x = 1⁻`**: for `0 < a`, `0 < b`, and
`0 < ε`, `(1 - x) ^ ε * ₂F₁ a b (a + b) x → 0` as `x → 1⁻`. -/
theorem tendsto_rpow_mul_ordinaryHypergeometric_zeroBalanced_zero {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ (1 - x) ^ ε * ordinaryHypergeometric a b (a + b) x)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hrpow : Tendsto (fun x : ℝ ↦ (1 - x) ^ ε) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hε.ne'] using
      ((Real.continuousAt_rpow_const 0 ε (Or.inr hε.le)).tendsto).comp
        (tendsto_nhds_of_tendsto_nhdsWithin tendsto_one_sub_nhdsLT_one)
  have hlog_rpow : Tendsto (fun x : ℝ ↦ Real.log (1 - x) * (1 - x) ^ ε / eulerBeta a b)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_log_mul_rpow_nhdsGT_zero hε).comp
      tendsto_one_sub_nhdsLT_one).div_const (eulerBeta a b)
  have hcomb := ((hrpow.mul (tendsto_ordinaryHypergeometric_zeroBalanced_sub_div_zero ha hb)).add
    (hrpow.mul_const (zeroBalancedConst a b / eulerBeta a b))).sub hlog_rpow
  simp only [mul_zero, zero_mul, add_zero, sub_zero] at hcomb
  exact hcomb.congr fun _ ↦ by ring

/-! ### Part C: Concrete Witnesses -/

private lemma ascPochhammer_eval_two_real (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1)! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]; push_cast; ring

/-- **Closed-form logarithmic evaluation `₂F₁ 1 1 2 x = -log(1 - x) / x`** for
`x ∈ Set.Ioo (-1 : ℝ) 1` with `x ≠ 0`. -/
theorem ordinaryHypergeometric_one_one_two {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    ordinaryHypergeometric (1 : ℝ) 1 2 x = -Real.log (1 - x) / x := by
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  have h1 : HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n : ℝ) + 1))
      (x * ordinaryHypergeometric (1 : ℝ) 1 2 x) :=
    ((hasSum_ordinaryHypergeometric (1 : ℝ) 1 2
      (by simpa [Real.norm_eq_abs] using hx_abs)).mul_left x).congr_fun fun n ↦ by
      have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one,
        ascPochhammer_eval_two_real, Nat.factorial_succ]
      push_cast; rw [pow_succ']; field_simp [hfac, hn1]
  rw [eq_div_iff hx0]
  linear_combination h1.unique (Real.hasSum_pow_div_log_of_abs_lt_one hx_abs)

/-- **Unboundedness of zero-balanced `₂F₁` near `x = 1⁻`**: for `0 < a` and `0 < b`,
`x ↦ ₂F₁ a b (a + b) x` is not bounded above on `𝓝[<] 1`. -/
theorem not_isBoundedUnder_ordinaryHypergeometric_zeroBalanced {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ¬ IsBoundedUnder (· ≤ ·) (𝓝[<] (1 : ℝ)) (fun x : ℝ ↦ ordinaryHypergeometric a b (a + b) x) :=
  not_isBoundedUnder_of_tendsto_atTop (tendsto_ordinaryHypergeometric_zeroBalanced_atTop ha hb)

/-- **Sharpness of `0 < ε` in polynomial damping at `ε = 0`**: for `0 < a` and `0 < b`,
`(1 - x) ^ 0 * ₂F₁ a b (a + b) x` does not converge to `0` on `𝓝[<] 1`. -/
theorem not_tendsto_rpow_zero_mul_ordinaryHypergeometric_zeroBalanced_zero {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ¬ Tendsto (fun x : ℝ ↦ (1 - x) ^ (0 : ℝ) * ordinaryHypergeometric a b (a + b) x)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := fun ht ↦ by
  simp only [Real.rpow_zero, one_mul] at ht
  exact not_isBoundedUnder_ordinaryHypergeometric_zeroBalanced ha hb ht.isBoundedUnder_le

end Real

end
