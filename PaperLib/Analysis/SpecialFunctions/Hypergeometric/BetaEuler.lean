module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Incomplete Beta Representations, Gauss Contiguous Shifts, and Euler–Beta Hypergeometric Integrals

This module develops classical connections between Euler's beta and incomplete beta functions,
Gauss's ordinary hypergeometric function `₂F₁`, and the generalized hypergeometric series `₃F₂`:

1. **Incomplete beta representations via `₂F₁` (DLMF 8.17.7 & 8.17.8)**:
   - `Real.integral_rpow_mul_one_sub_rpow_eq_ordinaryHypergeometric` and
     `Real.integral_rpow_mul_one_sub_rpow_eq_one_sub_rpow_mul_ordinaryHypergeometric` for `0 < a`
     and `0 ≤ x < 1`, derived from Euler's integral representation and Euler's transformation;
   - `TauCeti.regularizedIncompleteBeta_eq_ordinaryHypergeometric` and
     `TauCeti.regularizedIncompleteBeta_eq_mul_ordinaryHypergeometric` for `0 < a`, `0 < b`, and
     `0 ≤ x < 1`.
2. **Gauss contiguous shift relations (DLMF 15.5.16)**:
   - `ordinaryHypergeometric_sub_left_one` over `[RCLike 𝕂]` for `c ≠ 0` and `‖z‖ < 1`:
     `₂F₁(a, b; c; z) - ₂F₁(a - 1, b; c; z) = (b * z / c) * ₂F₁(a, b + 1; c + 1; z)`;
   - `Real.ordinaryHypergeometric_one_left_sub_one` and
     `Real.ordinaryHypergeometric_one_right_sub_one` on `|x| < 1`.
3. **`₃F₂` bridges and Euler–Beta integral transform (DLMF 16.5.2)**:
   - `₃F₂` parameter permutations (`Hypergeometric.generalized_three_two_perm_upper₀₁`,
     `Hypergeometric.generalized_three_two_perm_upper₁₂`,
     `Hypergeometric.generalized_three_two_perm_upper₀₂`,
     `Hypergeometric.generalized_three_two_perm_lower`) and left-parameter cancellation
     (`Hypergeometric.generalized_three_two_cancel_left_eq_ordinaryHypergeometric`,
     `Hypergeometric.generalized_three_two_cancel_left_eq_ordinaryHypergeometric_of_pos`),
     reusing `Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric`;
   - `Real.intervalIntegrable_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric` and
     `Real.integral_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric` for `0 < d`, `0 < e`,
     `∀ n : ℕ, c + n ≠ 0`, and `0 < c + e - a - b`, proved via termwise series integration on
     `(0, 1)` and Gamma-ratio asymptotics;
   - `Hypergeometric.hasSum_generalized_three_two_one_two` and
     `Hypergeometric.generalized_three_two_one_two_eq` for `a ≠ 0`, `b ≠ 0`,
     `∀ n : ℕ, c + n ≠ 0`, and `0 < c - a - b`.
4. **Non-vacuity and sharpness witnesses**: concrete closed-form evaluations and boundary
   sharpness counterexamples at `c + e - a - b = 0` and `c - a - b = 0`.

## Main declarations

* `Real.integral_rpow_mul_one_sub_rpow_eq_ordinaryHypergeometric`,
  `Real.integral_rpow_mul_one_sub_rpow_eq_one_sub_rpow_mul_ordinaryHypergeometric`,
  `TauCeti.regularizedIncompleteBeta_eq_ordinaryHypergeometric`,
  `TauCeti.regularizedIncompleteBeta_eq_mul_ordinaryHypergeometric`.
* `ordinaryHypergeometric_sub_left_one`, `Real.ordinaryHypergeometric_one_left_sub_one`,
  `Real.ordinaryHypergeometric_one_right_sub_one`.
* `Hypergeometric.generalized_three_two_perm_upper₀₁`,
  `Hypergeometric.generalized_three_two_perm_upper₁₂`,
  `Hypergeometric.generalized_three_two_perm_upper₀₂`,
  `Hypergeometric.generalized_three_two_perm_lower`,
  `Hypergeometric.generalized_three_two_cancel_left_eq_ordinaryHypergeometric`,
  `Hypergeometric.generalized_three_two_cancel_left_eq_ordinaryHypergeometric_of_pos`,
  `Real.intervalIntegrable_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric`,
  `Real.integral_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric`,
  `Hypergeometric.hasSum_generalized_three_two_one_two`,
  `Hypergeometric.generalized_three_two_one_two_eq`.
* `TauCeti.regularizedIncompleteBeta_one_two_half_witness`,
  `Real.integral_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric_witness`,
  `Hypergeometric.generalized_three_two_one_two_eq_witness`,
  `Real.not_intervalIntegrable_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric_zero`,
  `Hypergeometric.generalized_three_two_one_two_ne_of_le`.

## References

* Matthew LeDuc, *The Continuous Rank Probability Score of a Generalized Beta-Prime Distribution
  and Some Special Cases*, arXiv:2603.13622 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped Asymptotics ENNReal Nat Topology

section Helpers

private lemma eval_ascPochhammer_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ordinaryHypergeometric_zero_left_eq_one {𝕂 : Type*} [RCLike 𝕂] (b c z : 𝕂) :
    ordinaryHypergeometric 0 b c z = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    have h0 : (ascPochhammer 𝕂 n).eval (0 : 𝕂) = 0 :=
      ascPochhammer_ne_zero_eval_zero 𝕂 hn
    simp [h0]

end Helpers

/-! ### 1. Incomplete Beta Representations via `₂F₁` (DLMF 8.17.7 & 8.17.8) -/

namespace Real

/-- **Hypergeometric representation of the incomplete beta integral** (DLMF 8.17.7):
for `0 < a`, `b : ℝ`, and `0 ≤ x < 1`,
`∫ t in 0..x, t ^ (a - 1) * (1 - t) ^ (b - 1) = (x ^ a / a) * ₂F₁(a, 1 - b; a + 1; x)`. -/
theorem integral_rpow_mul_one_sub_rpow_eq_ordinaryHypergeometric {a : ℝ} (b : ℝ) {x : ℝ}
    (ha : 0 < a) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      (x ^ a / a) * ordinaryHypergeometric a (1 - b) (a + 1) x := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [Real.zero_rpow ha.ne']
  · have hx_abs : |x| < 1 := by rw [abs_of_pos hx_pos]; exact hx1
    have heuler := ordinaryHypergeometric_eq_euler_integral (1 - b) ha (by linarith : a < a + 1)
      hx_abs
    have hGamma : Real.Gamma (a + 1) / (Real.Gamma a * Real.Gamma (a + 1 - a)) = a := by
      have ha1 : a + 1 - a = 1 := by ring
      rw [ha1, Real.Gamma_one, mul_one, Real.Gamma_add_one ha.ne']
      field_simp [(Real.Gamma_pos_of_pos ha).ne']
    have hint_eq : ∫ u in (0 : ℝ)..1,
        u ^ (a - 1) * (1 - u) ^ (a + 1 - a - 1) * (1 - x * u) ^ (-(1 - b)) =
        ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - x * u) ^ (b - 1) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have h0 : a + 1 - a - 1 = 0 := by ring
      have hb1 : -(1 - b) = b - 1 := by ring
      rw [h0, Real.rpow_zero, mul_one, hb1]
    rw [hGamma, hint_eq] at heuler
    have hsub := intervalIntegral.smul_integral_comp_mul_left
      (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) x (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hsub
    have hpull : ∫ u in (0 : ℝ)..1, (x * u) ^ (a - 1) * (1 - x * u) ^ (b - 1) =
        x ^ (a - 1) * ∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - x * u) ^ (b - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      rw [Real.mul_rpow hx_pos.le hu.1]; ring
    have hxa : x * x ^ (a - 1) = x ^ a := by
      calc x * x ^ (a - 1) = x ^ (1 : ℝ) * x ^ (a - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (a - 1)) := (Real.rpow_add hx_pos 1 (a - 1)).symm
        _ = x ^ a := by ring_nf
    rw [← hsub, hpull, ← mul_assoc, hxa, heuler]
    field_simp [ha.ne']

/-- **Euler-transformed incomplete beta integral** (DLMF 8.17.8):
for `0 < a`, `b : ℝ`, and `0 ≤ x < 1`,
`∫ t in 0..x, t ^ (a - 1) * (1 - t) ^ (b - 1) =`
`(x ^ a * (1 - x) ^ b / a) * ₂F₁(a + b, 1; a + 1; x)`. -/
theorem integral_rpow_mul_one_sub_rpow_eq_one_sub_rpow_mul_ordinaryHypergeometric
    {a : ℝ} (b : ℝ) {x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      (x ^ a * (1 - x) ^ b / a) * ordinaryHypergeometric (a + b) 1 (a + 1) x := by
  have hx_abs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hc : ∀ n : ℕ, (a + 1) + n ≠ 0 := fun n ↦ by positivity
  have heul := ordinaryHypergeometric_euler_transform a (1 - b) hc hx_abs
  have he1 : (a + 1) - a - (1 - b) = b := by ring
  have he2 : (a + 1) - a = 1 := by ring
  have he3 : (a + 1) - (1 - b) = a + b := by ring
  rw [he1, he2, he3, ordinaryHypergeometric_symm 1 (a + b)] at heul
  rw [integral_rpow_mul_one_sub_rpow_eq_ordinaryHypergeometric b ha hx0 hx1, heul]
  ring

end Real

namespace TauCeti

/-- **Hypergeometric representation of `TauCeti.regularizedIncompleteBeta`** (DLMF 8.17.7):
for `0 < a`, `0 < b`, and `0 ≤ x < 1`,
`regularizedIncompleteBeta a b x =`
`(x ^ a / (a * ProbabilityTheory.beta a b)) * ₂F₁(a, 1 - b; a + 1; x)`. -/
theorem regularizedIncompleteBeta_eq_ordinaryHypergeometric {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    regularizedIncompleteBeta a b x =
      (x ^ a / (a * ProbabilityTheory.beta a b)) *
        ordinaryHypergeometric a (1 - b) (a + 1) x := by
  rw [regularizedIncompleteBeta_def_of_mem_Icc ha hb ⟨hx0, hx1.le⟩,
    Real.integral_rpow_mul_one_sub_rpow_eq_ordinaryHypergeometric b ha hx0 hx1]
  ring

/-- **Euler-transformed representation of `TauCeti.regularizedIncompleteBeta`** (DLMF 8.17.8):
for `0 < a`, `0 < b`, and `0 ≤ x < 1`,
`regularizedIncompleteBeta a b x =`
`(x ^ a * (1 - x) ^ b / (a * ProbabilityTheory.beta a b)) * ₂F₁(a + b, 1; a + 1; x)`. -/
theorem regularizedIncompleteBeta_eq_mul_ordinaryHypergeometric {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    regularizedIncompleteBeta a b x =
      (x ^ a * (1 - x) ^ b / (a * ProbabilityTheory.beta a b)) *
        ordinaryHypergeometric (a + b) 1 (a + 1) x := by
  rw [regularizedIncompleteBeta_def_of_mem_Icc ha hb ⟨hx0, hx1.le⟩,
    Real.integral_rpow_mul_one_sub_rpow_eq_one_sub_rpow_mul_ordinaryHypergeometric b ha hx0 hx1]
  ring

end TauCeti

/-! ### 2. Gauss Contiguous Shift Relation (DLMF 15.5.16) -/

section GaussContiguousShift

private lemma ordinaryHypergeometricCoefficient_sub_left_one {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c : 𝕂} (hc : c ≠ 0) (k : ℕ) :
    ordinaryHypergeometricCoefficient a b c (k + 1) -
        ordinaryHypergeometricCoefficient (a - 1) b c (k + 1) =
      (b / c) * ordinaryHypergeometricCoefficient a (b + 1) (c + 1) k := by
  simp only [ordinaryHypergeometricCoefficient]
  by_cases hck : (ascPochhammer 𝕂 k).eval (c + 1) = 0
  · have hck1 : (ascPochhammer 𝕂 (k + 1)).eval c = 0 := by
      rw [eval_ascPochhammer_succ_left, hck, mul_zero]
    simp [hck, hck1]
  · have hk1 : ((k : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hkf : (k ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have ha1 : (ascPochhammer 𝕂 (k + 1)).eval (a - 1) =
        (a - 1) * (ascPochhammer 𝕂 k).eval a := by
      rw [eval_ascPochhammer_succ_left, sub_add_cancel]
    rw [ascPochhammer_succ_eval k a, ha1, eval_ascPochhammer_succ_left k b,
      eval_ascPochhammer_succ_left k c, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    field_simp [hc, hck, hk1, hkf]
    ring

/-- **Gauss contiguous relation** (DLMF 15.5.16): over any `[RCLike 𝕂]`, for `c ≠ 0` and
`‖z‖ < 1`,
`₂F₁(a, b; c; z) - ₂F₁(a - 1, b; c; z) = (b * z / c) * ₂F₁(a, b + 1; c + 1; z)`. -/
theorem ordinaryHypergeometric_sub_left_one {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : c ≠ 0) (hz : ‖z‖ < 1) :
    ordinaryHypergeometric a b c z - ordinaryHypergeometric (a - 1) b c z =
      (b * z / c) * ordinaryHypergeometric a (b + 1) (c + 1) z := by
  have h1 := hasSum_ordinaryHypergeometric a b c hz
  have h2 := hasSum_ordinaryHypergeometric (a - 1) b c hz
  have hsub := h1.sub h2
  rw [← hasSum_nat_add_iff' 1, range_one, sum_singleton] at hsub
  have h0 : ordinaryHypergeometricCoefficient a b c 0 * z ^ 0 -
      ordinaryHypergeometricCoefficient (a - 1) b c 0 * z ^ 0 = 0 := by
    simp [ordinaryHypergeometricCoefficient]
  rw [h0, sub_zero] at hsub
  have hrhs : HasSum
      (fun k : ℕ ↦ (b * z / c) * (ordinaryHypergeometricCoefficient a (b + 1) (c + 1) k * z ^ k))
      ((b * z / c) * ordinaryHypergeometric a (b + 1) (c + 1) z) :=
    (hasSum_ordinaryHypergeometric a (b + 1) (c + 1) hz).mul_left (b * z / c)
  refine hsub.unique (hrhs.congr_fun fun k ↦ ?_)
  have hstep := ordinaryHypergeometricCoefficient_sub_left_one a b hc k
  calc ordinaryHypergeometricCoefficient a b c (k + 1) * z ^ (k + 1) -
        ordinaryHypergeometricCoefficient (a - 1) b c (k + 1) * z ^ (k + 1)
      = (ordinaryHypergeometricCoefficient a b c (k + 1) -
          ordinaryHypergeometricCoefficient (a - 1) b c (k + 1)) * z ^ (k + 1) := by ring
    _ = ((b / c) * ordinaryHypergeometricCoefficient a (b + 1) (c + 1) k) * (z * z ^ k) := by
          rw [hstep, pow_succ']
    _ = (b * z / c) * (ordinaryHypergeometricCoefficient a (b + 1) (c + 1) k * z ^ k) := by ring

end GaussContiguousShift

namespace Real

/-- **Shift identity at first parameter `1`**: for `b, c, x : ℝ` with `c ≠ 0` and `|x| < 1`,
`₂F₁(1, b; c; x) - 1 = (b * x / c) * ₂F₁(b + 1, 1; c + 1; x)`. -/
theorem ordinaryHypergeometric_one_left_sub_one (b : ℝ) {c x : ℝ}
    (hc : c ≠ 0) (hx : |x| < 1) :
    ordinaryHypergeometric 1 b c x - 1 =
      (b * x / c) * ordinaryHypergeometric (b + 1) 1 (c + 1) x := by
  have hz : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hsub := ordinaryHypergeometric_sub_left_one (1 : ℝ) b hc hz
  rw [sub_self, ordinaryHypergeometric_zero_left_eq_one,
    ordinaryHypergeometric_symm (1 : ℝ) (b + 1) (c + 1)] at hsub
  exact hsub

/-- **Symmetric shift identity at second parameter `1`**: for `a, c, x : ℝ` with `c ≠ 0` and
`|x| < 1`, `₂F₁(a, 1; c; x) - 1 = (a * x / c) * ₂F₁(a + 1, 1; c + 1; x)`. -/
theorem ordinaryHypergeometric_one_right_sub_one (a : ℝ) {c x : ℝ}
    (hc : c ≠ 0) (hx : |x| < 1) :
    ordinaryHypergeometric a 1 c x - 1 =
      (a * x / c) * ordinaryHypergeometric (a + 1) 1 (c + 1) x := by
  rw [ordinaryHypergeometric_symm a 1 c]
  exact ordinaryHypergeometric_one_left_sub_one a hc hx

end Real

/-! ### 3. `₃F₂` Bridges and Euler–Beta Integral Transform (DLMF 16.5.2) -/

namespace Hypergeometric

section ThreeTwoBridges

variable {K : Type*} [Field K] [TopologicalSpace K]

/-- Swap the first two upper parameters in `Hypergeometric.generalized` of order `(3, 2)`. -/
theorem generalized_three_two_perm_upper₀₁ (a₀ a₁ a₂ b₀ b₁ z : K) :
    generalized ![a₀, a₁, a₂] ![b₀, b₁] z = generalized ![a₁, a₀, a₂] ![b₀, b₁] z := by
  have h : (![a₀, a₁, a₂] : Fin 3 → K) = ![a₁, a₀, a₂] ∘ Equiv.swap 0 1 := by
    funext i; fin_cases i <;> rfl
  rw [h, generalized_comp_perm_upper]

/-- Swap the last two upper parameters in `Hypergeometric.generalized` of order `(3, 2)`. -/
theorem generalized_three_two_perm_upper₁₂ (a₀ a₁ a₂ b₀ b₁ z : K) :
    generalized ![a₀, a₁, a₂] ![b₀, b₁] z = generalized ![a₀, a₂, a₁] ![b₀, b₁] z := by
  have h : (![a₀, a₁, a₂] : Fin 3 → K) = ![a₀, a₂, a₁] ∘ Equiv.swap 1 2 := by
    funext i; fin_cases i <;> rfl
  rw [h, generalized_comp_perm_upper]

/-- Swap the first and third upper parameters in `Hypergeometric.generalized` of order `(3, 2)`. -/
theorem generalized_three_two_perm_upper₀₂ (a₀ a₁ a₂ b₀ b₁ z : K) :
    generalized ![a₀, a₁, a₂] ![b₀, b₁] z = generalized ![a₂, a₁, a₀] ![b₀, b₁] z := by
  have h : (![a₀, a₁, a₂] : Fin 3 → K) = ![a₂, a₁, a₀] ∘ Equiv.swap 0 2 := by
    funext i; fin_cases i <;> rfl
  rw [h, generalized_comp_perm_upper]

/-- Swap the two lower parameters in `Hypergeometric.generalized` of order `(3, 2)`. -/
theorem generalized_three_two_perm_lower (a₀ a₁ a₂ b₀ b₁ z : K) :
    generalized ![a₀, a₁, a₂] ![b₀, b₁] z = generalized ![a₀, a₁, a₂] ![b₁, b₀] z := by
  have h : (![b₀, b₁] : Fin 2 → K) = ![b₁, b₀] ∘ Equiv.swap 0 1 := by
    funext j; fin_cases j <;> rfl
  rw [h, generalized_comp_perm_lower]

/-- **Left parameter cancellation in `₃F₂`**: when `(c)_k ≠ 0` for all `k : ℕ`,
`₃F₂(c, a₁, a₂; c, b₁; z) = ₂F₁(a₁, a₂; b₁; z)`. -/
theorem generalized_three_two_cancel_left_eq_ordinaryHypergeometric [IsTopologicalRing K]
    (c a₁ a₂ b₁ z : K) (hc : ∀ k : ℕ, (ascPochhammer K k).eval c ≠ 0) :
    generalized ![c, a₁, a₂] ![c, b₁] z = ordinaryHypergeometric a₁ a₂ b₁ z := by
  have hca : (![c, a₁, a₂] : Fin 3 → K) = Fin.cons c ![a₁, a₂] := by
    funext i; fin_cases i <;> rfl
  have hcb : (![c, b₁] : Fin 2 → K) = Fin.cons c ![b₁] := by
    funext j; fin_cases j <;> rfl
  rw [hca, hcb, generalized_cancel_head c ![a₁, a₂] ![b₁] z hc,
    generalized_two_one_eq_ordinaryHypergeometric]

/-- **Positive-parameter cancellation in real `₃F₂`**: for `0 < c`,
`₃F₂(c, a₁, a₂; c, b₁; z) = ₂F₁(a₁, a₂; b₁; z)`. -/
theorem generalized_three_two_cancel_left_eq_ordinaryHypergeometric_of_pos
    {c : ℝ} (a₁ a₂ b₁ z : ℝ) (hc : 0 < c) :
    generalized ![c, a₁, a₂] ![c, b₁] z = ordinaryHypergeometric a₁ a₂ b₁ z :=
  generalized_three_two_cancel_left_eq_ordinaryHypergeometric c a₁ a₂ b₁ z
    fun k ↦ (ascPochhammer_pos k c hc).ne'

end ThreeTwoBridges

end Hypergeometric

namespace Real

private lemma isEquivalent_ordinaryHypergeometricCoeff_mul_beta {a b c d e : ℝ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k) (hc : ∀ k : ℕ, c + k ≠ 0)
    (hd : 0 < d) (he : 0 < e) :
    (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * ProbabilityTheory.beta (d + n) e)
      ~[atTop]
      fun n : ℕ ↦
        (Real.Gamma c * Real.Gamma e / (Real.Gamma a * Real.Gamma b)) *
          (n : ℝ) ^ (a + b - c - e - 1) := by
  have hc' : ∀ k : ℕ, c ≠ -k := fun k hk ↦ hc k (by linear_combination hk)
  have hGa := Real.Gamma_ne_zero ha
  have hGb := Real.Gamma_ne_zero hb
  have hGc := Real.Gamma_ne_zero hc'
  have hnum := ((Real.isEquivalent_Gamma_natCast_add_one_add (a - 1)).mul
    (Real.isEquivalent_Gamma_natCast_add_one_add (b - 1))).mul
    (Real.isEquivalent_Gamma_natCast_add_one_add (d - 1))
  have hden := ((Real.isEquivalent_Gamma_natCast_add_one_add 0).mul
    (Real.isEquivalent_Gamma_natCast_add_one_add (c - 1))).mul
    (Real.isEquivalent_Gamma_natCast_add_one_add (d + e - 1))
  have hquot := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
    Real.Gamma c * Real.Gamma e / (Real.Gamma a * Real.Gamma b))).mul (hnum.div hden)
  refine (hquot.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hGcn_ne : Real.Gamma (c + n) ≠ 0 :=
      Real.Gamma_ne_zero fun k hk ↦ hc (n + k) (by push_cast; linear_combination hk)
    have hGden_ne : Real.Gamma (d + e + n) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity : 0 < d + e + n)).ne'
    have hfac : Real.Gamma ((n : ℝ) + 1 + 0) = (n ! : ℝ) := by
      rw [add_zero, Real.Gamma_nat_eq_factorial]
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have ha_arg : (n : ℝ) + 1 + (a - 1) = a + n := by ring
    have hb_arg : (n : ℝ) + 1 + (b - 1) = b + n := by ring
    have hd_arg : (n : ℝ) + 1 + (d - 1) = d + n := by ring
    have hc_arg : (n : ℝ) + 1 + (c - 1) = c + n := by ring
    have hde_arg : (n : ℝ) + 1 + (d + e - 1) = d + e + n := by ring
    have hdne_arg : d + (n : ℝ) + e = d + e + n := by ring
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [hfac, ha_arg, hb_arg, hd_arg, hc_arg, hde_arg,
      ordinaryHypergeometricCoefficient, ProbabilityTheory.beta,
      ← Real.Gamma_add_nat_div_Gamma_eq a ha, ← Real.Gamma_add_nat_div_Gamma_eq b hb,
      ← Real.Gamma_add_nat_div_Gamma_eq c hc', hdne_arg]
    field_simp [hGa, hGb, hGc, hGcn_ne, hGden_ne, hn_ne]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hfac_cancel : (n : ℝ) ^ (a - 1) * (n ! : ℝ) * ((n : ℝ) ^ (b - 1) * (n ! : ℝ)) *
        ((n : ℝ) ^ (d - 1) * (n ! : ℝ)) /
        ((n ! : ℝ) * ((n : ℝ) ^ (c - 1) * (n ! : ℝ)) *
          ((n : ℝ) ^ (d + e - 1) * (n ! : ℝ))) =
        (n : ℝ) ^ (a - 1) * (n : ℝ) ^ (b - 1) * (n : ℝ) ^ (d - 1) /
          ((n : ℝ) ^ (c - 1) * (n : ℝ) ^ (d + e - 1)) := by
      field_simp [hfac]
    have hexp : a - 1 + (b - 1) + (d - 1) - (c - 1 + (d + e - 1)) = a + b - c - e - 1 := by ring
    simp only [Pi.mul_apply, Pi.div_apply, Real.rpow_zero, one_mul]
    congr 1
    rw [hfac_cancel, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
      ← Real.rpow_sub hn_pos, hexp]

private lemma summable_abs_ordinaryHypergeometricCoeff_mul_beta {a b c d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (hc : ∀ n : ℕ, c + n ≠ 0) (hceab : 0 < c + e - a - b) :
    Summable (fun n : ℕ ↦
      |ordinaryHypergeometricCoefficient a b c n| * ProbabilityTheory.beta (d + n) e) := by
  by_cases hab : (∃ k : ℕ, a = -k) ∨ ∃ k : ℕ, b = -k
  · have hvan : ∃ k : ℕ, ∀ n : ℕ, k < n → ordinaryHypergeometricCoefficient a b c n = 0 := by
      rcases hab with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k, fun n hn ↦ by
          have h0 := ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) hn
          simp [ordinaryHypergeometricCoefficient, hk, h0]⟩
      · exact ⟨k, fun n hn ↦ by
          have h0 := ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) hn
          simp [ordinaryHypergeometricCoefficient, hk, h0]⟩
    obtain ⟨k, hk⟩ := hvan
    refine summable_of_ne_finset_zero (s := range (k + 1)) fun n hn ↦ ?_
    rw [hk n (by rw [mem_range, not_lt] at hn; omega), abs_zero, zero_mul]
  push Not at hab
  have hsum := (Real.summable_nat_rpow.mpr (by linarith : a + b - c - e - 1 < -1)).mul_left
    |Real.Gamma c * Real.Gamma e / (Real.Gamma a * Real.Gamma b)|
  have hbig := (isEquivalent_ordinaryHypergeometricCoeff_mul_beta hab.1 hab.2 hc hd he).isBigO
    |>.norm_left.norm_right
  have hbig' : (fun n : ℕ ↦
      |ordinaryHypergeometricCoefficient a b c n| * ProbabilityTheory.beta (d + n) e)
      =O[atTop] fun n : ℕ ↦
        |Real.Gamma c * Real.Gamma e / (Real.Gamma a * Real.Gamma b)| *
          (n : ℝ) ^ (a + b - c - e - 1) := by
    refine hbig.congr (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (ProbabilityTheory.beta_pos (by positivity) he).le]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact summable_of_isBigO_nat hsum hbig'

private lemma beta_add_nat_eq_beta_mul_ascPochhammer_div {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (n : ℕ) :
    ProbabilityTheory.beta (d + n) e =
      ProbabilityTheory.beta d e *
        ((ascPochhammer ℝ n).eval d / (ascPochhammer ℝ n).eval (d + e)) := by
  have hde : 0 < d + e := add_pos hd he
  have hGd := (Real.Gamma_pos_of_pos hd).ne'
  have hGde := (Real.Gamma_pos_of_pos hde).ne'
  have hpde : (ascPochhammer ℝ n).eval (d + e) ≠ 0 := (ascPochhammer_pos n (d + e) hde).ne'
  have hGdn : Real.Gamma (d + n) = (ascPochhammer ℝ n).eval d * Real.Gamma d :=
    (div_eq_iff hGd).mp (Real.Gamma_add_nat_div_Gamma_eq (n := n) d
      fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hGden : Real.Gamma (d + e + n) = (ascPochhammer ℝ n).eval (d + e) * Real.Gamma (d + e) :=
    (div_eq_iff hGde).mp (Real.Gamma_add_nat_div_Gamma_eq (n := n) (d + e)
      fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hdne : d + (n : ℝ) + e = d + e + n := by ring
  simp only [ProbabilityTheory.beta]
  rw [hdne, hGdn, hGden]
  field_simp [hGd, hGde, hpde]

private lemma ordinaryHypergeometricCoeff_mul_beta_eq_generalizedCoeff
    (a b c : ℝ) {d e : ℝ} (hd : 0 < d) (he : 0 < e) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c n * ProbabilityTheory.beta (d + n) e =
      ProbabilityTheory.beta d e * Hypergeometric.generalizedCoeff ![a, b, d] ![c, d + e] 1 n := by
  rw [beta_add_nat_eq_beta_mul_ascPochhammer_div hd he n, ordinaryHypergeometricCoefficient,
    Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, div_eq_mul_inv, mul_inv]
  ring

private lemma integrableOn_beta_ordinaryHypergeometric_term (a b c : ℝ) {d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (n : ℕ) :
    IntegrableOn
      (fun u : ℝ ↦
        u ^ (d - 1) * (1 - u) ^ (e - 1) * (ordinaryHypergeometricCoefficient a b c n * u ^ n))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hIoo : IntegrableOn (fun u : ℝ ↦ u ^ (d + n - 1) * (1 - u) ^ (e - 1))
      (Set.Ioo (0 : ℝ) 1) volume :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, he⟩
  refine MeasureTheory.IntegrableOn.congr_fun
    (hIoo.const_mul (ordinaryHypergeometricCoefficient a b c n)) ?_ measurableSet_Ioo
  intro u hu
  dsimp only
  have hexp : d + (n : ℝ) - 1 = d - 1 + n := by ring
  rw [← Real.rpow_natCast u n, hexp, Real.rpow_add hu.1]
  ring

private lemma integral_Ioo_beta_ordinaryHypergeometric_term (a b c : ℝ) {d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (n : ℕ) :
    ∫ u in Set.Ioo (0 : ℝ) 1,
        u ^ (d - 1) * (1 - u) ^ (e - 1) * (ordinaryHypergeometricCoefficient a b c n * u ^ n) =
      ordinaryHypergeometricCoefficient a b c n * ProbabilityTheory.beta (d + n) e := by
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1,
      u ^ (d - 1) * (1 - u) ^ (e - 1) * (ordinaryHypergeometricCoefficient a b c n * u ^ n) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        ordinaryHypergeometricCoefficient a b c n * (u ^ (d + n - 1) * (1 - u) ^ (e - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hexp : d + (n : ℝ) - 1 = d - 1 + n := by ring
    rw [← Real.rpow_natCast u n, hexp, Real.rpow_add hu.1]
    ring
  rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity : 0 < d + n) he]

private lemma integral_Ioo_norm_beta_ordinaryHypergeometric_term (a b c : ℝ) {d e : ℝ}
    (hd : 0 < d) (he : 0 < e) (n : ℕ) :
    ∫ u in Set.Ioo (0 : ℝ) 1,
        ‖u ^ (d - 1) * (1 - u) ^ (e - 1) *
          (ordinaryHypergeometricCoefficient a b c n * u ^ n)‖ =
      |ordinaryHypergeometricCoefficient a b c n| * ProbabilityTheory.beta (d + n) e := by
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1,
      ‖u ^ (d - 1) * (1 - u) ^ (e - 1) * (ordinaryHypergeometricCoefficient a b c n * u ^ n)‖ =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        |ordinaryHypergeometricCoefficient a b c n| * (u ^ (d + n - 1) * (1 - u) ^ (e - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 ≤ u ^ (d - 1) := Real.rpow_nonneg hu.1.le _
    have h1u0 : 0 ≤ (1 - u) ^ (e - 1) := Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _
    have hun0 : 0 ≤ u ^ n := pow_nonneg hu.1.le n
    have hexp : d + (n : ℝ) - 1 = d - 1 + n := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg h1u0,
      abs_of_nonneg hun0, ← Real.rpow_natCast u n, hexp, Real.rpow_add hu.1]
    ring
  rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity : 0 < d + n) he]

/-- **Interval integrability of the Euler–Beta `₂F₁` kernel** on `[0, 1]` (DLMF 16.5.2):
for `0 < d`, `0 < e`, `∀ n : ℕ, c + n ≠ 0`, and `0 < c + e - a - b`, the function
`u ↦ u ^ (d - 1) * (1 - u) ^ (e - 1) * ₂F₁(a, b; c; u)` is interval integrable on `0..1`. -/
theorem intervalIntegrable_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric
    {a b c d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (hc : ∀ n : ℕ, c + n ≠ 0) (hceab : 0 < c + e - a - b) :
    IntervalIntegrable
      (fun u : ℝ ↦ u ^ (d - 1) * (1 - u) ^ (e - 1) * ordinaryHypergeometric a b c u)
      volume 0 1 := by
  let g : ℝ → ℝ := fun u ↦ u ^ (d - 1) * (1 - u) ^ (e - 1) * ordinaryHypergeometric a b c u
  let f : ℕ → ℝ → ℝ := fun n u ↦
    u ^ (d - 1) * (1 - u) ^ (e - 1) * (ordinaryHypergeometricCoefficient a b c n * u ^ n)
  have hg_cont : ContinuousOn g (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.mul ?_ ?_
      · intro u hu
        exact (Real.continuousAt_rpow_const u (d - 1) (Or.inl hu.1.ne')).continuousWithinAt
      · intro u hu
        exact ((continuousAt_const.sub continuousAt_id).rpow_const
          (Or.inl (sub_pos.mpr hu.2).ne')).continuousWithinAt
    · refine (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c).continuousOn.mono ?_
      intro u hu
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hu.1]
      exact hu.2
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hg_cont.aestronglyMeasurable measurableSet_Ioo
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖f n u‖) := by
    refine (summable_abs_ordinaryHypergeometricCoeff_mul_beta hd he hc hceab).congr fun n ↦ ?_
    exact (integral_Ioo_norm_beta_ordinaryHypergeometric_term a b c hd he n).symm
  have hfin_int : HasFiniteIntegral g (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [HasFiniteIntegral]
    have h_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        ‖g u‖ₑ ≤ ∑' n : ℕ, ‖f n u‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu_norm : ‖u‖ < 1 := by
        rw [Real.norm_eq_abs, abs_of_pos hu.1]; exact hu.2
      have hts : g u = ∑' n : ℕ, f n u := by
        dsimp only [g, f]
        rw [← (hasSum_ordinaryHypergeometric a b c hu_norm).tsum_eq, tsum_mul_left]
      rw [hts]
      exact eNorm_tsum_le_tsum_eNorm
    have hf_meas : ∀ n : ℕ,
        AEMeasurable (fun u ↦ ‖f n u‖ₑ) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      fun n ↦ (integrableOn_beta_ordinaryHypergeometric_term a b c hd he n).1.eNorm
    have h_enorm : (∑' n : ℕ, ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖f n u‖ₑ) < ⊤ := by
      have h_eq : (fun n : ℕ ↦ ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖f n u‖ₑ) =
          fun n : ℕ ↦ ENNReal.ofReal (∫ u in Set.Ioo (0 : ℝ) 1, ‖f n u‖) := by
        ext n
        exact (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm
          (integrableOn_beta_ordinaryHypergeometric_term a b c hd he n)).symm
      rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hsum_norm]
      exact ENNReal.ofReal_lt_top
    exact (lintegral_mono_ae h_ae).trans_lt (by rwa [lintegral_tsum hf_meas])
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr ⟨hg_meas, hfin_int⟩

/-- **Euler–Beta integral transform of `₂F₁` into `₃F₂(1)`** (DLMF 16.5.2):
for `0 < d`, `0 < e`, `∀ n : ℕ, c + n ≠ 0`, and `0 < c + e - a - b`,
`∫ u in 0..1, u ^ (d - 1) * (1 - u) ^ (e - 1) * ₂F₁(a, b; c; u) =`
`ProbabilityTheory.beta d e * Hypergeometric.generalized ![a, b, d] ![c, d + e] 1`. -/
theorem integral_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric
    {a b c d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (hc : ∀ n : ℕ, c + n ≠ 0) (hceab : 0 < c + e - a - b) :
    ∫ u in (0 : ℝ)..1,
        u ^ (d - 1) * (1 - u) ^ (e - 1) * ordinaryHypergeometric a b c u =
      ProbabilityTheory.beta d e * Hypergeometric.generalized ![a, b, d] ![c, d + e] (1 : ℝ) := by
  let f : ℕ → ℝ → ℝ := fun n u ↦
    u ^ (d - 1) * (1 - u) ^ (e - 1) * (ordinaryHypergeometricCoefficient a b c n * u ^ n)
  have hf_int : ∀ n : ℕ, Integrable (f n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    integrableOn_beta_ordinaryHypergeometric_term a b c hd he
  have hf_sum : Summable (fun n : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖f n u‖) := by
    refine (summable_abs_ordinaryHypergeometricCoeff_mul_beta hd he hc hceab).congr fun n ↦ ?_
    exact (integral_Ioo_norm_beta_ordinaryHypergeometric_term a b c hd he n).symm
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hf_int hf_sum
  have hlhs : ∫ u in (0 : ℝ)..1,
      u ^ (d - 1) * (1 - u) ^ (e - 1) * ordinaryHypergeometric a b c u =
      ∫ u in Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, f n u := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_norm : ‖u‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hu.1]; exact hu.2
    dsimp only [f]
    rw [← (hasSum_ordinaryHypergeometric a b c hu_norm).tsum_eq, tsum_mul_left]
  rw [hlhs, ← htsum, Hypergeometric.generalized_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [integral_Ioo_beta_ordinaryHypergeometric_term a b c hd he n,
    ordinaryHypergeometricCoeff_mul_beta_eq_generalizedCoeff a b c hd he n]

end Real

namespace Hypergeometric

private lemma generalizedCoeff_three_two_one_two_eq {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) (k : ℕ) :
    generalizedCoeff ![a + 1, 1, b + 1] ![2, c + 1] (1 : ℝ) k =
      (c / (a * b)) * ordinaryHypergeometricCoefficient a b c (k + 1) := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hck1 : (ascPochhammer ℝ k).eval (c + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
    exact hc (j + 1) (by push_cast; linear_combination hj)
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1f : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have h2_eq : (ascPochhammer ℝ k).eval (2 : ℝ) = ((k + 1)! : ℝ) := by
    have h1 := eval_ascPochhammer_succ_left k (1 : ℝ)
    have h12 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [ascPochhammer_eval_one, one_mul, h12] at h1
    exact h1.symm
  rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one, ordinaryHypergeometricCoefficient,
    eval_ascPochhammer_succ_left]
  rw [h2_eq]
  field_simp [ha, hb, hc0, hck1, hkf, hk1f]

/-- **`HasSum` form of the `₃F₂(a + 1, 1, b + 1; 2, c + 1; 1)` evaluation**:
for `a ≠ 0`, `b ≠ 0`, `∀ n : ℕ, c + n ≠ 0`, and `0 < c - a - b`, the unit-argument `₃F₂` series
sums to `(c / (a * b)) * (Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b)) - 1)`. -/
theorem hasSum_generalized_three_two_one_two {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b) :
    HasSum (generalizedCoeff ![a + 1, 1, b + 1] ![2, c + 1] (1 : ℝ))
      ((c / (a * b)) *
        (Real.Gamma c * Real.Gamma (c - a - b) /
          (Real.Gamma (c - a) * Real.Gamma (c - b)) - 1)) := by
  have hgauss := Real.hasSum_ordinaryHypergeometricCoefficient hc hcab
  rw [← hasSum_nat_add_iff' 1, range_one, sum_singleton] at hgauss
  have h0 : ordinaryHypergeometricCoefficient a b c 0 = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  rw [h0] at hgauss
  exact (hgauss.mul_left (c / (a * b))).congr_fun fun k ↦
    generalizedCoeff_three_two_one_two_eq ha hb hc k

/-- **Closed-form evaluation of `₃F₂(a + 1, 1, b + 1; 2, c + 1; 1)`**:
for `a ≠ 0`, `b ≠ 0`, `∀ n : ℕ, c + n ≠ 0`, and `0 < c - a - b`,
`₃F₂(a + 1, 1, b + 1; 2, c + 1; 1) =`
`(c / (a * b)) * (Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b)) - 1)`. -/
theorem generalized_three_two_one_two_eq {a b c : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b) :
    generalized ![a + 1, 1, b + 1] ![2, c + 1] (1 : ℝ) =
      (c / (a * b)) *
        (Real.Gamma c * Real.Gamma (c - a - b) /
          (Real.Gamma (c - a) * Real.Gamma (c - b)) - 1) := by
  rw [generalized_def]
  exact (hasSum_generalized_three_two_one_two ha hb hc hcab).tsum_eq

end Hypergeometric

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

namespace TauCeti

/-- Non-vacuity witness for `TauCeti.regularizedIncompleteBeta_eq_mul_ordinaryHypergeometric`:
at `a = 1`, `b = 2`, `x = 1 / 2`, both `I_{1/2}(1, 2)` and its hypergeometric representation
equal `3 / 4` (giving `₂F₁(3, 1; 2; 1 / 2) = 3`). -/
theorem regularizedIncompleteBeta_one_two_half_witness :
    regularizedIncompleteBeta 1 2 (1 / 2) = 3 / 4 ∧
      ((1 / 2 : ℝ) ^ (1 : ℝ) * (1 - 1 / 2) ^ (2 : ℝ) /
          ((1 : ℝ) * ProbabilityTheory.beta 1 2)) *
        ordinaryHypergeometric ((1 : ℝ) + 2) 1 (1 + 1) (1 / 2) = 3 / 4 := by
  have hval : regularizedIncompleteBeta 1 2 (1 / 2) = 3 / 4 := by
    rw [regularizedIncompleteBeta_one_left (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hhg := regularizedIncompleteBeta_eq_mul_ordinaryHypergeometric (a := 1) (b := 2)
    (x := 1 / 2) one_pos (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hval, hhg.symm.trans hval⟩

end TauCeti

namespace Real

/-- Concrete evaluation witness for
`Real.integral_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric`:
at `(a, b, c, d, e) = (1, 2, 4, 1, 1)`, the Euler–Beta integral reduces via `₃F₂` cancellation
and Gauss summation to `3 / 2`. -/
theorem integral_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric_witness :
    ∫ u in (0 : ℝ)..1,
        u ^ ((1 : ℝ) - 1) * (1 - u) ^ ((1 : ℝ) - 1) * ordinaryHypergeometric (1 : ℝ) 2 4 u =
      3 / 2 := by
  rw [integral_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric (a := 1) (b := 2) (c := 4)
    (d := 1) (e := 1) one_pos one_pos (fun n ↦ by positivity) (by norm_num)]
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [ProbabilityTheory.beta_one_right zero_le_one, div_one, one_mul, h2,
    Hypergeometric.generalized_three_two_perm_upper₀₁,
    Hypergeometric.generalized_three_two_perm_lower,
    Hypergeometric.generalized_three_two_cancel_left_eq_ordinaryHypergeometric_of_pos
      (c := 2) 1 1 4 1 (by norm_num),
    ordinaryHypergeometric_eq_tsum]
  have h1 : ∀ n : ℕ, ((n !⁻¹ : ℝ) * (ascPochhammer ℝ n).eval 1 * (ascPochhammer ℝ n).eval 1 *
      ((ascPochhammer ℝ n).eval 4)⁻¹) • (1 : ℝ) ^ n =
      ordinaryHypergeometricCoefficient 1 1 4 n := fun n ↦ by
    simp only [ordinaryHypergeometricCoefficient, smul_eq_mul, one_pow, mul_one]
  simp_rw [h1]
  have h42 : (4 : ℝ) - 1 - 1 = ((1 : ℕ) : ℝ) + 1 := by norm_num
  have h41 : (4 : ℝ) - 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
  have h40 : (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 := by norm_num
  rw [tsum_ordinaryHypergeometricCoefficient (fun n ↦ by positivity) (by norm_num),
    h42, h41, h40,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  norm_num

/-- Boundary sharpness counterexample for
`Real.intervalIntegrable_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric`:
at `(a, b, c, d, e) = (1, 1, 1, 1, 1)`, where `0 < d`, `0 < e`, `∀ n, 1 + n ≠ 0`, and
`c + e - a - b = 0`, the integrand `₂F₁(1, 1; 1; u) = (1 - u)⁻¹` fails to be interval integrable
on `[0, 1]` and the `₃F₂(1)` series `generalizedCoeff ![1, 1, 1] ![1, 2] 1` diverges. -/
theorem not_intervalIntegrable_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric_zero :
    ¬ IntervalIntegrable
        (fun u : ℝ ↦ u ^ ((1 : ℝ) - 1) * (1 - u) ^ ((1 : ℝ) - 1) *
          ordinaryHypergeometric (1 : ℝ) 1 1 u)
        volume 0 1 ∧
      ¬ Summable (Hypergeometric.generalizedCoeff ![(1 : ℝ), 1, 1] ![1, 2] (1 : ℝ)) := by
  constructor
  · intro hInt
    have hIoo : IntegrableOn
        (fun u : ℝ ↦ u ^ ((1 : ℝ) - 1) * (1 - u) ^ ((1 : ℝ) - 1) *
          ordinaryHypergeometric (1 : ℝ) 1 1 u)
        (Set.Ioo (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hInt
    have hInv1 : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume := by
      refine hIoo.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
      have hu_norm : ‖u‖ < 1 := by
        rw [Real.norm_eq_abs, abs_of_pos hu.1]; exact hu.2
      have hgeom : ordinaryHypergeometric (1 : ℝ) 1 1 u = (1 - u)⁻¹ := by
        rw [← (hasSum_ordinaryHypergeometric (1 : ℝ) 1 1 hu_norm).tsum_eq]
        have hterm : ∀ n : ℕ, ordinaryHypergeometricCoefficient (1 : ℝ) 1 1 n * u ^ n = u ^ n :=
          fun n ↦ by
            have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
            simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
            field_simp [hn_ne]
        simp_rw [hterm]
        exact tsum_geometric_of_lt_one hu.1.le hu.2
      dsimp only
      simp only [sub_self, Real.rpow_zero, one_mul, hgeom, Real.rpow_neg_one]
    have hII : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-1 : ℝ)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hInv1
    have hII0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-1 : ℝ)) volume 0 1 := by
      simpa using (hII.comp_sub_left 1).symm
    have hIoo0 : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hII0
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hIoo0
    linarith
  · intro hsum
    have hcoeff : ∀ k : ℕ,
        Hypergeometric.generalizedCoeff ![(1 : ℝ), 1, 1] ![1, 2] (1 : ℝ) k = ((k : ℝ) + 1)⁻¹ := by
      intro k
      have h2 : (ascPochhammer ℝ k).eval (2 : ℝ) = ((k + 1)! : ℝ) := by
        have h1 := eval_ascPochhammer_succ_left k (1 : ℝ)
        have h12 : (1 : ℝ) + 1 = 2 := by norm_num
        rw [ascPochhammer_eval_one, one_mul, h12] at h1
        exact h1.symm
      have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one]
      rw [h2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hk_ne, hk1_ne]
    have hsum' : Summable (fun k : ℕ ↦
        Hypergeometric.generalizedCoeff ![(1 : ℝ), 1, 1] ![1, 2] (1 : ℝ) k) := hsum
    simp_rw [hcoeff] at hsum'
    have hharm : Summable (fun k : ℕ ↦ ((k : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mp (hsum'.congr fun k ↦ by push_cast; rfl)
    exact Real.not_summable_natCast_inv hharm

end Real

namespace Hypergeometric

/-- Concrete evaluation witness for `Hypergeometric.generalized_three_two_one_two_eq`:
at `(a, b, c) = (1, 1, 3)`, `₃F₂(2, 1, 2; 2, 4; 1) = 3`. -/
theorem generalized_three_two_one_two_eq_witness :
    generalized ![(1 : ℝ) + 1, 1, 1 + 1] ![2, 3 + 1] (1 : ℝ) = 3 := by
  rw [generalized_three_two_one_two_eq (a := 1) (b := 1) (c := 3)
    one_ne_zero one_ne_zero (fun n ↦ by positivity) (by norm_num)]
  have h3 : (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 := by norm_num
  have h1 : (3 : ℝ) - 1 - 1 = ((0 : ℕ) : ℝ) + 1 := by norm_num
  have h2 : (3 : ℝ) - 1 = ((1 : ℕ) : ℝ) + 1 := by norm_num
  rw [h1, h2, h3,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  norm_num

/-- Sharpness counterexample for `Hypergeometric.generalized_three_two_one_two_eq`:
at `(a, b, c) = (1, 1, 2)` (so `a ≠ 0`, `b ≠ 0`, `∀ n, 2 + n ≠ 0`, and `c - a - b = 0`),
the left-hand side diverges (taking value `0`) while the right-hand side evaluates to `-2`. -/
theorem generalized_three_two_one_two_ne_of_le :
    generalized ![(1 : ℝ) + 1, 1, 1 + 1] ![2, 2 + 1] (1 : ℝ) ≠
      ((2 : ℝ) / (1 * 1)) *
        (Real.Gamma 2 * Real.Gamma (2 - 1 - 1) /
          (Real.Gamma (2 - 1) * Real.Gamma (2 - 1)) - 1) := by
  have hcoeff : ∀ k : ℕ,
      generalizedCoeff ![(1 : ℝ) + 1, 1, 1 + 1] ![2, 2 + 1] (1 : ℝ) k =
        2 * ((k : ℝ) + 2)⁻¹ := by
    intro k
    have h2 : (ascPochhammer ℝ k).eval (2 : ℝ) = ((k + 1)! : ℝ) := by
      have h1 := eval_ascPochhammer_succ_left k (1 : ℝ)
      have h12 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [ascPochhammer_eval_one, one_mul, h12] at h1
      exact h1.symm
    have h3 : (ascPochhammer ℝ k).eval (3 : ℝ) = (((k + 2)! : ℝ) / 2) := by
      have h1 := eval_ascPochhammer_succ_left k (2 : ℝ)
      have h23 : (2 : ℝ) + 1 = 3 := by norm_num
      rw [h23] at h1
      have hsucc := ascPochhammer_succ_eval k (2 : ℝ)
      rw [h2] at hsucc
      have hk2_eq : ((k + 1)! : ℝ) * (2 + (k : ℝ)) = ((k + 2)! : ℝ) := by
        rw [Nat.factorial_succ (k + 1), Nat.cast_mul]
        push_cast
        ring
      rw [hk2_eq] at hsucc
      linarith
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1f : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have h12 : (1 : ℝ) + 1 = 2 := by norm_num
    have h23 : (2 : ℝ) + 1 = 3 := by norm_num
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one]
    rw [h12, h23, h2, h3, Nat.factorial_succ (k + 1), Nat.cast_mul, hcast]
    field_simp [hkf, hk1f, hk2]
  have hnot : ¬ Summable (generalizedCoeff ![(1 : ℝ) + 1, 1, 1 + 1] ![2, 2 + 1] (1 : ℝ)) := by
    intro hsum
    have hsum' : Summable (fun k : ℕ ↦
        generalizedCoeff ![(1 : ℝ) + 1, 1, 1 + 1] ![2, 2 + 1] (1 : ℝ) k) := hsum
    simp_rw [hcoeff] at hsum'
    have hinv : Summable (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) := by
      simpa using hsum'.mul_left (1 / 2 : ℝ)
    have hshift : Summable (fun k : ℕ ↦ ((k : ℝ))⁻¹) := by
      rw [← summable_nat_add_iff 2]
      exact hinv.congr fun k ↦ by push_cast; ring
    exact Real.not_summable_natCast_inv hshift
  have hlhs : generalized ![(1 : ℝ) + 1, 1, 1 + 1] ![2, 2 + 1] (1 : ℝ) = 0 := by
    rw [generalized_def]
    exact tsum_eq_zero_of_not_summable hnot
  have hrhs : ((2 : ℝ) / (1 * 1)) *
      (Real.Gamma 2 * Real.Gamma (2 - 1 - 1) /
        (Real.Gamma (2 - 1) * Real.Gamma (2 - 1)) - 1) = -2 := by
    have h0 : (2 : ℝ) - 1 - 1 = 0 := by norm_num
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    have h2 : (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 := by norm_num
    rw [h0, h1, h2, Real.Gamma_zero, Real.Gamma_one, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hlhs, hrhs]
  norm_num

end Hypergeometric

end
