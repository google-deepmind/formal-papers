module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter

/-!
# Wimp Chebyshev Expansions for Bessel Functions of the First Kind

Bilinear Jacobi–Anger series, Wimp's Chebyshev polynomial expansions of `Real.besselJ` on
`[-1, 1]` for even and odd nonnegative integer orders, uniform truncation remainder bounds, and
concrete non-vacuity and sharpness witnesses:

1. **Neumann factor and Wimp Chebyshev–Bessel coefficients**: `Real.wimpNeumannFactor`,
   `Real.wimpEvenCoeff`, and `Real.wimpOddCoeff`, together with evaluation lemmas at `0` and
   `ℓ + 1`, argument reflection `x ↦ -x`, and absolute-value bounds.
2. **Bilinear Jacobi–Anger series**: `Complex.hasSum_besselJ_bilinear_jacobiAnger`, obtained by
   multiplying `Complex.hasSum_jacobiAnger` at `α + θ` and `α - θ` and projecting onto the
   `n`-th Fourier mode over `[-π, π]`.
3. **Wimp Chebyshev expansions on `[-1, 1]`**: `Real.hasSum_wimpEvenCoeff_mul_chebyshevT` and
   `Real.hasSum_wimpOddCoeff_mul_chebyshevT` (and their `tsum` forms) for `y ∈ [-1, 1]`, together
   with `Real.abs_chebyshevT_eval_le_one`.
4. **Truncation remainder bounds**: `Real.summable_abs_besselJ_tail`,
   `Real.abs_besselJ_even_sub_sum_wimpEvenCoeff_le`, and
   `Real.abs_besselJ_odd_sub_sum_wimpOddCoeff_le`.
5. **Non-vacuity and domain-sharpness witnesses**: exact zero-argument identities, a strict
   positive truncation residual at `(m, L, x, y) = (0, 0, 2, 1)`, and failure of both
   `|T_2(2)| ≤ 1` and the `[-1, 1]` remainder bound at `y = 2 ∉ [-1, 1]`.

## Main declarations

* `Real.wimpNeumannFactor`, `Real.wimpNeumannFactor_def`, `Real.wimpNeumannFactor_zero`,
  `Real.wimpNeumannFactor_succ`, `Real.wimpNeumannFactor_pos`, `Real.wimpNeumannFactor_le_two`,
  `Real.wimpEvenCoeff`, `Real.wimpEvenCoeff_def`, `Real.wimpEvenCoeff_zero`,
  `Real.wimpEvenCoeff_succ`, `Real.wimpEvenCoeff_neg_arg`, `Real.abs_wimpEvenCoeff_le`,
  `Real.abs_wimpEvenCoeff_le_two`, `Real.wimpOddCoeff`, `Real.wimpOddCoeff_def`,
  `Real.wimpOddCoeff_zero`, `Real.wimpOddCoeff_succ`, `Real.wimpOddCoeff_neg_arg`,
  `Real.abs_wimpOddCoeff_le`, `Real.abs_wimpOddCoeff_le_two`.
* `Complex.hasSum_besselJ_bilinear_jacobiAnger`.
* `Real.chebyshevT_eval_eq_cos_arccos`, `Real.abs_chebyshevT_eval_le_one`,
  `Real.hasSum_wimpEvenCoeff_mul_chebyshevT`, `Real.tsum_wimpEvenCoeff_mul_chebyshevT`,
  `Real.hasSum_wimpOddCoeff_mul_chebyshevT`, `Real.tsum_wimpOddCoeff_mul_chebyshevT`.
* `Real.summable_abs_besselJ_tail`, `Real.abs_besselJ_even_sub_sum_wimpEvenCoeff_le`,
  `Real.abs_besselJ_odd_sub_sum_wimpOddCoeff_le`.
* `Real.wimpEvenCoeff_at_zero`, `Real.wimpOddCoeff_at_zero`,
  `Real.zero_lt_abs_besselJ_zero_two_sub_wimpEvenCoeff_zero`,
  `Real.one_lt_abs_chebyshevT_two_eval_two`,
  `Real.lt_abs_besselJ_zero_two_sub_sum_wimpEvenCoeff_two`.

## References

* Paul G. Beckman, Michael O’Neil, *A Nonuniform Fast Hankel Transform*, arXiv:2411.09583 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory Polynomial
open scoped Nat Topology Real

/-! ### Neumann factor and Wimp Chebyshev–Bessel coefficients -/

namespace Real

/-- Neumann factor `ε_ℓ`: equal to `1` for `ℓ = 0` and `2` for `ℓ ≥ 1`. -/
def wimpNeumannFactor (ℓ : ℕ) : ℝ := if ℓ = 0 then 1 else 2

/-- Unfolding formula for `Real.wimpNeumannFactor`. -/
theorem wimpNeumannFactor_def (ℓ : ℕ) :
    wimpNeumannFactor ℓ = if ℓ = 0 then 1 else 2 := by rfl

@[simp, grind =]
theorem wimpNeumannFactor_zero : wimpNeumannFactor 0 = 1 := by
  simp [wimpNeumannFactor_def]

@[simp, grind =]
theorem wimpNeumannFactor_succ (ℓ : ℕ) : wimpNeumannFactor (ℓ + 1) = 2 := by
  simp [wimpNeumannFactor_def]

/-- Positivity `0 < wimpNeumannFactor ℓ` for every `ℓ : ℕ`. -/
theorem wimpNeumannFactor_pos (ℓ : ℕ) : 0 < wimpNeumannFactor ℓ := by
  rw [wimpNeumannFactor_def]
  split_ifs <;> norm_num

/-- Upper bound `wimpNeumannFactor ℓ ≤ 2` for every `ℓ : ℕ`. -/
theorem wimpNeumannFactor_le_two (ℓ : ℕ) : wimpNeumannFactor ℓ ≤ 2 := by
  rw [wimpNeumannFactor_def]
  split_ifs <;> norm_num

private lemma abs_besselJ_int_sub_comm (a b : ℤ) (x : ℝ) :
    |besselJ ((a - b : ℤ) : ℝ) x| = |besselJ ((b - a : ℤ) : ℝ) x| := by
  rw [show a - b = -(b - a) by ring, besselJ_neg_int, abs_mul, abs_zpow, abs_neg,
    abs_one, one_zpow, one_mul]

/-- Wimp's even-order Chebyshev–Bessel coefficient
`ε_ℓ J_{m + ℓ}(x / 2) J_{m - ℓ}(x / 2)`. -/
def wimpEvenCoeff (m ℓ : ℕ) (x : ℝ) : ℝ :=
  wimpNeumannFactor ℓ * besselJ ((m + ℓ : ℕ) : ℝ) (x / 2) *
    besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (x / 2)

/-- Unfolding formula for `Real.wimpEvenCoeff`. -/
theorem wimpEvenCoeff_def (m ℓ : ℕ) (x : ℝ) :
    wimpEvenCoeff m ℓ x = wimpNeumannFactor ℓ * besselJ ((m + ℓ : ℕ) : ℝ) (x / 2) *
      besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (x / 2) := by rfl

@[simp, grind =]
theorem wimpEvenCoeff_zero (m : ℕ) (x : ℝ) :
    wimpEvenCoeff m 0 x = besselJ (m : ℝ) (x / 2) ^ 2 := by
  simp [wimpEvenCoeff_def, sq]

@[simp, grind =]
theorem wimpEvenCoeff_succ (m ℓ : ℕ) (x : ℝ) :
    wimpEvenCoeff m (ℓ + 1) x =
      2 * besselJ ((m : ℝ) + (ℓ : ℝ) + 1) (x / 2) *
        besselJ (((m : ℤ) - ((ℓ : ℤ) + 1) : ℤ) : ℝ) (x / 2) := by
  simp only [wimpEvenCoeff_def, wimpNeumannFactor_succ, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- Even symmetry `wimpEvenCoeff m ℓ (-x) = wimpEvenCoeff m ℓ x`. -/
theorem wimpEvenCoeff_neg_arg (m ℓ : ℕ) (x : ℝ) :
    wimpEvenCoeff m ℓ (-x) = wimpEvenCoeff m ℓ x := by
  simp only [wimpEvenCoeff_def, neg_div]
  have h1 : besselJ ((m + ℓ : ℕ) : ℝ) (-(x / 2)) =
      (-1 : ℝ) ^ ((m + ℓ : ℕ) : ℤ) * besselJ ((m + ℓ : ℕ) : ℝ) (x / 2) := by
    simpa only [Int.cast_natCast] using besselJ_int_neg ((m + ℓ : ℕ) : ℤ) (x / 2)
  have h2 : besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (-(x / 2)) =
      (-1 : ℝ) ^ ((m : ℤ) - (ℓ : ℤ)) * besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (x / 2) :=
    besselJ_int_neg ((m : ℤ) - (ℓ : ℤ)) (x / 2)
  rw [h1, h2]
  have hs : (-1 : ℝ) ^ ((m + ℓ : ℕ) : ℤ) * (-1 : ℝ) ^ ((m : ℤ) - (ℓ : ℤ)) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      show ((m + ℓ : ℕ) : ℤ) + ((m : ℤ) - (ℓ : ℤ)) = 2 * (m : ℤ) by push_cast; ring,
      zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  linear_combination wimpNeumannFactor ℓ * besselJ ((m + ℓ : ℕ) : ℝ) (x / 2) *
    besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (x / 2) * hs

/-- Absolute-value bound on `Real.wimpEvenCoeff`. -/
theorem abs_wimpEvenCoeff_le (m ℓ : ℕ) (x : ℝ) :
    |wimpEvenCoeff m ℓ x| ≤
      2 * |besselJ ((m + ℓ : ℕ) : ℝ) (x / 2)| *
        |besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (x / 2)| := by
  rw [wimpEvenCoeff_def, abs_mul, abs_mul, abs_of_pos (wimpNeumannFactor_pos ℓ)]
  gcongr
  exact wimpNeumannFactor_le_two ℓ

/-- Uniform bound `|wimpEvenCoeff m ℓ x| ≤ 2`. -/
theorem abs_wimpEvenCoeff_le_two (m ℓ : ℕ) (x : ℝ) : |wimpEvenCoeff m ℓ x| ≤ 2 := by
  refine (abs_wimpEvenCoeff_le m ℓ x).trans ?_
  have h1 : |besselJ ((m + ℓ : ℕ) : ℝ) (x / 2)| ≤ 1 := by
    simpa only [Int.cast_natCast] using abs_besselJ_int_le_one ((m + ℓ : ℕ) : ℤ) (x / 2)
  have h2 : |besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (x / 2)| ≤ 1 :=
    abs_besselJ_int_le_one ((m : ℤ) - (ℓ : ℤ)) (x / 2)
  calc 2 * |besselJ ((m + ℓ : ℕ) : ℝ) (x / 2)| *
        |besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (x / 2)|
      ≤ 2 * 1 * 1 := by gcongr
    _ = 2 := by norm_num

/-- Wimp's odd-order Chebyshev–Bessel coefficient
`2 J_{m + ℓ + 1}(x / 2) J_{m - ℓ}(x / 2)`. -/
def wimpOddCoeff (m ℓ : ℕ) (x : ℝ) : ℝ :=
  2 * besselJ ((m + ℓ + 1 : ℕ) : ℝ) (x / 2) *
    besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (x / 2)

/-- Unfolding formula for `Real.wimpOddCoeff`. -/
theorem wimpOddCoeff_def (m ℓ : ℕ) (x : ℝ) :
    wimpOddCoeff m ℓ x = 2 * besselJ ((m + ℓ + 1 : ℕ) : ℝ) (x / 2) *
      besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (x / 2) := by rfl

@[simp, grind =]
theorem wimpOddCoeff_zero (m : ℕ) (x : ℝ) :
    wimpOddCoeff m 0 x =
      2 * besselJ ((m : ℝ) + 1) (x / 2) * besselJ (m : ℝ) (x / 2) := by
  simp [wimpOddCoeff_def]

@[simp, grind =]
theorem wimpOddCoeff_succ (m ℓ : ℕ) (x : ℝ) :
    wimpOddCoeff m (ℓ + 1) x =
      2 * besselJ ((m : ℝ) + (ℓ : ℝ) + 2) (x / 2) *
        besselJ (((m : ℤ) - ((ℓ : ℤ) + 1) : ℤ) : ℝ) (x / 2) := by
  simp only [wimpOddCoeff_def, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- Odd symmetry `wimpOddCoeff m ℓ (-x) = -wimpOddCoeff m ℓ x`. -/
theorem wimpOddCoeff_neg_arg (m ℓ : ℕ) (x : ℝ) :
    wimpOddCoeff m ℓ (-x) = -wimpOddCoeff m ℓ x := by
  simp only [wimpOddCoeff_def, neg_div]
  have h1 : besselJ ((m + ℓ + 1 : ℕ) : ℝ) (-(x / 2)) =
      (-1 : ℝ) ^ ((m + ℓ + 1 : ℕ) : ℤ) * besselJ ((m + ℓ + 1 : ℕ) : ℝ) (x / 2) := by
    simpa only [Int.cast_natCast] using besselJ_int_neg ((m + ℓ + 1 : ℕ) : ℤ) (x / 2)
  have h2 : besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (-(x / 2)) =
      (-1 : ℝ) ^ ((m : ℤ) - (ℓ : ℤ)) * besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (x / 2) :=
    besselJ_int_neg ((m : ℤ) - (ℓ : ℤ)) (x / 2)
  rw [h1, h2]
  have hs : (-1 : ℝ) ^ ((m + ℓ + 1 : ℕ) : ℤ) * (-1 : ℝ) ^ ((m : ℤ) - (ℓ : ℤ)) = -1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      show ((m + ℓ + 1 : ℕ) : ℤ) + ((m : ℤ) - (ℓ : ℤ)) = 2 * (m : ℤ) + 1 by push_cast; ring,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one, one_mul]
  linear_combination 2 * besselJ ((m + ℓ + 1 : ℕ) : ℝ) (x / 2) *
    besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (x / 2) * hs

/-- Absolute-value bound on `Real.wimpOddCoeff`. -/
theorem abs_wimpOddCoeff_le (m ℓ : ℕ) (x : ℝ) :
    |wimpOddCoeff m ℓ x| ≤
      2 * |besselJ ((m + ℓ + 1 : ℕ) : ℝ) (x / 2)| *
        |besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (x / 2)| := by
  rw [wimpOddCoeff_def, abs_mul, abs_mul, abs_of_pos two_pos]

/-- Uniform bound `|wimpOddCoeff m ℓ x| ≤ 2`. -/
theorem abs_wimpOddCoeff_le_two (m ℓ : ℕ) (x : ℝ) : |wimpOddCoeff m ℓ x| ≤ 2 := by
  refine (abs_wimpOddCoeff_le m ℓ x).trans ?_
  have h1 : |besselJ ((m + ℓ + 1 : ℕ) : ℝ) (x / 2)| ≤ 1 := by
    simpa only [Int.cast_natCast] using abs_besselJ_int_le_one ((m + ℓ + 1 : ℕ) : ℤ) (x / 2)
  have h2 : |besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (x / 2)| ≤ 1 :=
    abs_besselJ_int_le_one ((m : ℤ) - (ℓ : ℤ)) (x / 2)
  calc 2 * |besselJ ((m + ℓ + 1 : ℕ) : ℝ) (x / 2)| *
        |besselJ (((m : ℤ) - (ℓ : ℤ) : ℤ) : ℝ) (x / 2)|
      ≤ 2 * 1 * 1 := by gcongr
    _ = 2 := by norm_num

/-! ### Absolute summability and bilinear Jacobi–Anger expansion -/

private lemma summable_abs_besselJ_intCast (x : ℝ) :
    Summable (fun k : ℤ ↦ |besselJ (k : ℝ) x|) := by
  have hnat : Summable (fun m : ℕ ↦ |besselJ (m : ℝ) x|) := by
    rcases eq_or_ne x 0 with rfl | hx
    · refine (hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun m ↦ ?_
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [besselJ_zero]
      · simp [besselJ_zero, hm.ne']
    · have hxp : 0 < |x| := abs_pos.mpr hx
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
        (summable_pow_div_factorial (|x| / 2))
      have habs : |besselJ (m : ℝ) x| = |besselJ (m : ℝ) (|x|)| := by
        rcases le_total 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0]
        · have hneg : x = -(|x|) := by rw [abs_of_nonpos hx0, neg_neg]
          conv_lhs => rw [hneg]
          simpa only [Int.cast_natCast, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
            one_mul] using congrArg abs (besselJ_int_neg (m : ℤ) (|x|))
      have hgam := abs_besselJ_le_div_Gamma (ν := (m : ℝ))
        (by linarith [m.cast_nonneg (α := ℝ)]) hxp
      rw [show (m : ℝ) + 1 = ((m : ℕ) : ℝ) + 1 from rfl, Gamma_nat_eq_factorial,
        rpow_natCast] at hgam
      exact habs ▸ hgam
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa only [Int.cast_natCast] using hnat, hnat.congr fun m ↦ ?_⟩
  rw [besselJ_neg_int, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, Int.cast_natCast]

end Real

namespace Complex

/-- **Bilinear Jacobi–Anger expansion**: for every `n : ℤ` and `x, θ : ℝ`,
`∑_{p ∈ ℤ} J_p(x / 2) J_{n - p}(x / 2) exp(i (2 p - n) θ) = J_n(x cos θ)`. -/
theorem hasSum_besselJ_bilinear_jacobiAnger (n : ℤ) (x θ : ℝ) :
    HasSum
      (fun p : ℤ ↦
        (Real.besselJ (p : ℝ) (x / 2) : ℂ) *
          (Real.besselJ ((n - p : ℤ) : ℝ) (x / 2) : ℂ) *
          exp (I * ((2 * p - n : ℤ) : ℂ) * θ))
      (Real.besselJ (n : ℝ) (x * Real.cos θ) : ℂ) := by
  have hsn : Summable (fun k : ℤ ↦ |Real.besselJ (k : ℝ) (x / 2)|) :=
    Real.summable_abs_besselJ_intCast (x / 2)
  have hsn2 : Summable (fun pq : ℤ × ℤ ↦
      |Real.besselJ (pq.1 : ℝ) (x / 2)| * |Real.besselJ (pq.2 : ℝ) (x / 2)|) :=
    Summable.mul_of_nonneg hsn hsn (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  let F : ℤ × ℤ → ℝ → ℂ := fun pq α ↦
    (Real.besselJ (pq.1 : ℝ) (x / 2) : ℂ) * (Real.besselJ (pq.2 : ℝ) (x / 2) : ℂ) *
      exp (I * ((pq.1 + pq.2 - n : ℤ) : ℂ) * α + I * ((pq.1 - pq.2 : ℤ) : ℂ) * θ)
  have hdom : HasSum (fun pq : ℤ × ℤ ↦ ∫ α in (-Real.pi)..Real.pi, F pq α)
      (∫ α in (-Real.pi)..Real.pi,
        exp (I * (((x * Real.cos θ : ℝ) : ℂ) * Real.sin α - n * α))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun pq _ ↦ |Real.besselJ (pq.1 : ℝ) (x / 2)| * |Real.besselJ (pq.2 : ℝ) (x / 2)|)
      (fun pq ↦ by fun_prop) (fun pq ↦ ae_of_all _ fun α _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hsn2) intervalIntegrable_const (ae_of_all _ fun α _ ↦ ?_)
    · have hexp_arg : I * ((pq.1 + pq.2 - n : ℤ) : ℂ) * α +
          I * ((pq.1 - pq.2 : ℤ) : ℂ) * θ =
          ((((pq.1 + pq.2 - n : ℤ) : ℝ) * α +
            ((pq.1 - pq.2 : ℤ) : ℝ) * θ : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [norm_mul, norm_mul, hexp_arg, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    · have h1 := hasSum_jacobiAnger ((x / 2 : ℝ) : ℂ) (α + θ)
      have h2 := hasSum_jacobiAnger ((x / 2 : ℝ) : ℂ) (α - θ)
      have hnorm1 : Summable fun p : ℤ ↦
          ‖besselJ (p : ℂ) ((x / 2 : ℝ) : ℂ) * exp (I * p * ((α + θ : ℝ) : ℂ))‖ :=
        hsn.congr fun p ↦ by
          rw [← Real.ofReal_besselJ_intCast, norm_mul,
            show I * (p : ℂ) * ((α + θ : ℝ) : ℂ) = (((p : ℝ) * (α + θ) : ℝ) : ℂ) * I by
              push_cast; ring,
            norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
      have hnorm2 : Summable fun q : ℤ ↦
          ‖besselJ (q : ℂ) ((x / 2 : ℝ) : ℂ) * exp (I * q * ((α - θ : ℝ) : ℂ))‖ :=
        hsn.congr fun q ↦ by
          rw [← Real.ofReal_besselJ_intCast, norm_mul,
            show I * (q : ℂ) * ((α - θ : ℝ) : ℂ) = (((q : ℝ) * (α - θ) : ℝ) : ℂ) * I by
              push_cast; ring,
            norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
      have hmul := (h1.mul h2 (summable_mul_of_summable_norm hnorm1 hnorm2)).mul_right
        (exp (-I * (n : ℂ) * α))
      convert hmul using 1
      · ext ⟨p, q⟩
        dsimp only [F]
        rw [Real.ofReal_besselJ_intCast, Real.ofReal_besselJ_intCast]
        have hexp : exp (I * p * ((α + θ : ℝ) : ℂ)) * exp (I * q * ((α - θ : ℝ) : ℂ)) *
            exp (-I * (n : ℂ) * α) =
            exp (I * ((p + q - n : ℤ) : ℂ) * α + I * ((p - q : ℤ) : ℂ) * θ) := by
          rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
        rw [← hexp]; ring
      · rw [← exp_add, ← exp_add]; congr 1
        have hsin : (Real.sin (α + θ) : ℂ) + (Real.sin (α - θ) : ℂ) =
            2 * (Real.sin α : ℂ) * (Real.cos θ : ℂ) := by
          rw [← ofReal_add, Real.sin_add, Real.sin_sub]
          push_cast; ring
        have hlin : I * ((x / 2 : ℝ) : ℂ) * (Real.sin (α + θ) : ℂ) +
            I * ((x / 2 : ℝ) : ℂ) * (Real.sin (α - θ) : ℂ) + -I * (n : ℂ) * (α : ℂ) =
            I * ((x / 2 : ℝ) : ℂ) * ((Real.sin (α + θ) : ℂ) + (Real.sin (α - θ) : ℂ)) -
              I * (n : ℂ) * (α : ℂ) := by ring
        rw [hlin, hsin]
        push_cast; ring
  have hint_eval (pq : ℤ × ℤ) : (∫ α in (-Real.pi)..Real.pi, F pq α) =
      if pq.1 + pq.2 - n = 0 then
        2 * (Real.pi : ℂ) *
          ((Real.besselJ (pq.1 : ℝ) (x / 2) : ℂ) * (Real.besselJ (pq.2 : ℝ) (x / 2) : ℂ) *
            exp (I * ((pq.1 - pq.2 : ℤ) : ℂ) * θ))
      else 0 := by
    have hsplit : (fun α : ℝ ↦ F pq α) = fun α : ℝ ↦
        ((Real.besselJ (pq.1 : ℝ) (x / 2) : ℂ) * (Real.besselJ (pq.2 : ℝ) (x / 2) : ℂ) *
          exp (I * ((pq.1 - pq.2 : ℤ) : ℂ) * θ)) *
          exp (((pq.1 + pq.2 - n : ℤ) : ℂ) * α * I) := by
      ext α; dsimp only [F]
      have hexp : exp (I * ((pq.1 + pq.2 - n : ℤ) : ℂ) * α +
            I * ((pq.1 - pq.2 : ℤ) : ℂ) * θ) =
          exp (I * ((pq.1 - pq.2 : ℤ) : ℂ) * θ) *
            exp (((pq.1 + pq.2 - n : ℤ) : ℂ) * α * I) := by
        rw [← exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hsplit, intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I]
    split_ifs with h0
    · ring
    · rw [mul_zero]
  have hinj : Function.Injective (fun p : ℤ ↦ (p, n - p)) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hz_off : ∀ pq : ℤ × ℤ, pq ∉ range (fun p : ℤ ↦ (p, n - p)) →
      (∫ α in (-Real.pi)..Real.pi, F pq α) = 0 := by
    rintro ⟨p, q⟩ hpq
    rw [hint_eval]
    have hne : p + q - n ≠ 0 := by
      intro h
      exact hpq ⟨p, Prod.ext rfl (by linarith)⟩
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
  rw [← hinj.hasSum_iff hz_off] at hdom
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hres := hdom.mul_left (2 * (Real.pi : ℂ))⁻¹
  have hrhs : (2 * (Real.pi : ℂ))⁻¹ *
      ∫ α in (-Real.pi)..Real.pi,
        exp (I * (((x * Real.cos θ : ℝ) : ℂ) * Real.sin α - n * α)) =
      (Real.besselJ (n : ℝ) (x * Real.cos θ) : ℂ) := by
    rw [← besselJ_int_eq_integral, Real.ofReal_besselJ_intCast]
  rw [hrhs] at hres
  refine hres.congr_fun fun p ↦ ?_
  dsimp only [Function.comp_def]
  rw [hint_eval, ite_eq_left_iff.mpr (fun h ↦ absurd (by ring : p + (n - p) - n = 0) h),
    ← mul_assoc, inv_mul_cancel₀ hpi, one_mul, show p - (n - p) = 2 * p - n by ring]

end Complex

/-! ### Wimp Chebyshev expansions on `[-1, 1]` -/

namespace Real

/-- Trigonometric parameterization `T_k(y) = cos(k * arccos y)` for `k : ℤ` and
`y ∈ [-1, 1]`. -/
theorem chebyshevT_eval_eq_cos_arccos (k : ℤ) {y : ℝ} (hy : y ∈ Set.Icc (-1) 1) :
    (Polynomial.Chebyshev.T ℝ k).eval y = Real.cos ((k : ℝ) * Real.arccos y) := by
  conv_lhs => rw [← Real.cos_arccos hy.1 hy.2]
  exact Polynomial.Chebyshev.T_real_cos (Real.arccos y) k

/-- Uniform bound `|T_k(y)| ≤ 1` for every `k : ℤ` and `y ∈ [-1, 1]`. -/
theorem abs_chebyshevT_eval_le_one (k : ℤ) {y : ℝ} (hy : y ∈ Set.Icc (-1) 1) :
    |(Polynomial.Chebyshev.T ℝ k).eval y| ≤ 1 := by
  rw [chebyshevT_eval_eq_cos_arccos k hy]
  exact Real.abs_cos_le_one _

private lemma hasSum_nat_pair_of_hasSum_int {h : ℤ → ℝ} {S : ℝ} (hs : HasSum h S) :
    HasSum (fun ℓ : ℕ ↦ if ℓ = 0 then h 0 else h (ℓ : ℤ) + h (-(ℓ : ℤ))) S := by
  have h1 := hs.nat_add_neg
  have h2 := hasSum_ite_eq (0 : ℕ) (-h 0)
  have hadd := h1.add h2
  rw [add_neg_cancel_right] at hadd
  refine hadd.congr_fun fun ℓ ↦ ?_
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · simp [hℓ.ne']

/-- **Wimp's Chebyshev expansion (even order)**: for `m : ℕ`, `x : ℝ`, and `y ∈ [-1, 1]`,
`∑_{ℓ = 0}^∞ wimpEvenCoeff m ℓ x * T_{2 ℓ}(y) = J_{2 m}(x y)`. -/
theorem hasSum_wimpEvenCoeff_mul_chebyshevT (m : ℕ) (x : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (-1) 1) :
    HasSum
      (fun ℓ : ℕ ↦ wimpEvenCoeff m ℓ x * (Polynomial.Chebyshev.T ℝ (2 * ℓ : ℤ)).eval y)
      (besselJ ((2 * m : ℕ) : ℝ) (x * y)) := by
  set θ := Real.arccos y
  have hcos : Real.cos θ = y := Real.cos_arccos hy.1 hy.2
  have hc := Complex.hasSum_re
    (Complex.hasSum_besselJ_bilinear_jacobiAnger ((2 * m : ℕ) : ℤ) x θ)
  let g : ℤ → ℝ := fun k ↦
    besselJ ((m + k : ℤ) : ℝ) (x / 2) * besselJ ((m - k : ℤ) : ℝ) (x / 2) *
      Real.cos (((2 * k : ℤ) : ℝ) * θ)
  have hc_re : HasSum
      (fun p : ℤ ↦ besselJ (p : ℝ) (x / 2) * besselJ (((2 * m : ℕ) : ℤ) - p : ℤ) (x / 2) *
        Real.cos (((2 * p - ((2 * m : ℕ) : ℤ) : ℤ) : ℝ) * θ))
      (besselJ ((2 * m : ℕ) : ℝ) (x * y)) := by
    refine (hc.congr_fun fun p ↦ ?_).trans_eq (by simp [hcos])
    rw [show (Real.besselJ (p : ℝ) (x / 2) : ℂ) *
        (Real.besselJ ((((2 * m : ℕ) : ℤ) - p : ℤ) : ℝ) (x / 2) : ℂ) =
        (((Real.besselJ (p : ℝ) (x / 2) *
          Real.besselJ ((((2 * m : ℕ) : ℤ) - p : ℤ) : ℝ) (x / 2) : ℝ) : ℂ)) by
        push_cast; rfl,
      Complex.re_ofReal_mul,
      show Complex.I * ((2 * p - ((2 * m : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ) =
        ((((2 * p - ((2 * m : ℕ) : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hg : HasSum g (besselJ ((2 * m : ℕ) : ℝ) (x * y)) := by
    let s : ℤ ≃ ℤ := Equiv.addLeft (m : ℤ)
    rw [← s.hasSum_iff] at hc_re
    refine hc_re.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply, Equiv.coe_addLeft, g, s]
    have hm2 : ((2 * m : ℕ) : ℤ) - ((m : ℤ) + k) = (m : ℤ) - k := by push_cast; ring
    have hm3 : 2 * ((m : ℤ) + k) - ((2 * m : ℕ) : ℤ) = 2 * k := by push_cast; ring
    rw [hm2, hm3]
  have hpair := hasSum_nat_pair_of_hasSum_int hg
  refine hpair.congr_fun fun ℓ ↦ ?_
  have hT : (Polynomial.Chebyshev.T ℝ (2 * ℓ : ℤ)).eval y =
      Real.cos (((2 * (ℓ : ℤ) : ℤ) : ℝ) * θ) := by
    rw [chebyshevT_eval_eq_cos_arccos (2 * ℓ : ℤ) hy]
  rw [hT]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [g, wimpEvenCoeff_zero, sq]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne'
    simp only [Nat.succ_ne_zero, ↓reduceIte, g]
    rw [wimpEvenCoeff_def, wimpNeumannFactor_succ]
    have hcos_neg : Real.cos (((2 * -((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ) =
        Real.cos (((2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ) := by
      push_cast
      rw [show 2 * -((k + 1 : ℝ)) * θ = -(2 * ((k + 1 : ℝ)) * θ) by ring, Real.cos_neg]
    have hcast1 : (((m : ℤ) + ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = ((m + (k + 1) : ℕ) : ℝ) := by
      push_cast; rfl
    have hcast2 : (((m : ℤ) - -((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) = ((m + (k + 1) : ℕ) : ℝ) := by
      push_cast; ring
    have hcast3 : (((m : ℤ) + -((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) =
        (((m : ℤ) - ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hcos_neg, hcast1, hcast2, hcast3]
    push_cast; ring

/-- `tsum` form of `Real.hasSum_wimpEvenCoeff_mul_chebyshevT`. -/
theorem tsum_wimpEvenCoeff_mul_chebyshevT (m : ℕ) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-1) 1) :
    (∑' ℓ : ℕ, wimpEvenCoeff m ℓ x * (Polynomial.Chebyshev.T ℝ (2 * ℓ : ℤ)).eval y) =
      besselJ ((2 * m : ℕ) : ℝ) (x * y) :=
  (hasSum_wimpEvenCoeff_mul_chebyshevT m x hy).tsum_eq

/-- **Wimp's Chebyshev expansion (odd order)**: for `m : ℕ`, `x : ℝ`, and `y ∈ [-1, 1]`,
`∑_{ℓ = 0}^∞ wimpOddCoeff m ℓ x * T_{2 ℓ + 1}(y) = J_{2 m + 1}(x y)`. -/
theorem hasSum_wimpOddCoeff_mul_chebyshevT (m : ℕ) (x : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (-1) 1) :
    HasSum
      (fun ℓ : ℕ ↦ wimpOddCoeff m ℓ x * (Polynomial.Chebyshev.T ℝ (2 * ℓ + 1 : ℤ)).eval y)
      (besselJ ((2 * m + 1 : ℕ) : ℝ) (x * y)) := by
  set θ := Real.arccos y
  have hcos : Real.cos θ = y := Real.cos_arccos hy.1 hy.2
  have hc := Complex.hasSum_re
    (Complex.hasSum_besselJ_bilinear_jacobiAnger ((2 * m + 1 : ℕ) : ℤ) x θ)
  let g : ℤ → ℝ := fun k ↦
    besselJ ((m + 1 + k : ℤ) : ℝ) (x / 2) * besselJ ((m - k : ℤ) : ℝ) (x / 2) *
      Real.cos (((2 * k + 1 : ℤ) : ℝ) * θ)
  have hc_re : HasSum
      (fun p : ℤ ↦ besselJ (p : ℝ) (x / 2) *
        besselJ (((2 * m + 1 : ℕ) : ℤ) - p : ℤ) (x / 2) *
        Real.cos (((2 * p - ((2 * m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ))
      (besselJ ((2 * m + 1 : ℕ) : ℝ) (x * y)) := by
    refine (hc.congr_fun fun p ↦ ?_).trans_eq (by simp [hcos])
    rw [show (Real.besselJ (p : ℝ) (x / 2) : ℂ) *
        (Real.besselJ ((((2 * m + 1 : ℕ) : ℤ) - p : ℤ) : ℝ) (x / 2) : ℂ) =
        (((Real.besselJ (p : ℝ) (x / 2) *
          Real.besselJ ((((2 * m + 1 : ℕ) : ℤ) - p : ℤ) : ℝ) (x / 2) : ℝ) : ℂ)) by
        push_cast; rfl,
      Complex.re_ofReal_mul,
      show Complex.I * ((2 * p - ((2 * m + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ) =
        ((((2 * p - ((2 * m + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hg : HasSum g (besselJ ((2 * m + 1 : ℕ) : ℝ) (x * y)) := by
    let s : ℤ ≃ ℤ := Equiv.addLeft ((m : ℤ) + 1)
    rw [← s.hasSum_iff] at hc_re
    refine hc_re.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply, Equiv.coe_addLeft, g, s]
    have hm2 : ((2 * m + 1 : ℕ) : ℤ) - ((m : ℤ) + 1 + k) = (m : ℤ) - k := by push_cast; ring
    have hm3 : 2 * ((m : ℤ) + 1 + k) - ((2 * m + 1 : ℕ) : ℤ) = 2 * k + 1 := by
      push_cast; ring
    rw [hm2, hm3]
  refine hg.nat_add_neg_add_one.congr_fun fun ℓ ↦ ?_
  have hT : (Polynomial.Chebyshev.T ℝ (2 * ℓ + 1 : ℤ)).eval y =
      Real.cos (((2 * (ℓ : ℤ) + 1 : ℤ) : ℝ) * θ) := by
    rw [chebyshevT_eval_eq_cos_arccos (2 * ℓ + 1 : ℤ) hy]
  rw [hT]
  have hneg : g (-((ℓ : ℤ) + 1)) = g (ℓ : ℤ) := by
    dsimp only [g]
    have ha : (m : ℤ) + 1 + -((ℓ : ℤ) + 1) = (m : ℤ) - (ℓ : ℤ) := by ring
    have hb : (m : ℤ) - -((ℓ : ℤ) + 1) = (m : ℤ) + 1 + (ℓ : ℤ) := by ring
    have hc' : (2 * -((ℓ : ℤ) + 1) + 1 : ℤ) = -(2 * (ℓ : ℤ) + 1) := by ring
    rw [ha, hb, hc', Int.cast_neg, neg_mul, Real.cos_neg]
    ring
  rw [hneg, ← two_mul]
  dsimp only [g]
  rw [wimpOddCoeff_def]
  have hcast : (((m : ℤ) + 1 + (ℓ : ℤ) : ℤ) : ℝ) = ((m + ℓ + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  ring

/-- `tsum` form of `Real.hasSum_wimpOddCoeff_mul_chebyshevT`. -/
theorem tsum_wimpOddCoeff_mul_chebyshevT (m : ℕ) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-1) 1) :
    (∑' ℓ : ℕ, wimpOddCoeff m ℓ x * (Polynomial.Chebyshev.T ℝ (2 * ℓ + 1 : ℤ)).eval y) =
      besselJ ((2 * m + 1 : ℕ) : ℝ) (x * y) :=
  (hasSum_wimpOddCoeff_mul_chebyshevT m x hy).tsum_eq

/-! ### Tail summability and truncation remainder bounds -/

/-- Absolute summability of the shifted product tail
`∑' ℓ, |J_{m + s + ℓ}(x / 2)| * |J_{s + ℓ - m}(x / 2)|`. -/
theorem summable_abs_besselJ_tail (m s : ℕ) (x : ℝ) :
    Summable (fun ℓ : ℕ ↦
      |besselJ ((m + s + ℓ : ℕ) : ℝ) (x / 2)| *
        |besselJ (((s + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)|) := by
  have hbase : Summable (fun ℓ : ℕ ↦ |besselJ ((m + s + ℓ : ℕ) : ℝ) (x / 2)|) := by
    have hinj : Function.Injective (fun ℓ : ℕ ↦ ((m + s + ℓ : ℕ) : ℤ)) := fun a b hab ↦ by
      have : m + s + a = m + s + b := Int.ofNat.inj hab
      omega
    have hcomp := (summable_abs_besselJ_intCast (x / 2)).comp_injective hinj
    exact hcomp.congr fun ℓ ↦ by simp
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ℓ ↦ ?_) hbase
  have h1 : |besselJ (((s + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)| ≤ 1 :=
    abs_besselJ_int_le_one ((s + ℓ : ℤ) - (m : ℤ)) (x / 2)
  exact mul_le_of_le_one_right (abs_nonneg _) h1

/-- Uniform truncation remainder bound for Wimp's even-order Chebyshev expansion on
`[-1, 1]`. -/
theorem abs_besselJ_even_sub_sum_wimpEvenCoeff_le (m L : ℕ) (x : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (-1) 1) :
    |besselJ ((2 * m : ℕ) : ℝ) (x * y) -
        ∑ ℓ ∈ Finset.range (L + 1),
          wimpEvenCoeff m ℓ x * (Polynomial.Chebyshev.T ℝ (2 * ℓ : ℤ)).eval y| ≤
      2 * ∑' ℓ : ℕ, |besselJ ((m + L + 1 + ℓ : ℕ) : ℝ) (x / 2)| *
        |besselJ (((L + 1 + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)| := by
  let f : ℕ → ℝ := fun ℓ ↦
    wimpEvenCoeff m ℓ x * (Polynomial.Chebyshev.T ℝ (2 * ℓ : ℤ)).eval y
  let g : ℕ → ℝ := fun ℓ ↦
    2 * (|besselJ ((m + L + 1 + ℓ : ℕ) : ℝ) (x / 2)| *
      |besselJ (((L + 1 + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)|)
  have hsum := hasSum_wimpEvenCoeff_mul_chebyshevT m x hy
  have hsplit := hsum.summable.sum_add_tsum_nat_add (L + 1)
  rw [hsum.tsum_eq] at hsplit
  have hdiff : besselJ ((2 * m : ℕ) : ℝ) (x * y) - ∑ ℓ ∈ Finset.range (L + 1), f ℓ =
      ∑' ℓ : ℕ, f (ℓ + (L + 1)) := by linarith
  have hle (ℓ : ℕ) : |f (ℓ + (L + 1))| ≤ g ℓ := by
    dsimp only [f, g]
    rw [abs_mul]
    have hc := abs_wimpEvenCoeff_le m (ℓ + (L + 1)) x
    have hT := abs_chebyshevT_eval_le_one (2 * (ℓ + (L + 1)) : ℤ) hy
    have heq1 : m + (ℓ + (L + 1)) = m + L + 1 + ℓ := by omega
    have heq2 : |besselJ (((m : ℤ) - ((ℓ + (L + 1) : ℕ) : ℤ) : ℤ) : ℝ) (x / 2)| =
        |besselJ (((L + 1 + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)| := by
      rw [abs_besselJ_int_sub_comm]
      congr 2; push_cast; ring
    rw [heq1, heq2] at hc
    calc |wimpEvenCoeff m (ℓ + (L + 1)) x| *
          |(Polynomial.Chebyshev.T ℝ (2 * (ℓ + (L + 1)) : ℤ)).eval y|
        ≤ (2 * |besselJ ((m + L + 1 + ℓ : ℕ) : ℝ) (x / 2)| *
            |besselJ (((L + 1 + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)|) * 1 := by
          gcongr
      _ = 2 * (|besselJ ((m + L + 1 + ℓ : ℕ) : ℝ) (x / 2)| *
            |besselJ (((L + 1 + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)|) := by ring
  have hg : Summable g := (summable_abs_besselJ_tail m (L + 1) x).mul_left 2
  have hf_abs : Summable (fun ℓ : ℕ ↦ |f (ℓ + (L + 1))|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hg
  have hf_norm : Summable (fun ℓ : ℕ ↦ ‖f (ℓ + (L + 1))‖) := by
    simpa only [Real.norm_eq_abs] using hf_abs
  rw [hdiff]
  calc |∑' ℓ : ℕ, f (ℓ + (L + 1))|
      ≤ ∑' ℓ : ℕ, |f (ℓ + (L + 1))| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf_norm
    _ ≤ ∑' ℓ : ℕ, g ℓ := Summable.tsum_le_tsum hle hf_abs hg
    _ = 2 * ∑' ℓ : ℕ, |besselJ ((m + L + 1 + ℓ : ℕ) : ℝ) (x / 2)| *
          |besselJ (((L + 1 + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)| := tsum_mul_left

/-- Uniform truncation remainder bound for Wimp's odd-order Chebyshev expansion on
`[-1, 1]`. -/
theorem abs_besselJ_odd_sub_sum_wimpOddCoeff_le (m L : ℕ) (x : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (-1) 1) :
    |besselJ ((2 * m + 1 : ℕ) : ℝ) (x * y) -
        ∑ ℓ ∈ Finset.range (L + 1),
          wimpOddCoeff m ℓ x * (Polynomial.Chebyshev.T ℝ (2 * ℓ + 1 : ℤ)).eval y| ≤
      2 * ∑' ℓ : ℕ, |besselJ ((m + L + 2 + ℓ : ℕ) : ℝ) (x / 2)| *
        |besselJ (((L + 1 + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)| := by
  let f : ℕ → ℝ := fun ℓ ↦
    wimpOddCoeff m ℓ x * (Polynomial.Chebyshev.T ℝ (2 * ℓ + 1 : ℤ)).eval y
  let g : ℕ → ℝ := fun ℓ ↦
    2 * (|besselJ ((m + L + 2 + ℓ : ℕ) : ℝ) (x / 2)| *
      |besselJ (((L + 1 + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)|)
  have hsum := hasSum_wimpOddCoeff_mul_chebyshevT m x hy
  have hsplit := hsum.summable.sum_add_tsum_nat_add (L + 1)
  rw [hsum.tsum_eq] at hsplit
  have hdiff : besselJ ((2 * m + 1 : ℕ) : ℝ) (x * y) - ∑ ℓ ∈ Finset.range (L + 1), f ℓ =
      ∑' ℓ : ℕ, f (ℓ + (L + 1)) := by linarith
  have hle (ℓ : ℕ) : |f (ℓ + (L + 1))| ≤ g ℓ := by
    dsimp only [f, g]
    rw [abs_mul]
    have hc := abs_wimpOddCoeff_le m (ℓ + (L + 1)) x
    have hT := abs_chebyshevT_eval_le_one (2 * (ℓ + (L + 1)) + 1 : ℤ) hy
    have heq1 : m + (ℓ + (L + 1)) + 1 = m + L + 2 + ℓ := by omega
    have heq2 : |besselJ (((m : ℤ) - ((ℓ + (L + 1) : ℕ) : ℤ) : ℤ) : ℝ) (x / 2)| =
        |besselJ (((L + 1 + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)| := by
      rw [abs_besselJ_int_sub_comm]
      congr 2; push_cast; ring
    rw [heq1, heq2] at hc
    calc |wimpOddCoeff m (ℓ + (L + 1)) x| *
          |(Polynomial.Chebyshev.T ℝ (2 * (ℓ + (L + 1)) + 1 : ℤ)).eval y|
        ≤ (2 * |besselJ ((m + L + 2 + ℓ : ℕ) : ℝ) (x / 2)| *
            |besselJ (((L + 1 + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)|) * 1 := by
          gcongr
      _ = 2 * (|besselJ ((m + L + 2 + ℓ : ℕ) : ℝ) (x / 2)| *
            |besselJ (((L + 1 + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)|) := by ring
  have hbase : Summable (fun ℓ : ℕ ↦ 2 * |besselJ ((m + L + 2 + ℓ : ℕ) : ℝ) (x / 2)|) := by
    have hinj : Function.Injective (fun ℓ : ℕ ↦ ((m + L + 2 + ℓ : ℕ) : ℤ)) := fun a b hab ↦ by
      have : m + L + 2 + a = m + L + 2 + b := Int.ofNat.inj hab
      omega
    have hcomp := (summable_abs_besselJ_intCast (x / 2)).comp_injective hinj
    have hs : Summable (fun ℓ : ℕ ↦ |besselJ ((m + L + 2 + ℓ : ℕ) : ℝ) (x / 2)|) :=
      hcomp.congr fun ℓ ↦ by simp
    exact hs.mul_left 2
  have hg : Summable g := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ℓ ↦ ?_) hbase
    have h1 : |besselJ (((L + 1 + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)| ≤ 1 :=
      abs_besselJ_int_le_one ((L + 1 + ℓ : ℤ) - (m : ℤ)) (x / 2)
    dsimp only [g]
    calc 2 * (|besselJ ((m + L + 2 + ℓ : ℕ) : ℝ) (x / 2)| *
          |besselJ (((L + 1 + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)|)
        ≤ 2 * (|besselJ ((m + L + 2 + ℓ : ℕ) : ℝ) (x / 2)| * 1) := by gcongr
      _ = 2 * |besselJ ((m + L + 2 + ℓ : ℕ) : ℝ) (x / 2)| := by ring
  have hf_abs : Summable (fun ℓ : ℕ ↦ |f (ℓ + (L + 1))|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hg
  have hf_norm : Summable (fun ℓ : ℕ ↦ ‖f (ℓ + (L + 1))‖) := by
    simpa only [Real.norm_eq_abs] using hf_abs
  rw [hdiff]
  calc |∑' ℓ : ℕ, f (ℓ + (L + 1))|
      ≤ ∑' ℓ : ℕ, |f (ℓ + (L + 1))| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf_norm
    _ ≤ ∑' ℓ : ℕ, g ℓ := Summable.tsum_le_tsum hle hf_abs hg
    _ = 2 * ∑' ℓ : ℕ, |besselJ ((m + L + 2 + ℓ : ℕ) : ℝ) (x / 2)| *
          |besselJ (((L + 1 + ℓ : ℤ) - (m : ℤ) : ℤ) : ℝ) (x / 2)| := tsum_mul_left

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Exact zero-argument identity for `Real.wimpEvenCoeff`. -/
@[simp, grind =]
theorem wimpEvenCoeff_at_zero (m ℓ : ℕ) :
    wimpEvenCoeff m ℓ 0 = if m = 0 ∧ ℓ = 0 then 1 else 0 := by
  rw [wimpEvenCoeff_def, zero_div]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp [besselJ_zero]
    · simp [hℓ.ne', besselJ_zero]
  · have hmn : (m : ℝ) + (ℓ : ℝ) ≠ 0 := by positivity
    simp [hm.ne', besselJ_zero, hmn]

/-- Exact zero-argument vanishing of `Real.wimpOddCoeff`. -/
@[simp, grind =]
theorem wimpOddCoeff_at_zero (m ℓ : ℕ) : wimpOddCoeff m ℓ 0 = 0 := by
  rw [wimpOddCoeff_def, zero_div]
  have hne : (m : ℝ) + (ℓ : ℝ) + 1 ≠ 0 := by positivity
  simp [besselJ_zero, hne]

private lemma two_pow_pred_le_factorial : ∀ n : ℕ, 1 ≤ n → 2 ^ (n - 1) ≤ n !
  | 0, h => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
    have ih := two_pow_pred_le_factorial (n + 1) (by omega)
    have h1 : n + 2 - 1 = (n + 1) := by omega
    have h2 : n + 1 - 1 = n := by omega
    rw [h2] at ih
    calc 2 ^ (n + 2 - 1) = 2 * 2 ^ n := by rw [h1, pow_succ']
      _ ≤ (n + 2) * (n + 1)! := Nat.mul_le_mul (by omega) ih
      _ = (n + 2)! := (Nat.factorial_succ (n + 1)).symm

private lemma besselJ_zero_two_le_one_third : besselJ 0 2 ≤ 1 / 3 := by
  have hsum : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (2 / 2 : ℝ) ^ (2 * j + 0) /
      (j ! * (j + 0)!)) (besselJ 0 2) := by
    simpa only [Nat.cast_zero] using hasSum_besselJ_natCast 0 2
  have hnorm : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j / (j ! : ℝ) ^ 2) (besselJ 0 2) := by
    refine hsum.congr_fun fun j ↦ ?_
    have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h22, one_pow, mul_one, add_zero, sq]
  have hshift := (hasSum_nat_add_iff' 2).mpr hnorm
  have hsum2 : ∑ i ∈ Finset.range 2, (-1 : ℝ) ^ i / (i ! : ℝ) ^ 2 = 0 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum2, sub_zero] at hshift
  have hgeom : HasSum (fun ℓ : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ ℓ) (1 / 3 : ℝ) := by
    have hg :=
      (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (1 / 4 : ℝ)
    convert hg using 1
    norm_num
  refine hasSum_le (fun ℓ ↦ ?_) hshift hgeom
  have hfac : (2 : ℝ) ^ (ℓ + 1) ≤ ((ℓ + 2)! : ℝ) := by
    have := two_pow_pred_le_factorial (ℓ + 2) (by omega)
    exact_mod_cast this
  have hsq : (4 : ℝ) * (4 : ℝ) ^ ℓ ≤ ((ℓ + 2)! : ℝ) ^ 2 := by
    calc (4 : ℝ) * (4 : ℝ) ^ ℓ = ((2 : ℝ) ^ (ℓ + 1)) ^ 2 := by
          rw [← pow_mul, show (ℓ + 1) * 2 = 2 * ℓ + 2 by ring, pow_add, pow_mul]; norm_num; ring
      _ ≤ ((ℓ + 2)! : ℝ) ^ 2 := by gcongr
  have hterm : (-1 : ℝ) ^ (ℓ + 2) / (((ℓ + 2)! : ℝ) ^ 2) ≤ (((ℓ + 2)! : ℝ) ^ 2)⁻¹ := by
    rw [div_eq_mul_inv]
    refine mul_le_of_le_one_left (by positivity) ?_
    exact (le_abs_self _).trans (by simp)
  refine hterm.trans ?_
  rw [show (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ ℓ = ((4 : ℝ) * (4 : ℝ) ^ ℓ)⁻¹ by
    rw [one_div, inv_pow, mul_inv]]
  exact inv_anti₀ (by positivity) hsq

private lemma one_sub_sq_div_le_besselJ_zero {x : ℝ} (hx : (x / 2) ^ 2 < 1) :
    1 - (x / 2) ^ 2 / (1 - (x / 2) ^ 2) ≤ besselJ 0 x := by
  set r : ℝ := (x / 2) ^ 2
  have hr0 : 0 ≤ r := sq_nonneg _
  have hsum : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + 0) /
      (j ! * (j + 0)!)) (besselJ 0 x) := by
    simpa only [Nat.cast_zero] using hasSum_besselJ_natCast 0 x
  have hnorm : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * r ^ j / (j ! : ℝ) ^ 2) (besselJ 0 x) := by
    refine hsum.congr_fun fun j ↦ ?_
    simp only [add_zero, r, pow_mul, sq]
  have hshift := (hasSum_nat_add_iff' 1).mpr hnorm
  have hsum1 : ∑ i ∈ Finset.range 1, (-1 : ℝ) ^ i * r ^ i / (i ! : ℝ) ^ 2 = 1 := by
    norm_num [Finset.sum_range_one]
  rw [hsum1] at hshift
  have hgeom : HasSum (fun ℓ : ℕ ↦ -(r * r ^ ℓ)) (-(r / (1 - r))) := by
    have hg := ((hasSum_geometric_of_lt_one hr0 hx).mul_left r).neg
    convert hg using 1
    rw [div_eq_mul_inv]
  have hle : -(r / (1 - r)) ≤ besselJ 0 x - 1 := by
    refine hasSum_le (fun ℓ ↦ ?_) hgeom hshift
    have hfac : (1 : ℝ) ≤ (((ℓ + 1)! : ℝ) ^ 2) := by
      have : 1 ≤ (ℓ + 1)! := Nat.factorial_pos (ℓ + 1)
      have : (1 : ℝ) ≤ ((ℓ + 1)! : ℝ) := by exact_mod_cast this
      nlinarith
    have habs : |(-1 : ℝ) ^ (ℓ + 1) * r ^ (ℓ + 1) / ((ℓ + 1)! : ℝ) ^ 2| ≤ r * r ^ ℓ := by
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg hr0 _), abs_of_nonneg (sq_nonneg _), pow_succ']
      exact div_le_self (mul_nonneg hr0 (pow_nonneg hr0 _)) hfac
    linarith [neg_le_of_abs_le habs]
  linarith

/-- Concrete positive truncation witness: at `(m, L, x, y) = (0, 0, 2, 1)`, the single-term
Wimp truncation error `|J_0(2) - wimpEvenCoeff 0 0 2 * T_0(1)|` is strictly positive. -/
theorem zero_lt_abs_besselJ_zero_two_sub_wimpEvenCoeff_zero :
    0 < |besselJ 0 2 - wimpEvenCoeff 0 0 2 * (Polynomial.Chebyshev.T ℝ 0).eval 1| := by
  rw [wimpEvenCoeff_zero, Polynomial.Chebyshev.T_eval_one, mul_one, Nat.cast_zero]
  have hlo : (2 / 3 : ℝ) ≤ besselJ 0 1 := by
    have h := one_sub_sq_div_le_besselJ_zero (x := 1) (by norm_num)
    linarith
  have hhi := besselJ_zero_two_le_one_third
  have hsq : (4 / 9 : ℝ) ≤ besselJ 0 1 ^ 2 := by nlinarith
  have hlt : besselJ 0 2 < besselJ 0 (2 / 2 : ℝ) ^ 2 := by
    rw [div_self two_ne_zero]
    linarith
  exact abs_pos.mpr (sub_ne_zero.mpr hlt.ne)

/-- Domain-sharpness witness for `Real.abs_chebyshevT_eval_le_one`: at `y = 2 ∉ [-1, 1]`,
`|(T ℝ 2).eval 2| = 7 > 1`. -/
theorem one_lt_abs_chebyshevT_two_eval_two :
    1 < |(Polynomial.Chebyshev.T ℝ 2).eval 2| := by
  rw [Polynomial.Chebyshev.T_two]
  norm_num

/-- Domain-sharpness witness for `Real.abs_besselJ_even_sub_sum_wimpEvenCoeff_le`: at
`(m, L, x, y) = (0, 0, 1, 2)` (with `y = 2 ∉ [-1, 1]`), the actual residual strictly exceeds the
`[-1, 1]` tail bound. -/
theorem lt_abs_besselJ_zero_two_sub_sum_wimpEvenCoeff_two :
    2 * ∑' ℓ : ℕ, |besselJ ((0 + 0 + 1 + ℓ : ℕ) : ℝ) (1 / 2)| *
        |besselJ (((0 + 1 + ℓ : ℤ) - (0 : ℤ) : ℤ) : ℝ) (1 / 2)| <
      |besselJ ((2 * 0 : ℕ) : ℝ) (1 * 2) -
        ∑ ℓ ∈ Finset.range (0 + 1),
          wimpEvenCoeff 0 ℓ 1 * (Polynomial.Chebyshev.T ℝ (2 * ℓ : ℤ)).eval 2| := by
  have hneumann := (hasSum_besselJ_sq (1 / 2)).nat_add_neg
  have hdouble : HasSum (fun n : ℕ ↦ 2 * besselJ (n : ℝ) (1 / 2) ^ 2)
      (1 + besselJ 0 (1 / 2) ^ 2) := by
    have h0 : besselJ ((0 : ℤ) : ℝ) (1 / 2) ^ 2 = besselJ 0 (1 / 2) ^ 2 := by simp
    rw [h0] at hneumann
    refine hneumann.congr_fun fun n ↦ ?_
    have hsq1 : ((-1 : ℝ) ^ (n : ℤ)) ^ 2 = 1 := by
      rw [← zpow_natCast ((-1 : ℝ) ^ (n : ℤ)) 2, ← zpow_mul, mul_comm (n : ℤ) (2 : ℕ), zpow_mul]
      norm_num
    rw [besselJ_neg_int, mul_pow, hsq1, one_mul, Int.cast_natCast, two_mul]
  have htail_sum := (hasSum_nat_add_iff' 1).mpr hdouble
  simp only [Finset.sum_range_one, Nat.cast_zero] at htail_sum
  have htail_eq : 2 * ∑' ℓ : ℕ, |besselJ ((0 + 0 + 1 + ℓ : ℕ) : ℝ) (1 / 2)| *
        |besselJ (((0 + 1 + ℓ : ℤ) - (0 : ℤ) : ℤ) : ℝ) (1 / 2)| =
      1 - besselJ 0 (1 / 2) ^ 2 := by
    rw [← tsum_mul_left]
    calc (∑' ℓ : ℕ, 2 * (|besselJ ((0 + 0 + 1 + ℓ : ℕ) : ℝ) (1 / 2)| *
            |besselJ (((0 + 1 + ℓ : ℤ) - (0 : ℤ) : ℤ) : ℝ) (1 / 2)|))
        = ∑' ℓ : ℕ, 2 * besselJ ((ℓ + 1 : ℕ) : ℝ) (1 / 2) ^ 2 := by
          refine tsum_congr fun ℓ ↦ ?_
          have heq1 : ((0 + 0 + 1 + ℓ : ℕ) : ℝ) = ((ℓ + 1 : ℕ) : ℝ) := by push_cast; ring
          have heq2 : (((0 + 1 + ℓ : ℤ) - (0 : ℤ) : ℤ) : ℝ) = ((ℓ + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [heq1, heq2, ← abs_mul, ← sq, abs_sq]
      _ = 1 + besselJ 0 (1 / 2) ^ 2 - 2 * besselJ 0 (1 / 2) ^ 2 := htail_sum.tsum_eq
      _ = 1 - besselJ 0 (1 / 2) ^ 2 := by ring
  have hlo : (14 / 15 : ℝ) ≤ besselJ 0 (1 / 2) := by
    have h := one_sub_sq_div_le_besselJ_zero (x := 1 / 2) (by norm_num)
    linarith
  have hsq : (196 / 225 : ℝ) ≤ besselJ 0 (1 / 2) ^ 2 := by nlinarith
  have hhi := besselJ_zero_two_le_one_third
  have hrhs : (121 / 225 : ℝ) ≤ |besselJ ((2 * 0 : ℕ) : ℝ) (1 * 2) -
      ∑ ℓ ∈ Finset.range (0 + 1),
        wimpEvenCoeff 0 ℓ 1 * (Polynomial.Chebyshev.T ℝ (2 * ℓ : ℤ)).eval 2| := by
    simp only [mul_zero, Nat.cast_zero, one_mul, zero_add, Finset.sum_range_one,
      wimpEvenCoeff_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, mul_one]
    have hneg : besselJ 0 2 - besselJ 0 (1 / 2) ^ 2 ≤ -(121 / 225 : ℝ) := by linarith
    calc (121 / 225 : ℝ) ≤ -(besselJ 0 2 - besselJ 0 (1 / 2) ^ 2) := by linarith
      _ ≤ |besselJ 0 2 - besselJ 0 (1 / 2) ^ 2| := neg_le_abs _
  linarith

end Real

end
