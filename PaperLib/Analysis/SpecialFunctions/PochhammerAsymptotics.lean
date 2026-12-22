module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Asymptotics and Reflection Products for Ascending Pochhammer Symbols

Algebraic product identities, large-order Gamma asymptotics for ascending Pochhammer symbols
`(a)_n = a (a + 1) ⋯ (a + n - 1)`, and Euler reflection product evaluations at quarter- and
sixth-integer arguments.

## Main declarations

- `Polynomial.ascPochhammer_eval_eq_prod_range`, `Polynomial.ascPochhammer_eval_two_eq_factorial`:
  product expansion `(ascPochhammer S n).eval a = ∏ j ∈ Finset.range n, (a + j)` and
  specialization `(ascPochhammer S n).eval 2 = ((n + 1)! : S)`.
- `Real.tendsto_ascPochhammer_div_factorial_mul_rpow`: Euler's asymptotic limit
  `(ascPochhammer ℝ n).eval a / (n! * n ^ (a - 1)) → (Real.Gamma a)⁻¹` for `a > 0`.
- `Real.tendsto_ascPochhammer_mul_div_two_mul_Gamma`: balanced two-parameter Pochhammer ratio limit
  `((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b) / ((ascPochhammer ℝ n).eval 2 *`
  `Real.Gamma n) → (Real.Gamma a * Real.Gamma b)⁻¹` when `a, b > 0` and `a + b = 2`.
- `Real.gamma_three_quarters_mul_five_quarters`, `Real.gamma_seven_sixths_mul_eleven_sixths`:
  exact Euler reflection product identities `Γ(3/4) Γ(5/4) = √2 π / 4` and
  `Γ(7/6) Γ(11/6) = 5π / 18`.

## References

* Stephen Jonathan Chapman, *Large-order perturbation theory of linear eigenvalue problems*,
  arXiv:2509.14763 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology Nat Real

namespace Polynomial

/-- Evaluation of the ascending Pochhammer polynomial `(ascPochhammer S n).eval a` equals the
finite product `∏ j ∈ Finset.range n, (a + j)` in any commutative semiring `S`. -/
theorem ascPochhammer_eval_eq_prod_range {S : Type*} [CommSemiring S] (n : ℕ) (a : S) :
    (ascPochhammer S n).eval a = ∏ j ∈ Finset.range n, (a + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

/-- Evaluating the `n`-th ascending Pochhammer polynomial at `2` yields `(n + 1)!`. -/
theorem ascPochhammer_eval_two_eq_factorial {S : Type*} [Semiring S] (n : ℕ) :
    (ascPochhammer S n).eval (2 : S) = ((n + 1)! : S) := by
  have h := factorial_mul_ascPochhammer S 1 n
  norm_num at h
  rwa [Nat.add_comm 1 n] at h

end Polynomial

namespace Real

/-- Large-order Gamma asymptotic for the ascending Pochhammer symbol: for every `a > 0`,
`(ascPochhammer ℝ n).eval a / (n! * n ^ (a - 1)) → (Real.Gamma a)⁻¹` as `n → ∞`. -/
theorem tendsto_ascPochhammer_div_factorial_mul_rpow {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a / ((n ! : ℝ) * (n : ℝ) ^ (a - 1)))
      atTop (𝓝 (Real.Gamma a)⁻¹) := by
  have hnat_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hGamma : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (a + (n : ℝ))) * (GammaSeq a n)⁻¹)
      atTop (𝓝 (1 * (Gamma a)⁻¹)) := by
    refine Tendsto.mul ?_ ((GammaSeq_tendsto_Gamma a).inv₀ (Gamma_pos_of_pos ha).ne')
    have hinv : Tendsto (fun n : ℕ ↦ a * ((n : ℝ))⁻¹ + 1) atTop (𝓝 (a * 0 + 1)) :=
      (tendsto_const_nhds.mul hnat_inv).add tendsto_const_nhds
    rw [mul_zero, zero_add] at hinv
    have hinv' := hinv.inv₀ one_ne_zero
    rw [inv_one] at hinv'
    refine hinv'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
  rw [one_mul] at hGamma
  refine hGamma.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpoch_ne : (ascPochhammer ℝ n).eval a ≠ 0 :=
    (ascPochhammer_pos n a ha).ne'
  have han0 : a + (n : ℝ) ≠ 0 := by positivity
  have hfact0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrpow0 : (n : ℝ) ^ (a - 1) ≠ 0 := (rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
  rw [GammaSeq, Finset.prod_range_succ, ← Polynomial.ascPochhammer_eval_eq_prod_range,
    rpow_sub_one hn0 a]
  field_simp [hn0, hpoch_ne, han0, hfact0, hrpow0]

/-- Balanced two-parameter Pochhammer ratio limit: for `a, b > 0` with `a + b = 2`,
`((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b) / ((ascPochhammer ℝ n).eval 2 *`
`Real.Gamma n) → (Real.Gamma a * Real.Gamma b)⁻¹` as `n → ∞`. -/
theorem tendsto_ascPochhammer_mul_div_two_mul_Gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 2) :
    Tendsto (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b) /
      ((ascPochhammer ℝ n).eval 2 * Gamma n))
      atTop (𝓝 (Gamma a * Gamma b)⁻¹) := by
  have hnat_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) *
      ((ascPochhammer ℝ n).eval a / ((n ! : ℝ) * (n : ℝ) ^ (a - 1))) *
      ((ascPochhammer ℝ n).eval b / ((n ! : ℝ) * (n : ℝ) ^ (b - 1))))
      atTop (𝓝 (1 * (Gamma a)⁻¹ * (Gamma b)⁻¹)) := by
    refine ((Tendsto.mul ?_ (tendsto_ascPochhammer_div_factorial_mul_rpow ha))).mul
      (tendsto_ascPochhammer_div_factorial_mul_rpow hb)
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hnat_inv
    rw [add_zero] at hinv
    have hinv' := hinv.inv₀ one_ne_zero
    rw [inv_one] at hinv'
    refine hinv'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
  rw [one_mul, ← mul_inv] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfactm0 : ((m ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hrpow : ((m + 1 : ℕ) : ℝ) ^ (a - 1) * ((m + 1 : ℕ) : ℝ) ^ (b - 1) = 1 := by
    rw [← rpow_add (Nat.cast_pos.mpr (Nat.succ_pos m))]
    have hexp : a - 1 + (b - 1) = 0 := by linarith
    rw [hexp, rpow_zero]
  rw [Polynomial.ascPochhammer_eval_two_eq_factorial, Nat.cast_succ, Gamma_nat_eq_factorial,
    Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  push_cast
  have hrpow_a : ((m : ℝ) + 1) ^ (a - 1) ≠ 0 :=
    (rpow_pos_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1) _).ne'
  have hrpow_b : ((m : ℝ) + 1) ^ (b - 1) ≠ 0 :=
    (rpow_pos_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1) _).ne'
  have hrpow' : ((m : ℝ) + 1) ^ (a - 1) * ((m : ℝ) + 1) ^ (b - 1) = 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using hrpow
  calc
    (((m : ℝ) + 1) / ((m : ℝ) + 1 + 1)) *
        ((ascPochhammer ℝ (m + 1)).eval a /
          (((m : ℝ) + 1) * (m ! : ℝ) * ((m : ℝ) + 1) ^ (a - 1))) *
        ((ascPochhammer ℝ (m + 1)).eval b /
          (((m : ℝ) + 1) * (m ! : ℝ) * ((m : ℝ) + 1) ^ (b - 1)))
      = (((m : ℝ) + 1) / ((m : ℝ) + 1 + 1)) *
          (((ascPochhammer ℝ (m + 1)).eval a * (ascPochhammer ℝ (m + 1)).eval b) /
            ((((m : ℝ) + 1) * (m ! : ℝ)) * (((m : ℝ) + 1) * (m ! : ℝ)) *
              (((m : ℝ) + 1) ^ (a - 1) * ((m : ℝ) + 1) ^ (b - 1)))) := by
          field_simp [hm0, hfactm0, hrpow_a, hrpow_b]
    _ = ((ascPochhammer ℝ (m + 1)).eval a * (ascPochhammer ℝ (m + 1)).eval b) /
          (((m : ℝ) + 1 + 1) * (((m : ℝ) + 1) * (m ! : ℝ)) * (m ! : ℝ)) := by
          rw [hrpow']
          field_simp [hm0, hm2, hfactm0]

/-- Euler reflection evaluation `Γ(3/4) * Γ(5/4) = √2 * π / 4`. -/
theorem gamma_three_quarters_mul_five_quarters :
    Gamma (3 / 4) * Gamma (5 / 4) = Real.sqrt 2 * π / 4 := by
  have h54 : (5 / 4 : ℝ) = 1 / 4 + 1 := by norm_num
  have h13 : (3 / 4 : ℝ) = 1 - 1 / 4 := by norm_num
  rw [h54, Gamma_add_one (by norm_num : (1 / 4 : ℝ) ≠ 0), h13]
  have hrefl := Gamma_mul_Gamma_one_sub (1 / 4)
  have hsin : sin (π * (1 / 4)) = Real.sqrt 2 / 2 := by
    have harg : π * (1 / 4) = π / 4 := by ring
    rw [harg, sin_pi_div_four]
  rw [hsin] at hrefl
  have hmul : Gamma (1 - 1 / 4) * (1 / 4 * Gamma (1 / 4)) =
      (1 / 4) * (Gamma (1 / 4) * Gamma (1 - 1 / 4)) := by ring
  rw [hmul, hrefl]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  nlinarith [Real.pi_pos]

/-- Euler reflection evaluation `Γ(7/6) * Γ(11/6) = 5 * π / 18`. -/
theorem gamma_seven_sixths_mul_eleven_sixths :
    Gamma (7 / 6) * Gamma (11 / 6) = 5 * π / 18 := by
  have h76 : (7 / 6 : ℝ) = 1 / 6 + 1 := by norm_num
  have h116 : (11 / 6 : ℝ) = 5 / 6 + 1 := by norm_num
  have h56 : (5 / 6 : ℝ) = 1 - 1 / 6 := by norm_num
  rw [h76, h116, Gamma_add_one (by norm_num : (1 / 6 : ℝ) ≠ 0),
    Gamma_add_one (by norm_num : (5 / 6 : ℝ) ≠ 0), h56]
  have hrefl := Gamma_mul_Gamma_one_sub (1 / 6)
  have hsin : sin (π * (1 / 6)) = 1 / 2 := by
    have harg : π * (1 / 6) = π / 6 := by ring
    rw [harg, sin_pi_div_six]
  rw [hsin] at hrefl
  have hmul : 1 / 6 * Gamma (1 / 6) * ((1 - 1 / 6) * Gamma (1 - 1 / 6)) =
      (5 / 36) * (Gamma (1 / 6) * Gamma (1 - 1 / 6)) := by ring
  rw [hmul, hrefl]
  ring

end Real
