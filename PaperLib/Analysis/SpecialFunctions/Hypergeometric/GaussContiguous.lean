module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Wronskian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Gauss Contiguous Relations, First-Order Derivative Identities, and Wronskians for `₂F₁`

This module develops classical Gauss contiguous relations for the ordinary hypergeometric function
`ordinaryHypergeometric` (`₂F₁`), both at the formal power series level over characteristic-zero
fields and analytically on the open unit ball `‖z‖ < 1` over `[RCLike 𝕂]`, together with
first-order derivative contiguous identities and bilinear Wronskian identities:

1. **Formal power series and unit-ball Gauss contiguous relations**:
   - `ordinaryHypergeometricSeries_contiguous_b` and `ordinaryHypergeometric_contiguous_b`
     (contiguous shift `b - 1, b, b + 1` with `a, e` fixed);
   - `ordinaryHypergeometricSeries_contiguous_shift_e` and
     `ordinaryHypergeometric_contiguous_shift_e` (shift `(a, b, e)`, `(a, b, e + 1)`,
     `(a, b + 1, e + 1)`);
   - `ordinaryHypergeometricSeries_contiguous_b_sub_shift_e` and
     `ordinaryHypergeometric_contiguous_b_sub_shift_e` (shift `(a, b, e)`, `(a, b - 1, e)`,
     `(a, b, e + 1)`);
   - `ordinaryHypergeometricSeries_contiguous_be` and `ordinaryHypergeometric_contiguous_be`
     (diagonal shift `(b - 1, e - 1)`, `(b, e)`, `(b + 1, e + 1)`).
2. **First-order derivative contiguous relations** on `‖z‖ < 1`:
   - `mul_deriv_ordinaryHypergeometric_eq_mul_sub` and `hasDerivAt_ordinaryHypergeometric_mul_sub`;
   - `mul_one_sub_deriv_ordinaryHypergeometric_shift_b`;
   - `one_sub_deriv_ordinaryHypergeometric_shift_ae`;
   - `mul_one_sub_deriv_ordinaryHypergeometric_shift_ae_succ`.
3. **Bilinear Wronskian identities** on `‖z‖ < 1`:
   - `ordinaryHypergeometric_wronskian_shift_ae` (constant-1 bilinear relation between
     `(p, q; r)` and `(-p, 1 - q; 1 - r)`);
   - `ordinaryHypergeometric_wronskian_shift_b` (constant `1 - r` bilinear relation between
     `(p, q; r)` and `(1 - p, -q; 2 - r)`).
4. **Non-vacuity witnesses**:
   - `ordinaryHypergeometric_contiguous_be_witness` and `ordinaryHypergeometric_wronskian_witness`.

## Main declarations

* `Hypergeometric.ordinaryHypergeometricSeries_contiguous_b`,
  `Hypergeometric.ordinaryHypergeometricSeries_contiguous_shift_e`,
  `Hypergeometric.ordinaryHypergeometricSeries_contiguous_b_sub_shift_e`,
  `Hypergeometric.ordinaryHypergeometricSeries_contiguous_be`.
* `Hypergeometric.ordinaryHypergeometric_contiguous_b`,
  `Hypergeometric.ordinaryHypergeometric_contiguous_shift_e`,
  `Hypergeometric.ordinaryHypergeometric_contiguous_b_sub_shift_e`,
  `Hypergeometric.ordinaryHypergeometric_contiguous_be`.
* `Hypergeometric.mul_deriv_ordinaryHypergeometric_eq_mul_sub`,
  `Hypergeometric.hasDerivAt_ordinaryHypergeometric_mul_sub`,
  `Hypergeometric.mul_one_sub_deriv_ordinaryHypergeometric_shift_b`,
  `Hypergeometric.one_sub_deriv_ordinaryHypergeometric_shift_ae`,
  `Hypergeometric.mul_one_sub_deriv_ordinaryHypergeometric_shift_ae_succ`.
* `Hypergeometric.ordinaryHypergeometric_wronskian_shift_ae`,
  `Hypergeometric.ordinaryHypergeometric_wronskian_shift_b`.
* `Hypergeometric.ordinaryHypergeometric_contiguous_be_witness`,
  `Hypergeometric.ordinaryHypergeometric_wronskian_witness`.

## References

* Khalid Ahbli, *Closed-form expressions, generating function and Mehler-Heine type formula for
  the associated Meixner polynomials and some applications*, arXiv:2103.08367 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Hypergeometric

open Finset
open scoped Nat Topology

/-! ### Private Algebraic and Analytic Helpers -/

section Helpers

private lemma ascPochhammer_eval_ne_zero_of_forall {K : Type*} [Field K] {e : K}
    (he : ∀ k : ℕ, e + k ≠ 0) (n : ℕ) : (ascPochhammer K n).eval e ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, h⟩
  exact he k (by linear_combination h)

private lemma forall_add_one_ne_zero {K : Type*} [Field K] {e : K}
    (he : ∀ k : ℕ, e + k ≠ 0) : ∀ k : ℕ, (e + 1) + k ≠ 0 := fun k ↦ by
  simpa [add_assoc, Nat.cast_succ, add_comm (1 : K)] using he (k + 1)

private lemma inv_ascPochhammer_eval_add_one {K : Type*} [Field K] {e : K}
    (he : ∀ k : ℕ, e + k ≠ 0) (k : ℕ) :
    ((ascPochhammer K k).eval (e + 1))⁻¹ =
      e * ((ascPochhammer K k).eval e * (e + k))⁻¹ := by
  have he0 : e ≠ 0 := by simpa using he 0
  have h1 : (ascPochhammer K (k + 1)).eval e = e * (ascPochhammer K k).eval (e + 1) :=
    TauCeti.ascPochhammer_succ_eval_left k e
  have hne : (ascPochhammer K (k + 1)).eval e ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall he (k + 1)
  have hne' : (ascPochhammer K k).eval (e + 1) ≠ 0 := right_ne_zero_of_mul (h1 ▸ hne)
  rw [← ascPochhammer_succ_eval, h1]
  field_simp [he0, hne']

private lemma coeff_succ_sub_X_mul {K : Type*} [Ring K] (c : ℕ → K) (k : ℕ) :
    PowerSeries.coeff (k + 1) ((1 - PowerSeries.X) * PowerSeries.mk c) = c (k + 1) - c k := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_mk]

private lemma coeff_succ_C_add_C_mul_X_mul {K : Type*} [Ring K] (α β : K) (c : ℕ → K)
    (k : ℕ) :
    PowerSeries.coeff (k + 1)
      ((PowerSeries.C α + PowerSeries.C β * PowerSeries.X) * PowerSeries.mk c) =
      α * c (k + 1) + β * c k := by
  rw [add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

private lemma coeff_succ_C_sub_C_mul_X_mul {K : Type*} [Ring K] (α β : K) (c : ℕ → K)
    (k : ℕ) :
    PowerSeries.coeff (k + 1)
      ((PowerSeries.C α - PowerSeries.C β * PowerSeries.X) * PowerSeries.mk c) =
      α * c (k + 1) - β * c k := by
  rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

private lemma coeff_zero_C_add_C_mul_X_mul {K : Type*} [Ring K] (α β : K) (c : ℕ → K) :
    PowerSeries.coeff 0
      ((PowerSeries.C α + PowerSeries.C β * PowerSeries.X) * PowerSeries.mk c) = α * c 0 := by
  rw [add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero]

private lemma coeff_zero_C_sub_C_mul_X_mul {K : Type*} [Ring K] (α β : K) (c : ℕ → K) :
    PowerSeries.coeff 0
      ((PowerSeries.C α - PowerSeries.C β * PowerSeries.X) * PowerSeries.mk c) = α * c 0 := by
  rw [sub_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]

private lemma coeff_zero_sub_X_mul {K : Type*} [Ring K] (c : ℕ → K) :
    PowerSeries.coeff 0 ((1 - PowerSeries.X) * PowerSeries.mk c) = c 0 := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul, sub_zero]

private lemma hasSum_mul_pow_shift {𝕂 : Type*} [RCLike 𝕂] (g : ℕ → 𝕂) (z S : 𝕂)
    (hg : HasSum (fun n : ℕ ↦ g n * z ^ n) S) :
    HasSum (fun n : ℕ ↦ (if n = 0 then 0 else g (n - 1)) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, ↓reduceIte, zero_mul, sub_zero, Nat.add_one_ne_zero,
    Nat.add_sub_cancel]
  exact (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

private lemma hasSum_coeff_linear {𝕂 : Type*} [RCLike 𝕂] (α β : 𝕂) {c : ℕ → 𝕂} {z S : 𝕂}
    (hc : HasSum (fun n : ℕ ↦ c n * z ^ n) S) :
    HasSum
      (fun n : ℕ ↦
        PowerSeries.coeff n ((PowerSeries.C α + PowerSeries.C β * PowerSeries.X) *
          PowerSeries.mk c) * z ^ n)
      ((α + β * z) * S) := by
  have hsum :
      HasSum (fun n : ℕ ↦ (α * c n + β * (if n = 0 then 0 else c (n - 1))) * z ^ n)
        ((α + β * z) * S) := by
    have h1 := (hc.mul_left α).add ((hasSum_mul_pow_shift c z S hc).mul_left β)
    simpa only [add_mul, mul_assoc] using h1
  refine hsum.congr_fun fun n ↦ ?_
  cases n with
  | zero =>
    simp [coeff_zero_C_add_C_mul_X_mul]
  | succ k =>
    simp [coeff_succ_C_add_C_mul_X_mul]

private lemma sum_three_linear_eq_zero_of_powerSeries {𝕂 : Type*} [RCLike 𝕂]
    {α₀ β₀ α₁ β₁ α₂ β₂ : 𝕂} {c₀ c₁ c₂ : ℕ → 𝕂} {z S₀ S₁ S₂ : 𝕂}
    (hps : (PowerSeries.C α₀ + PowerSeries.C β₀ * PowerSeries.X) * PowerSeries.mk c₀ +
        (PowerSeries.C α₁ + PowerSeries.C β₁ * PowerSeries.X) * PowerSeries.mk c₁ +
        (PowerSeries.C α₂ + PowerSeries.C β₂ * PowerSeries.X) * PowerSeries.mk c₂ = 0)
    (hs₀ : HasSum (fun n : ℕ ↦ c₀ n * z ^ n) S₀)
    (hs₁ : HasSum (fun n : ℕ ↦ c₁ n * z ^ n) S₁)
    (hs₂ : HasSum (fun n : ℕ ↦ c₂ n * z ^ n) S₂) :
    (α₀ + β₀ * z) * S₀ + (α₁ + β₁ * z) * S₁ + (α₂ + β₂ * z) * S₂ = 0 := by
  have hcomb := ((hasSum_coeff_linear α₀ β₀ hs₀).add (hasSum_coeff_linear α₁ β₁ hs₁)).add
    (hasSum_coeff_linear α₂ β₂ hs₂)
  refine hcomb.unique (hasSum_zero.congr_fun fun n ↦ ?_)
  have hcoeff := congrArg (PowerSeries.coeff n) hps
  simp only [map_add, map_zero] at hcoeff
  rw [← add_mul, ← add_mul, hcoeff, zero_mul]

private lemma hasSum_mul_deriv_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂)
    {e z : 𝕂} (he : ∀ k : ℕ, e + k ≠ 0) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (n : 𝕂) * ordinaryHypergeometricCoefficient a b e n * z ^ n)
      (z * deriv (ordinaryHypergeometric a b e) z) := by
  have he0 : e ≠ 0 := by simpa using he 0
  rw [deriv_ordinaryHypergeometric a b he hz, ← hasSum_nat_add_iff' 1, sum_range_one,
    Nat.cast_zero, zero_mul, zero_mul, sub_zero]
  refine (((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (e + 1) hz).mul_left
    (a * b / e)).mul_left z).congr_fun fun m ↦ ?_
  have hm1 : ((m : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hcoeff : ((m : 𝕂) + 1) * ordinaryHypergeometricCoefficient a b e (m + 1) =
      a * b / e * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (e + 1) m := by
    simp only [ordinaryHypergeometricCoefficient, TauCeti.ascPochhammer_succ_eval_left,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [mul_inv, mul_inv]
    field_simp [he0, hm1]
  rw [Nat.cast_succ, pow_succ, ← mul_assoc _ (ordinaryHypergeometricCoefficient _ _ _ _),
    ← hcoeff]
  ring

end Helpers

/-! ### 1. Series and Unit-Ball Gauss Contiguous Relations -/

section SeriesContiguous

/-- **Gauss contiguous relation for formal power series** shifting `b - 1, b, b + 1` with `a, e`
fixed over any characteristic-zero field `K`. -/
theorem ordinaryHypergeometricSeries_contiguous_b {K : Type*} [Field K] [CharZero K]
    (a b : K) {e : K} (he : ∀ k : ℕ, e + k ≠ 0) :
    PowerSeries.C (b - e) * PowerSeries.mk (ordinaryHypergeometricCoefficient a (b - 1) e) +
      (PowerSeries.C (e - 2 * b) - PowerSeries.C (a - b) * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a b e) +
      PowerSeries.C b * (1 - PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a (b + 1) e) = 0 := by
  ext n
  rw [map_add, map_add, map_zero, PowerSeries.coeff_C_mul, mul_assoc (PowerSeries.C b)]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mk, coeff_zero_C_sub_C_mul_X_mul, PowerSeries.coeff_C_mul,
      coeff_zero_sub_X_mul]
    simp [ordinaryHypergeometricCoefficient]
    ring
  | succ k =>
    rw [PowerSeries.coeff_mk, coeff_succ_C_sub_C_mul_X_mul, PowerSeries.coeff_C_mul,
      coeff_succ_sub_X_mul]
    have hpe : (ascPochhammer K k).eval e ≠ 0 := ascPochhammer_eval_ne_zero_of_forall he k
    have hek : e + (k : K) ≠ 0 := he k
    have hfac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    rw [show (ascPochhammer K (k + 1)).eval (b - 1) = (b - 1) * (ascPochhammer K k).eval b by
      rw [TauCeti.ascPochhammer_succ_eval_left, sub_add_cancel]]
    simp only [ascPochhammer_succ_eval]
    rw [show b * (((((k : K) + 1) * (k ! : K))⁻¹ *
        ((ascPochhammer K k).eval a * (a + k)) *
        ((ascPochhammer K k).eval (b + 1) * (b + 1 + k)) *
        ((ascPochhammer K k).eval e * (e + k))⁻¹) -
        ((k ! : K)⁻¹ * (ascPochhammer K k).eval a * (ascPochhammer K k).eval (b + 1) *
        ((ascPochhammer K k).eval e)⁻¹)) =
      (((((k : K) + 1) * (k ! : K))⁻¹ * ((ascPochhammer K k).eval a * (a + k)) *
        ((b * (ascPochhammer K k).eval (b + 1)) * (b + 1 + k)) *
        ((ascPochhammer K k).eval e * (e + k))⁻¹) -
        ((k ! : K)⁻¹ * (ascPochhammer K k).eval a * (b * (ascPochhammer K k).eval (b + 1)) *
        ((ascPochhammer K k).eval e)⁻¹)) by ring]
    rw [ascPochhammer_eval_succ k b]
    field_simp [hpe, hek, hfac, hk1]
    ring

/-- **Gauss contiguous relation for formal power series** shifting `(a, b, e)`, `(a, b, e + 1)`,
and `(a, b + 1, e + 1)` over any characteristic-zero field `K`. -/
theorem ordinaryHypergeometricSeries_contiguous_shift_e {K : Type*} [Field K] [CharZero K]
    (a b : K) {e : K} (he : ∀ k : ℕ, e + k ≠ 0) :
    PowerSeries.C e * PowerSeries.mk (ordinaryHypergeometricCoefficient a b e) -
      PowerSeries.C (e - b) * PowerSeries.mk (ordinaryHypergeometricCoefficient a b (e + 1)) -
      PowerSeries.C b * PowerSeries.mk (ordinaryHypergeometricCoefficient a (b + 1) (e + 1)) =
      0 := by
  ext n
  rw [map_sub, map_sub, map_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hpe : (ascPochhammer K n).eval e ≠ 0 := ascPochhammer_eval_ne_zero_of_forall he n
  have hen : e + (n : K) ≠ 0 := he n
  have hfac : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [ordinaryHypergeometricCoefficient]
  rw [inv_ascPochhammer_eval_add_one he n]
  rw [show b * ((n ! : K)⁻¹ * (ascPochhammer K n).eval a * (ascPochhammer K n).eval (b + 1) *
      (e * ((ascPochhammer K n).eval e * (e + n))⁻¹)) =
    (n ! : K)⁻¹ * (ascPochhammer K n).eval a * (b * (ascPochhammer K n).eval (b + 1)) *
      (e * ((ascPochhammer K n).eval e * (e + n))⁻¹) by ring]
  rw [ascPochhammer_eval_succ n b]
  field_simp [hpe, hen, hfac]
  ring

/-- **Gauss contiguous relation for formal power series** shifting `(a, b, e)`, `(a, b - 1, e)`,
and `(a, b, e + 1)` over any characteristic-zero field `K`. -/
theorem ordinaryHypergeometricSeries_contiguous_b_sub_shift_e {K : Type*} [Field K] [CharZero K]
    (a b : K) {e : K} (he : ∀ k : ℕ, e + k ≠ 0) :
    PowerSeries.C e * (1 - PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a b e) -
      PowerSeries.C e * PowerSeries.mk (ordinaryHypergeometricCoefficient a (b - 1) e) +
      PowerSeries.C (e - a) * PowerSeries.X *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a b (e + 1)) = 0 := by
  ext n
  rw [map_add, map_sub, map_zero, mul_assoc (PowerSeries.C e), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, mul_assoc (PowerSeries.C (e - a)), PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    rw [coeff_zero_sub_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul]
    simp [ordinaryHypergeometricCoefficient]
  | succ k =>
    rw [coeff_succ_sub_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk]
    have hpe : (ascPochhammer K k).eval e ≠ 0 := ascPochhammer_eval_ne_zero_of_forall he k
    have hek : e + (k : K) ≠ 0 := he k
    have hfac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    rw [show (ascPochhammer K (k + 1)).eval (b - 1) = (b - 1) * (ascPochhammer K k).eval b by
      rw [TauCeti.ascPochhammer_succ_eval_left, sub_add_cancel]]
    simp only [ascPochhammer_succ_eval]
    rw [inv_ascPochhammer_eval_add_one he k]
    field_simp [hpe, hek, hfac, hk1]
    ring

/-- **Gauss contiguous relation for formal power series** shifting `(b - 1, e - 1)`, `(b, e)`,
and `(b + 1, e + 1)` over any characteristic-zero field `K`. -/
theorem ordinaryHypergeometricSeries_contiguous_be {K : Type*} [Field K] [CharZero K]
    (a b : K) {e : K} (he1 : ∀ k : ℕ, (e - 1) + k ≠ 0) :
    PowerSeries.C e * (PowerSeries.C (e - 1) + PowerSeries.C (b - a) * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a b e) -
      PowerSeries.C (e * (e - 1)) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a (b - 1) (e - 1)) -
      PowerSeries.C (b * (e - a)) * PowerSeries.X *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a (b + 1) (e + 1)) = 0 := by
  have he : ∀ k : ℕ, e + k ≠ 0 := fun k ↦ by
    simpa [sub_add_cancel, add_assoc, Nat.cast_succ] using he1 (k + 1)
  ext n
  rw [map_sub, map_sub, map_zero, mul_assoc (PowerSeries.C e), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, mul_assoc (PowerSeries.C (b * (e - a))), PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    rw [coeff_zero_C_add_C_mul_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul]
    simp [ordinaryHypergeometricCoefficient]
  | succ k =>
    rw [coeff_succ_C_add_C_mul_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mk]
    have hpe1 : (ascPochhammer K k).eval (e - 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall he1 k
    have he1k : (e - 1) + (k : K) ≠ 0 := he1 k
    have hek : e + (k : K) ≠ 0 := he k
    have hfac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hinv_e : ((ascPochhammer K k).eval e)⁻¹ =
        (e - 1) * ((ascPochhammer K k).eval (e - 1) * ((e - 1) + k))⁻¹ := by
      simpa only [sub_add_cancel] using inv_ascPochhammer_eval_add_one he1 k
    have hinv_e1 : ((ascPochhammer K k).eval (e + 1))⁻¹ =
        e * (e - 1) * ((ascPochhammer K k).eval (e - 1) * ((e - 1) + k) * (e + k))⁻¹ := by
      rw [inv_ascPochhammer_eval_add_one he k, mul_inv, hinv_e]
      have hne0 : (ascPochhammer K k).eval (e - 1) * ((e - 1) + k) ≠ 0 := mul_ne_zero hpe1 he1k
      field_simp [hne0, hek]
    have hinv_e_succ : ((ascPochhammer K (k + 1)).eval e)⁻¹ =
        (e - 1) * ((ascPochhammer K k).eval (e - 1) * ((e - 1) + k) * (e + k))⁻¹ := by
      rw [ascPochhammer_succ_eval, mul_inv, hinv_e]
      have hne0 : (ascPochhammer K k).eval (e - 1) * ((e - 1) + k) ≠ 0 := mul_ne_zero hpe1 he1k
      field_simp [hne0, hek]
    simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    rw [show (ascPochhammer K (k + 1)).eval (b - 1) = (b - 1) * (ascPochhammer K k).eval b by
      rw [TauCeti.ascPochhammer_succ_eval_left, sub_add_cancel]]
    rw [hinv_e_succ, hinv_e, hinv_e1]
    simp only [ascPochhammer_succ_eval]
    rw [show b * (e - a) * ((k ! : K)⁻¹ * (ascPochhammer K k).eval a *
        (ascPochhammer K k).eval (b + 1) * (e * (e - 1) *
          ((ascPochhammer K k).eval (e - 1) * ((e - 1) + k) * (e + k))⁻¹)) =
      (e - a) * ((k ! : K)⁻¹ * (ascPochhammer K k).eval a *
        (b * (ascPochhammer K k).eval (b + 1)) * (e * (e - 1) *
          ((ascPochhammer K k).eval (e - 1) * ((e - 1) + k) * (e + k))⁻¹)) by ring]
    rw [ascPochhammer_eval_succ k b]
    field_simp [hpe1, he1k, hek, hfac, hk1]
    ring

section UnitBall

variable {𝕂 : Type*} [RCLike 𝕂]

/-- **Unit-ball Gauss contiguous relation** shifting `b - 1, b, b + 1` with `a, e` fixed:
`(b - e) * ₂F₁(a, b - 1; e; z) + (e - 2 * b - (a - b) * z) * ₂F₁(a, b; e; z)`
`+ b * (1 - z) * ₂F₁(a, b + 1; e; z) = 0`. -/
theorem ordinaryHypergeometric_contiguous_b (a b : 𝕂) {e z : 𝕂} (he : ∀ k : ℕ, e + k ≠ 0)
    (hz : ‖z‖ < 1) :
    (b - e) * ordinaryHypergeometric a (b - 1) e z +
      (e - 2 * b - (a - b) * z) * ordinaryHypergeometric a b e z +
      b * (1 - z) * ordinaryHypergeometric a (b + 1) e z = 0 := by
  have hps : (PowerSeries.C (b - e) + PowerSeries.C 0 * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a (b - 1) e) +
      (PowerSeries.C (e - 2 * b) + PowerSeries.C (-(a - b)) * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a b e) +
      (PowerSeries.C b + PowerSeries.C (-b) * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a (b + 1) e) = 0 := by
    convert ordinaryHypergeometricSeries_contiguous_b a b he using 1
    simp only [map_zero, map_neg, zero_mul, add_zero, sub_eq_add_neg, neg_mul]
    ring
  have hres := sum_three_linear_eq_zero_of_powerSeries hps
    (hasSum_ordinaryHypergeometric a (b - 1) e hz)
    (hasSum_ordinaryHypergeometric a b e hz)
    (hasSum_ordinaryHypergeometric a (b + 1) e hz)
  linear_combination hres

/-- **Unit-ball Gauss contiguous relation** shifting `(a, b, e)`, `(a, b, e + 1)`, and
`(a, b + 1, e + 1)`. -/
theorem ordinaryHypergeometric_contiguous_shift_e (a b : 𝕂) {e z : 𝕂} (he : ∀ k : ℕ, e + k ≠ 0)
    (hz : ‖z‖ < 1) :
    e * ordinaryHypergeometric a b e z -
      (e - b) * ordinaryHypergeometric a b (e + 1) z -
      b * ordinaryHypergeometric a (b + 1) (e + 1) z = 0 := by
  have hps : (PowerSeries.C e + PowerSeries.C 0 * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a b e) +
      (PowerSeries.C (-(e - b)) + PowerSeries.C 0 * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a b (e + 1)) +
      (PowerSeries.C (-b) + PowerSeries.C 0 * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a (b + 1) (e + 1)) = 0 := by
    convert ordinaryHypergeometricSeries_contiguous_shift_e a b he using 1
    simp only [map_zero, map_neg, zero_mul, add_zero, sub_eq_add_neg, neg_mul]
  have hres := sum_three_linear_eq_zero_of_powerSeries hps
    (hasSum_ordinaryHypergeometric a b e hz)
    (hasSum_ordinaryHypergeometric a b (e + 1) hz)
    (hasSum_ordinaryHypergeometric a (b + 1) (e + 1) hz)
  linear_combination hres

/-- **Unit-ball Gauss contiguous relation** shifting `(a, b, e)`, `(a, b - 1, e)`, and
`(a, b, e + 1)`. -/
theorem ordinaryHypergeometric_contiguous_b_sub_shift_e (a b : 𝕂) {e z : 𝕂}
    (he : ∀ k : ℕ, e + k ≠ 0) (hz : ‖z‖ < 1) :
    e * (1 - z) * ordinaryHypergeometric a b e z -
      e * ordinaryHypergeometric a (b - 1) e z +
      (e - a) * z * ordinaryHypergeometric a b (e + 1) z = 0 := by
  have hps : (PowerSeries.C e + PowerSeries.C (-e) * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a b e) +
      (PowerSeries.C (-e) + PowerSeries.C 0 * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a (b - 1) e) +
      (PowerSeries.C 0 + PowerSeries.C (e - a) * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a b (e + 1)) = 0 := by
    convert ordinaryHypergeometricSeries_contiguous_b_sub_shift_e a b he using 1
    simp only [map_zero, map_neg, zero_mul, zero_add, add_zero, sub_eq_add_neg, neg_mul]
    ring
  have hres := sum_three_linear_eq_zero_of_powerSeries hps
    (hasSum_ordinaryHypergeometric a b e hz)
    (hasSum_ordinaryHypergeometric a (b - 1) e hz)
    (hasSum_ordinaryHypergeometric a b (e + 1) hz)
  linear_combination hres

/-- **Unit-ball Gauss contiguous relation** shifting `(b - 1, e - 1)`, `(b, e)`, and
`(b + 1, e + 1)`. -/
theorem ordinaryHypergeometric_contiguous_be (a b : 𝕂) {e z : 𝕂}
    (he1 : ∀ k : ℕ, (e - 1) + k ≠ 0) (hz : ‖z‖ < 1) :
    e * ((e - 1) + (b - a) * z) * ordinaryHypergeometric a b e z -
      e * (e - 1) * ordinaryHypergeometric a (b - 1) (e - 1) z -
      b * (e - a) * z * ordinaryHypergeometric a (b + 1) (e + 1) z = 0 := by
  have hps : (PowerSeries.C (e * (e - 1)) + PowerSeries.C (e * (b - a)) * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a b e) +
      (PowerSeries.C (-(e * (e - 1))) + PowerSeries.C 0 * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a (b - 1) (e - 1)) +
      (PowerSeries.C 0 + PowerSeries.C (-(b * (e - a))) * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient a (b + 1) (e + 1)) = 0 := by
    convert ordinaryHypergeometricSeries_contiguous_be a b he1 using 1
    simp only [map_zero, map_neg, map_mul, zero_mul, zero_add, add_zero, sub_eq_add_neg, neg_mul]
    ring
  have hres := sum_three_linear_eq_zero_of_powerSeries hps
    (hasSum_ordinaryHypergeometric a b e hz)
    (hasSum_ordinaryHypergeometric a (b - 1) (e - 1) hz)
    (hasSum_ordinaryHypergeometric a (b + 1) (e + 1) hz)
  linear_combination hres

end UnitBall

end SeriesContiguous

/-! ### 2. First-Order Derivative Contiguous Relations -/

section DerivContiguous

variable {𝕂 : Type*} [RCLike 𝕂]

/-- Polynomial-multiplier first-order derivative shift in the second parameter on `‖z‖ < 1`:
`z * deriv (₂F₁ a b e) z = b * (₂F₁ a (b + 1) e z - ₂F₁ a b e z)`. -/
theorem mul_deriv_ordinaryHypergeometric_eq_mul_sub (a b : 𝕂) {e z : 𝕂}
    (he : ∀ k : ℕ, e + k ≠ 0) (hz : ‖z‖ < 1) :
    z * deriv (ordinaryHypergeometric a b e) z =
      b * (ordinaryHypergeometric a (b + 1) e z - ordinaryHypergeometric a b e z) := by
  have h := ordinaryHypergeometric_add_one_second_eq a b he hz
  linear_combination h

/-- `HasDerivAt` contiguous shift in the second parameter for `z ≠ 0` and `‖z‖ < 1`:
`HasDerivAt (₂F₁ a b e) (b / z * (₂F₁ a (b + 1) e z - ₂F₁ a b e z)) z`. -/
theorem hasDerivAt_ordinaryHypergeometric_mul_sub (a b : 𝕂) {e z : 𝕂}
    (he : ∀ k : ℕ, e + k ≠ 0) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    HasDerivAt (ordinaryHypergeometric a b e)
      (b / z * (ordinaryHypergeometric a (b + 1) e z - ordinaryHypergeometric a b e z)) z := by
  have hd := hasDerivAt_ordinaryHypergeometric a b he hz
  have hmul := mul_deriv_ordinaryHypergeometric_eq_mul_sub a b he hz
  rw [hd.deriv] at hmul
  have heq : a * b / e * ordinaryHypergeometric (a + 1) (b + 1) (e + 1) z =
      b / z * (ordinaryHypergeometric a (b + 1) e z - ordinaryHypergeometric a b e z) := by
    field_simp [hz0]
    linear_combination hmul
  exact heq ▸ hd

/-- First-order derivative contiguous relation shifting `q` to `q + 1`:
`z * (1 - z) * deriv (₂F₁ p (q + 1) r) z =`
`(r - q - 1) * ₂F₁ p q r z + ((q + 1 - r) + p * z) * ₂F₁ p (q + 1) r z`. -/
theorem mul_one_sub_deriv_ordinaryHypergeometric_shift_b (p q : 𝕂) {r z : 𝕂}
    (hr : ∀ k : ℕ, r + k ≠ 0) (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (ordinaryHypergeometric p (q + 1) r) z =
      (r - q - 1) * ordinaryHypergeometric p q r z +
        ((q + 1 - r) + p * z) * ordinaryHypergeometric p (q + 1) r z := by
  have hcont := ordinaryHypergeometric_contiguous_b p (q + 1) hr hz
  have hderiv := ordinaryHypergeometric_add_one_second_eq p (q + 1) hr hz
  rw [add_sub_cancel_right] at hcont
  linear_combination (1 - z) * hderiv + hcont

/-- First-order derivative contiguous relation shifting `(p, r)` to `(p + 1, r + 1)`:
`(1 - z) * deriv (₂F₁ p q r) z = p * ₂F₁ p q r z - (p * (r - q) / r) * ₂F₁ (p + 1) q (r + 1) z`. -/
theorem one_sub_deriv_ordinaryHypergeometric_shift_ae (p q : 𝕂) {r z : 𝕂}
    (hr : ∀ k : ℕ, r + k ≠ 0) (hz : ‖z‖ < 1) :
    (1 - z) * deriv (ordinaryHypergeometric p q r) z =
      p * ordinaryHypergeometric p q r z -
        (p * (r - q) / r) * ordinaryHypergeometric (p + 1) q (r + 1) z := by
  have hr0 : r ≠ 0 := by simpa using hr 0
  have hps : (PowerSeries.C (p * q / r) + PowerSeries.C (-(p * q / r)) * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient (p + 1) (q + 1) (r + 1)) +
      (PowerSeries.C (-p) + PowerSeries.C 0 * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient p q r) +
      (PowerSeries.C (p * (r - q) / r) + PowerSeries.C 0 * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient (p + 1) q (r + 1)) = 0 := by
    ext n
    rw [map_add, map_add]
    cases n with
    | zero =>
      rw [coeff_zero_C_add_C_mul_X_mul, coeff_zero_C_add_C_mul_X_mul,
        coeff_zero_C_add_C_mul_X_mul, map_zero]
      simp only [ordinaryHypergeometricCoefficient, ascPochhammer_zero, Polynomial.eval_one,
        Nat.factorial_zero, Nat.cast_one, inv_one, mul_one]
      field_simp [hr0]
      ring
    | succ k =>
      rw [coeff_succ_C_add_C_mul_X_mul, coeff_succ_C_add_C_mul_X_mul,
        coeff_succ_C_add_C_mul_X_mul, map_zero]
      simp only [zero_mul, add_zero]
      have hpr : (ascPochhammer 𝕂 k).eval r ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hr k
      have hrk : r + (k : 𝕂) ≠ 0 := hr k
      have hrk1 : r + 1 + (k : 𝕂) ≠ 0 := forall_add_one_ne_zero hr k
      have hfac : (k ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hk1 : (k : 𝕂) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hp_succ : p * (ascPochhammer 𝕂 (k + 1)).eval (p + 1) =
          (ascPochhammer 𝕂 k).eval p * (p + k) * (p + 1 + k) := by
        rw [ascPochhammer_succ_eval, ← mul_assoc, ascPochhammer_eval_succ]
      have hq_succ : q * (ascPochhammer 𝕂 (k + 1)).eval (q + 1) =
          (ascPochhammer 𝕂 k).eval q * (q + k) * (q + 1 + k) := by
        rw [ascPochhammer_succ_eval, ← mul_assoc, ascPochhammer_eval_succ]
      have hr_succ : ((ascPochhammer 𝕂 (k + 1)).eval (r + 1))⁻¹ =
          r * ((ascPochhammer 𝕂 k).eval r * (r + k) * (r + 1 + k))⁻¹ := by
        rw [ascPochhammer_succ_eval, mul_inv, inv_ascPochhammer_eval_add_one hr k]
        field_simp [hrk, hpr, hrk1]
      simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      rw [hr_succ, inv_ascPochhammer_eval_add_one hr k]
      rw [show p * q / r * (((((k : 𝕂) + 1) * (k ! : 𝕂))⁻¹ *
          (ascPochhammer 𝕂 (k + 1)).eval (p + 1) * (ascPochhammer 𝕂 (k + 1)).eval (q + 1) *
          (r * ((ascPochhammer 𝕂 k).eval r * (r + k) * (r + 1 + k))⁻¹))) =
        ((((k : 𝕂) + 1) * (k ! : 𝕂))⁻¹ * (p * (ascPochhammer 𝕂 (k + 1)).eval (p + 1)) *
          (q * (ascPochhammer 𝕂 (k + 1)).eval (q + 1)) *
          ((ascPochhammer 𝕂 k).eval r * (r + k) * (r + 1 + k))⁻¹) by field_simp [hr0]]
      rw [show -(p * q / r) * ((k ! : 𝕂)⁻¹ * (ascPochhammer 𝕂 k).eval (p + 1) *
          (ascPochhammer 𝕂 k).eval (q + 1) *
          (r * ((ascPochhammer 𝕂 k).eval r * (r + k))⁻¹)) =
        -((k ! : 𝕂)⁻¹ * (p * (ascPochhammer 𝕂 k).eval (p + 1)) *
          (q * (ascPochhammer 𝕂 k).eval (q + 1)) *
          ((ascPochhammer 𝕂 k).eval r * (r + k))⁻¹) by field_simp [hr0]]
      rw [show p * (r - q) / r * (((((k : 𝕂) + 1) * (k ! : 𝕂))⁻¹ *
          (ascPochhammer 𝕂 (k + 1)).eval (p + 1) * (ascPochhammer 𝕂 (k + 1)).eval q *
          (r * ((ascPochhammer 𝕂 k).eval r * (r + k) * (r + 1 + k))⁻¹))) =
        (r - q) * (((((k : 𝕂) + 1) * (k ! : 𝕂))⁻¹ * (p * (ascPochhammer 𝕂 (k + 1)).eval (p + 1)) *
          (ascPochhammer 𝕂 (k + 1)).eval q *
          ((ascPochhammer 𝕂 k).eval r * (r + k) * (r + 1 + k))⁻¹)) by field_simp [hr0]]
      rw [hp_succ, hq_succ, ascPochhammer_eval_succ k p, ascPochhammer_eval_succ k q]
      simp only [ascPochhammer_succ_eval]
      field_simp [hr0, hpr, hrk, hrk1, hfac, hk1]
      ring
  have hres := sum_three_linear_eq_zero_of_powerSeries hps
    (hasSum_ordinaryHypergeometric (p + 1) (q + 1) (r + 1) hz)
    (hasSum_ordinaryHypergeometric p q r hz)
    (hasSum_ordinaryHypergeometric (p + 1) q (r + 1) hz)
  rw [deriv_ordinaryHypergeometric p q hr hz]
  linear_combination hres

/-- First-order derivative contiguous relation for the `(p + 1, r + 1)`-shifted function:
`z * (1 - z) * deriv (₂F₁ (p + 1) q (r + 1)) z =`
`r * ₂F₁ p q r z - (r - q * z) * ₂F₁ (p + 1) q (r + 1) z`. -/
theorem mul_one_sub_deriv_ordinaryHypergeometric_shift_ae_succ (p q : 𝕂) {r z : 𝕂}
    (hr : ∀ k : ℕ, r + k ≠ 0) (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (ordinaryHypergeometric (p + 1) q (r + 1)) z =
      r * ordinaryHypergeometric p q r z -
        (r - q * z) * ordinaryHypergeometric (p + 1) q (r + 1) z := by
  have hr1 : ∀ k : ℕ, (r + 1) + k ≠ 0 := forall_add_one_ne_zero hr
  have hd_sum := hasSum_mul_deriv_ordinaryHypergeometric (p + 1) q hr1 hz
  let d : ℕ → 𝕂 := fun n ↦ (n : 𝕂) * ordinaryHypergeometricCoefficient (p + 1) q (r + 1) n
  have hps : (PowerSeries.C 1 + PowerSeries.C (-1) * PowerSeries.X) * PowerSeries.mk d +
      (PowerSeries.C (-r) + PowerSeries.C 0 * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient p q r) +
      (PowerSeries.C r + PowerSeries.C (-q) * PowerSeries.X) *
        PowerSeries.mk (ordinaryHypergeometricCoefficient (p + 1) q (r + 1)) = 0 := by
    ext n
    rw [map_add, map_add]
    cases n with
    | zero =>
      rw [coeff_zero_C_add_C_mul_X_mul, coeff_zero_C_add_C_mul_X_mul,
        coeff_zero_C_add_C_mul_X_mul, map_zero]
      simp [d, ordinaryHypergeometricCoefficient]
    | succ k =>
      rw [coeff_succ_C_add_C_mul_X_mul, coeff_succ_C_add_C_mul_X_mul,
        coeff_succ_C_add_C_mul_X_mul, map_zero]
      simp only [zero_mul, add_zero]
      have hpr : (ascPochhammer 𝕂 k).eval r ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hr k
      have hrk : r + (k : 𝕂) ≠ 0 := hr k
      have hrk1 : r + 1 + (k : 𝕂) ≠ 0 := forall_add_one_ne_zero hr k
      have hfac : (k ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hk1 : (k : 𝕂) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hr_succ : ((ascPochhammer 𝕂 (k + 1)).eval (r + 1))⁻¹ =
          r * ((ascPochhammer 𝕂 k).eval r * (r + k) * (r + 1 + k))⁻¹ := by
        rw [ascPochhammer_succ_eval, mul_inv, inv_ascPochhammer_eval_add_one hr k]
        field_simp [hpr, hrk, hrk1]
      have hp_base : (ascPochhammer 𝕂 (k + 1)).eval p =
          p * (ascPochhammer 𝕂 k).eval (p + 1) :=
        TauCeti.ascPochhammer_succ_eval_left k p
      simp only [d, ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      rw [hr_succ, inv_ascPochhammer_eval_add_one hr k, hp_base]
      simp only [ascPochhammer_succ_eval]
      field_simp [hpr, hrk, hrk1, hfac, hk1]
      ring
  have hres := sum_three_linear_eq_zero_of_powerSeries hps hd_sum
    (hasSum_ordinaryHypergeometric p q r hz)
    (hasSum_ordinaryHypergeometric (p + 1) q (r + 1) hz)
  linear_combination hres

end DerivContiguous

/-! ### 3. Bilinear Wronskian Identities for `₂F₁` -/

section BilinearWronskian

variable {𝕂 : Type*} [RCLike 𝕂]

/-- **First bilinear Wronskian identity for `₂F₁`** on `‖z‖ < 1` when `r + k ≠ 0` and
`(1 - r) + k ≠ 0` for all `k : ℕ`:
`₂F₁(p, q; r; z) * ₂F₁(-p, 1 - q; 1 - r; z)`
`- (p * (r - q) / (r * (r - 1))) * z * ₂F₁(p + 1, q; r + 1; z) *`
`₂F₁(1 - p, 1 - q; 2 - r; z) = 1`. -/
theorem ordinaryHypergeometric_wronskian_shift_ae (p q : 𝕂) {r z : 𝕂}
    (hr : ∀ k : ℕ, r + k ≠ 0) (hr1 : ∀ k : ℕ, (1 - r) + k ≠ 0) (hz : ‖z‖ < 1) :
    ordinaryHypergeometric p q r z * ordinaryHypergeometric (-p) (1 - q) (1 - r) z -
      (p * (r - q) / (r * (r - 1))) * z * ordinaryHypergeometric (p + 1) q (r + 1) z *
        ordinaryHypergeometric (1 - p) (1 - q) (2 - r) z = 1 := by
  let f1 : 𝕂 → 𝕂 := ordinaryHypergeometric p q r
  let f2 : 𝕂 → 𝕂 := ordinaryHypergeometric (-p) (1 - q) (1 - r)
  let g1 : 𝕂 → 𝕂 := ordinaryHypergeometric (p + 1) q (r + 1)
  let g2 : 𝕂 → 𝕂 := ordinaryHypergeometric (1 - p) (1 - q) (2 - r)
  let c : 𝕂 := p * (r - q) / (r * (r - 1))
  let W : 𝕂 → 𝕂 := fun w ↦ f1 w * f2 w - c * w * g1 w * g2 w
  have hr_succ : ∀ k : ℕ, (r + 1) + k ≠ 0 := forall_add_one_ne_zero hr
  have hr2 : ∀ k : ℕ, (2 - r) + k ≠ 0 := fun k ↦ by
    simpa only [show (2 - r) + (k : 𝕂) = (1 - r) + ((k + 1 : ℕ) : 𝕂) by push_cast; ring] using
      hr1 (k + 1)
  have hr0 : r ≠ 0 := by simpa using hr 0
  have hr10' : 1 - r ≠ 0 := by simpa using hr1 0
  have hr10 : r - 1 ≠ 0 := fun h ↦ hr10' (by linear_combination -h)
  have hW_diff : ∀ w ∈ Metric.ball (0 : 𝕂) 1,
      HasDerivAt W
        (deriv f1 w * f2 w + f1 w * deriv f2 w -
          c * (g1 w * g2 w + w * (deriv g1 w * g2 w + g1 w * deriv g2 w))) w := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hf1 := hasDerivAt_ordinaryHypergeometric p q hr hw
    have hf2 := hasDerivAt_ordinaryHypergeometric (-p) (1 - q) hr1 hw
    have hg1 := hasDerivAt_ordinaryHypergeometric (p + 1) q hr_succ hw
    have hg2 := hasDerivAt_ordinaryHypergeometric (1 - p) (1 - q) hr2 hw
    rw [← hf1.deriv] at hf1; rw [← hf2.deriv] at hf2
    rw [← hg1.deriv] at hg1; rw [← hg2.deriv] at hg2
    have hprod : HasDerivAt (fun t ↦ c * t * g1 t * g2 t)
        (c * (g1 w * g2 w + w * (deriv g1 w * g2 w + g1 w * deriv g2 w))) w := by
      have hid := (hasDerivAt_id w).const_mul c
      have h12 := hid.mul (hg1.mul hg2)
      refine (h12.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp only [Pi.mul_apply, id_eq]; ring)).congr_deriv
        (by simp only [Pi.mul_apply, id_eq]; ring)
    exact (hf1.mul hf2).sub hprod
  have hW_deriv_zero : (Metric.ball (0 : 𝕂) 1).EqOn (deriv W) 0 := by
    intro w hw
    have hw_norm : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have h1w : 1 - w ≠ 0 := by
      intro h
      have hw1 : w = 1 := by linear_combination -h
      rw [hw1, norm_one] at hw_norm
      linarith
    have h1 := one_sub_deriv_ordinaryHypergeometric_shift_ae p q hr hw_norm
    have h2 : (1 - w) * deriv f2 w =
        -p * f2 w + (p * (r - q) / (r - 1)) * g2 w := by
      have h := one_sub_deriv_ordinaryHypergeometric_shift_ae (-p) (1 - q) hr1 hw_norm
      rw [show (-p : 𝕂) + 1 = 1 - p by ring, show (1 - r : 𝕂) + 1 = 2 - r by ring] at h
      have hcoeff : -(-p * (1 - r - (1 - q)) / (1 - r)) = p * (r - q) / (r - 1) := by
        field_simp [hr10, hr10']
        ring
      linear_combination h + g2 w * hcoeff
    have h3 : w * (1 - w) * deriv g1 w = r * f1 w - (r - q * w) * g1 w :=
      mul_one_sub_deriv_ordinaryHypergeometric_shift_ae_succ p q hr hw_norm
    have h4 : w * (1 - w) * deriv g2 w =
        (1 - r) * f2 w - ((1 - r) - (1 - q) * w) * g2 w := by
      have h := mul_one_sub_deriv_ordinaryHypergeometric_shift_ae_succ (-p) (1 - q) hr1 hw_norm
      simpa only [show (-p : 𝕂) + 1 = 1 - p by ring, show (1 - r : 𝕂) + 1 = 2 - r by ring] using h
    have hmul : (1 - w) * deriv W w = 0 := by
      rw [(hW_diff w hw).deriv]
      have hc1 : c * (r - 1) = p * (r - q) / r := by dsimp only [c]; field_simp [hr0, hr10]
      have hc2 : c * r = p * (r - q) / (r - 1) := by dsimp only [c]; field_simp [hr0, hr10]
      linear_combination f2 w * h1 + f1 w * h2 - c * g2 w * h3 - c * g1 w * h4 +
        g1 w * f2 w * hc1 - f1 w * g2 w * hc2
    exact (mul_eq_zero.mp hmul).resolve_left h1w
  have hconst := (Metric.isOpen_ball (x := (0 : 𝕂)) (ε := 1)).is_const_of_deriv_eq_zero
    (convex_ball (0 : 𝕂) 1).isPreconnected
    (fun w hw ↦ (hW_diff w hw).differentiableAt.differentiableWithinAt)
    hW_deriv_zero
    (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    (Metric.mem_ball_self zero_lt_one)
  have hW0 : W 0 = 1 := by simp [W, f1, f2]
  exact hconst.trans hW0

/-- **Second bilinear Wronskian identity for `₂F₁`** on `‖z‖ < 1` when `r + k ≠ 0` and
`(2 - r) + k ≠ 0` for all `k : ℕ`:
`(q - r + 1) * ₂F₁(p, q; r; z) * ₂F₁(1 - p, -q; 2 - r; z)`
`- q * (1 - z) * ₂F₁(p, q + 1; r; z) * ₂F₁(1 - p, 1 - q; 2 - r; z) = 1 - r`. -/
theorem ordinaryHypergeometric_wronskian_shift_b (p q : 𝕂) {r z : 𝕂}
    (hr : ∀ k : ℕ, r + k ≠ 0) (hr2 : ∀ k : ℕ, (2 - r) + k ≠ 0) (hz : ‖z‖ < 1) :
    (q - r + 1) * ordinaryHypergeometric p q r z *
        ordinaryHypergeometric (1 - p) (-q) (2 - r) z -
      q * (1 - z) * ordinaryHypergeometric p (q + 1) r z *
        ordinaryHypergeometric (1 - p) (1 - q) (2 - r) z = 1 - r := by
  let a1 : 𝕂 → 𝕂 := ordinaryHypergeometric p q r
  let a2 : 𝕂 → 𝕂 := ordinaryHypergeometric (1 - p) (-q) (2 - r)
  let b1 : 𝕂 → 𝕂 := ordinaryHypergeometric p (q + 1) r
  let b2 : 𝕂 → 𝕂 := ordinaryHypergeometric (1 - p) (1 - q) (2 - r)
  let V : 𝕂 → 𝕂 := fun w ↦ (q - r + 1) * a1 w * a2 w - q * (1 - w) * b1 w * b2 w
  have hr0 : r ≠ 0 := by simpa using hr 0
  have hr20 : 2 - r ≠ 0 := by simpa using hr2 0
  have hV_diff : ∀ w ∈ Metric.ball (0 : 𝕂) 1,
      HasDerivAt V
        ((q - r + 1) * (deriv a1 w * a2 w + a1 w * deriv a2 w) +
          q * b1 w * b2 w - q * (1 - w) * (deriv b1 w * b2 w + b1 w * deriv b2 w)) w := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have ha1 := hasDerivAt_ordinaryHypergeometric p q hr hw
    have ha2 := hasDerivAt_ordinaryHypergeometric (1 - p) (-q) hr2 hw
    have hb1 := hasDerivAt_ordinaryHypergeometric p (q + 1) hr hw
    have hb2 := hasDerivAt_ordinaryHypergeometric (1 - p) (1 - q) hr2 hw
    rw [← ha1.deriv] at ha1; rw [← ha2.deriv] at ha2
    rw [← hb1.deriv] at hb1; rw [← hb2.deriv] at hb2
    have hprod1 : HasDerivAt (fun t ↦ (q - r + 1) * a1 t * a2 t)
        ((q - r + 1) * (deriv a1 w * a2 w + a1 w * deriv a2 w)) w := by
      have h := (ha1.const_mul (q - r + 1)).mul ha2
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp only [Pi.mul_apply]; ring)).congr_deriv (by ring)
    have hprod2 : HasDerivAt (fun t ↦ q * (1 - t) * b1 t * b2 t)
        (-q * b1 w * b2 w + q * (1 - w) * (deriv b1 w * b2 w + b1 w * deriv b2 w)) w := by
      have hlin : HasDerivAt (fun t : 𝕂 ↦ q * (1 - t)) (-q) w := by
        simpa using ((hasDerivAt_const w (1 : 𝕂)).sub (hasDerivAt_id w)).const_mul q
      have h := hlin.mul (hb1.mul hb2)
      refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        simp only [Pi.mul_apply]; ring)).congr_deriv
        (by simp only [Pi.mul_apply]; ring)
    exact (hprod1.sub hprod2).congr_deriv (by ring)
  have hV_deriv_zero : (Metric.ball (0 : 𝕂) 1).EqOn (deriv V) 0 := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [(hV_diff 0 hw).deriv]
      have ha10 : deriv a1 0 = p * q / r := by
        simpa [a1] using deriv_ordinaryHypergeometric p q hr (z := 0) (by norm_num)
      have ha20 : deriv a2 0 = (1 - p) * (-q) / (2 - r) := by
        simpa [a2] using deriv_ordinaryHypergeometric (1 - p) (-q) hr2 (z := 0) (by norm_num)
      have hb10 : deriv b1 0 = p * (q + 1) / r := by
        simpa [b1] using deriv_ordinaryHypergeometric p (q + 1) hr (z := 0) (by norm_num)
      have hb20 : deriv b2 0 = (1 - p) * (1 - q) / (2 - r) := by
        simpa [b2] using deriv_ordinaryHypergeometric (1 - p) (1 - q) hr2 (z := 0) (by norm_num)
      rw [ha10, ha20, hb10, hb20]
      simp only [a1, a2, b1, b2, ordinaryHypergeometric_zero, sub_zero, mul_one, one_mul,
        Pi.zero_apply]
      field_simp [hr0, hr20]
      ring
    · have hw_norm : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have h1w : 1 - w ≠ 0 := by
        intro h
        have hw1 : w = 1 := by linear_combination -h
        rw [hw1, norm_one] at hw_norm
        linarith
      have h1 : w * deriv a1 w = q * (b1 w - a1 w) :=
        mul_deriv_ordinaryHypergeometric_eq_mul_sub p q hr hw_norm
      have h2 : w * deriv a2 w = -q * (b2 w - a2 w) := by
        have h := mul_deriv_ordinaryHypergeometric_eq_mul_sub (1 - p) (-q) hr2 hw_norm
        simpa only [show (-q : 𝕂) + 1 = 1 - q by ring] using h
      have h3 : w * (1 - w) * deriv b1 w = (r - q - 1) * a1 w + ((q + 1 - r) + p * w) * b1 w :=
        mul_one_sub_deriv_ordinaryHypergeometric_shift_b p q hr hw_norm
      have h4 : w * (1 - w) * deriv b2 w =
          (q - r + 1) * a2 w + ((r - q - 1) + (1 - p) * w) * b2 w := by
        have h := mul_one_sub_deriv_ordinaryHypergeometric_shift_b (1 - p) (-q) hr2 hw_norm
        simpa only [show (-q : 𝕂) + 1 = 1 - q by ring,
          show (2 - r : 𝕂) - (-q) - 1 = q - r + 1 by ring,
          show (1 - q : 𝕂) - (2 - r) = r - q - 1 by ring] using h
      have hmul : w * (1 - w) * deriv V w = 0 := by
        rw [(hV_diff w hw).deriv]
        linear_combination (q - r + 1) * (1 - w) * a2 w * h1 +
          (q - r + 1) * (1 - w) * a1 w * h2 - q * (1 - w) * b2 w * h3 -
          q * (1 - w) * b1 w * h4
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hw0 h1w)
  have hconst := (Metric.isOpen_ball (x := (0 : 𝕂)) (ε := 1)).is_const_of_deriv_eq_zero
    (convex_ball (0 : 𝕂) 1).isPreconnected
    (fun w hw ↦ (hV_diff w hw).differentiableAt.differentiableWithinAt)
    hV_deriv_zero
    (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    (Metric.mem_ball_self zero_lt_one)
  have hV0 : V 0 = 1 - r := by simp [V, a1, a2, b1, b2]; ring
  exact hconst.trans hV0

end BilinearWronskian

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

private lemma ordinaryHypergeometric_neg_one {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (b c z : K) :
    ordinaryHypergeometric (-1 : K) b c z = 1 - b / c * z := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_sum (s := range 2)]
  · simp [sum_range_succ, div_eq_mul_inv]
    ring
  · intro n hn
    have hlt : 1 < n := by rw [mem_range, not_lt] at hn; omega
    have h0 : (ascPochhammer K n).eval (-1 : K) = 0 :=
      (ascPochhammer_eval_eq_zero_iff n (-1 : K)).mpr ⟨1, hlt, by norm_num⟩
    simp [h0]

private lemma ordinaryHypergeometric_neg_one_right {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (a c z : K) :
    ordinaryHypergeometric a (-1 : K) c z = 1 - a / c * z := by
  rw [ordinaryHypergeometric_symm]
  exact ordinaryHypergeometric_neg_one a c z

/-- Concrete non-vacuity witness on `ℂ` for `ordinaryHypergeometric_contiguous_be` at
`(a, b, e, z) = (-1, 2, 3, 1/2)`: the non-resonance hypothesis and ball condition hold, the three
shifted `₂F₁` terms evaluate to `2/3`, `3/4`, `5/8`, and the identity cancels to `0`. -/
theorem ordinaryHypergeometric_contiguous_be_witness :
    (∀ k : ℕ, ((3 : ℂ) - 1) + k ≠ 0) ∧
      ‖(1 / 2 : ℂ)‖ < 1 ∧
      ordinaryHypergeometric (-1 : ℂ) 2 3 (1 / 2 : ℂ) = 2 / 3 ∧
      ordinaryHypergeometric (-1 : ℂ) (2 - 1) (3 - 1) (1 / 2 : ℂ) = 3 / 4 ∧
      ordinaryHypergeometric (-1 : ℂ) (2 + 1) (3 + 1) (1 / 2 : ℂ) = 5 / 8 ∧
      (3 : ℂ) * ((3 - 1) + (2 - (-1)) * (1 / 2 : ℂ)) *
          ordinaryHypergeometric (-1 : ℂ) 2 3 (1 / 2 : ℂ) -
        3 * (3 - 1) * ordinaryHypergeometric (-1 : ℂ) (2 - 1) (3 - 1) (1 / 2 : ℂ) -
        2 * (3 - (-1)) * (1 / 2 : ℂ) *
          ordinaryHypergeometric (-1 : ℂ) (2 + 1) (3 + 1) (1 / 2 : ℂ) = 0 := by
  have he1 : ∀ k : ℕ, ((3 : ℂ) - 1) + k ≠ 0 := by
    intro k hk
    have hre := congrArg Complex.re hk
    norm_num at hre
    linarith
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hv1 : ordinaryHypergeometric (-1 : ℂ) 2 3 (1 / 2 : ℂ) = 2 / 3 := by
    rw [ordinaryHypergeometric_neg_one]; norm_num
  have hv2 : ordinaryHypergeometric (-1 : ℂ) (2 - 1) (3 - 1) (1 / 2 : ℂ) = 3 / 4 := by
    rw [ordinaryHypergeometric_neg_one]; norm_num
  have hv3 : ordinaryHypergeometric (-1 : ℂ) (2 + 1) (3 + 1) (1 / 2 : ℂ) = 5 / 8 := by
    rw [ordinaryHypergeometric_neg_one]; norm_num
  refine ⟨he1, hz, hv1, hv2, hv3, ?_⟩
  exact ordinaryHypergeometric_contiguous_be (-1 : ℂ) 2 he1 hz

/-- Concrete non-vacuity witness on `ℂ` for `ordinaryHypergeometric_wronskian_shift_ae` and
`ordinaryHypergeometric_wronskian_shift_b` at `(p, q, r, z) = (-1, 1, 3/2, 1/2)`: all three
non-resonance families and `‖z‖ < 1` hold jointly, the nontrivial factors evaluate to `2/3`, `-1`,
and `1/3`, and the two Wronskian relations equal `1` and `-1/2 = 1 - 3/2`. -/
theorem ordinaryHypergeometric_wronskian_witness :
    (∀ k : ℕ, (3 / 2 : ℂ) + k ≠ 0) ∧
      (∀ k : ℕ, (1 - (3 / 2 : ℂ)) + k ≠ 0) ∧
      (∀ k : ℕ, (2 - (3 / 2 : ℂ)) + k ≠ 0) ∧
      ‖(1 / 2 : ℂ)‖ < 1 ∧
      ordinaryHypergeometric (-1 : ℂ) 1 (3 / 2) (1 / 2 : ℂ) = 2 / 3 ∧
      ordinaryHypergeometric (1 - (-1 : ℂ)) (-1 : ℂ) (2 - 3 / 2) (1 / 2 : ℂ) = -1 ∧
      ordinaryHypergeometric (-1 : ℂ) (1 + 1) (3 / 2) (1 / 2 : ℂ) = 1 / 3 ∧
      (ordinaryHypergeometric (-1 : ℂ) 1 (3 / 2) (1 / 2 : ℂ) *
          ordinaryHypergeometric (-(-1 : ℂ)) (1 - 1) (1 - 3 / 2) (1 / 2 : ℂ) -
        ((-1 : ℂ) * (3 / 2 - 1) / (3 / 2 * (3 / 2 - 1))) * (1 / 2 : ℂ) *
          ordinaryHypergeometric ((-1 : ℂ) + 1) 1 (3 / 2 + 1) (1 / 2 : ℂ) *
          ordinaryHypergeometric (1 - (-1 : ℂ)) (1 - 1) (2 - 3 / 2) (1 / 2 : ℂ) = 1) ∧
      (((1 : ℂ) - 3 / 2 + 1) * ordinaryHypergeometric (-1 : ℂ) 1 (3 / 2) (1 / 2 : ℂ) *
          ordinaryHypergeometric (1 - (-1 : ℂ)) (-1 : ℂ) (2 - 3 / 2) (1 / 2 : ℂ) -
        1 * (1 - (1 / 2 : ℂ)) * ordinaryHypergeometric (-1 : ℂ) (1 + 1) (3 / 2) (1 / 2 : ℂ) *
          ordinaryHypergeometric (1 - (-1 : ℂ)) (1 - 1) (2 - 3 / 2) (1 / 2 : ℂ) =
          1 - 3 / 2) := by
  have hr : ∀ k : ℕ, (3 / 2 : ℂ) + k ≠ 0 := by
    intro k hk
    have hre := congrArg Complex.re hk
    norm_num at hre
    linarith
  have hr1 : ∀ k : ℕ, (1 - (3 / 2 : ℂ)) + k ≠ 0 := by
    intro k hk
    have hre := congrArg Complex.re hk
    norm_num at hre
    have hnat : 2 * k = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k = 1)
    omega
  have hr2 : ∀ k : ℕ, (2 - (3 / 2 : ℂ)) + k ≠ 0 := by
    intro k hk
    have hre := congrArg Complex.re hk
    norm_num at hre
    linarith
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hv1 : ordinaryHypergeometric (-1 : ℂ) 1 (3 / 2) (1 / 2 : ℂ) = 2 / 3 := by
    rw [ordinaryHypergeometric_neg_one]; norm_num
  have hv2 : ordinaryHypergeometric (1 - (-1 : ℂ)) (-1 : ℂ) (2 - 3 / 2) (1 / 2 : ℂ) = -1 := by
    rw [ordinaryHypergeometric_neg_one_right]; norm_num
  have hv3 : ordinaryHypergeometric (-1 : ℂ) (1 + 1) (3 / 2) (1 / 2 : ℂ) = 1 / 3 := by
    rw [ordinaryHypergeometric_neg_one]; norm_num
  refine ⟨hr, hr1, hr2, hz, hv1, hv2, hv3, ?_, ?_⟩
  · exact ordinaryHypergeometric_wronskian_shift_ae (-1 : ℂ) 1 hr hr1 hz
  · exact ordinaryHypergeometric_wronskian_shift_b (-1 : ℂ) 1 hr hr2 hz

end Witnesses

end Hypergeometric

end
