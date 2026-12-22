module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Jacobi Polynomial Connection Formulas and Quadratic Transformations

Develops the classical positive connection formulas and quadratic transformations for Jacobi
polynomials `Polynomial.jacobiPoly` (`PaperLib.Analysis.OrthogonalPolynomials.Jacobi`):

1. **Iterated derivatives and Rodrigues integration by parts**:
   the `k`-fold formal derivative shift `Polynomial.iterate_derivative_jacobiPoly` over any
   characteristic-zero field `K` and `k`-fold Rodrigues integration by parts
   `Polynomial.integral_poly_mul_iteratedDeriv_jacobi` on `[-1, 1]`.
2. **Same-`β` parameter connection formula (Askey (7.33))**:
   explicit connection coefficients `Polynomial.jacobiAlphaConnCoeff` expanding `P_n^{(α, β)}` in
   the basis `{P_k^{(γ, β)}}_{k = 0}^n`, expansion
   `Polynomial.jacobiPoly_eq_sum_jacobiAlphaConnCoeff` for all `α : ℝ`, `-1 < γ`, `-1 < β`, and
   strict positivity when `γ < α`.
3. **Quadratic transformations and ultraspherical connection formula (Askey (7.34) / Szegő)**:
   quadratic transformations `Polynomial.jacobiPoly_two_mul_eq_comp` and
   `Polynomial.jacobiPoly_two_mul_add_one_eq_comp` valid for all `-1 < ν` (without Gegenbauer
   degeneracy at `ν = -1/2`), explicit symmetric connection coefficients
   `Polynomial.jacobiSymmConnCoeff` expanding `P_n^{(γ, γ)}` in `{P_k^{(α, α)}}_{k = 0}^n`,
   expansion `Polynomial.jacobiPoly_eq_sum_jacobiSymmConnCoeff` for all `-1 < α`, `-1 < γ`,
   nonnegativity for `α ≤ γ`, and strict positivity on `k % 2 = n % 2` when `α < γ`.
4. **Explicit low-degree examples and sharpness of parameter bounds**:
   explicit low-degree expansions (including the Chebyshev-I boundary `α = -1 / 2`) and a negative
   coefficient example for `Polynomial.jacobiAlphaConnCoeff` when `α < γ`.

## Main declarations

* Iterated derivatives & IBP: `Polynomial.iterate_derivative_jacobiPoly`,
  `Polynomial.iterate_derivative_jacobiPoly_of_lt`,
  `Polynomial.integral_poly_mul_iteratedDeriv_jacobi`.
* Asymmetric connection formula: `Polynomial.jacobiAlphaConnCoeff`,
  `Polynomial.jacobiAlphaConnCoeff_def`, `Polynomial.jacobiAlphaConnCoeff_of_lt`,
  `Polynomial.jacobiAlphaConnCoeff_self`, `Polynomial.jacobiAlphaConnCoeff_diag_self`,
  `Polynomial.jacobiAlphaConnCoeff_pos`, `Polynomial.jacobiAlphaConnCoeff_nonneg`,
  `Polynomial.jacobiPoly_eq_sum_jacobiAlphaConnCoeff`.
* Quadratic transformations: `Polynomial.choose_mul_jacobiPoly_two_mul`,
  `Polynomial.jacobiPoly_two_mul_eq_comp`, `Polynomial.choose_mul_jacobiPoly_two_mul_add_one`,
  `Polynomial.jacobiPoly_two_mul_add_one_eq_comp`.
* Symmetric connection formula: `Polynomial.jacobiSymmConnCoeff`,
  `Polynomial.jacobiSymmConnCoeff_def`, `Polynomial.jacobiSymmConnCoeff_of_lt`,
  `Polynomial.jacobiSymmConnCoeff_of_odd_sub`, `Polynomial.jacobiSymmConnCoeff_self`,
  `Polynomial.jacobiSymmConnCoeff_diag_self`, `Polynomial.jacobiSymmConnCoeff_nonneg`,
  `Polynomial.jacobiSymmConnCoeff_pos`, `Polynomial.jacobiPoly_eq_sum_jacobiSymmConnCoeff`.
* Explicit examples: `Polynomial.jacobiPoly_half_neg_half_two_eq_sum`,
  `Polynomial.jacobiPoly_half_half_three_eq_sum`, `Polynomial.jacobiAlphaConnCoeff_neg_of_lt`.

## References

* Geno Nikolov, *An inequality for Jacobi polynomials: a complement to Finite Increment
  Theorem*, arXiv:2606.25468 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Nat Topology

namespace Polynomial

/-! ### Section 1: Pochhammer, Binomial, and Beta Integral Helpers -/

section Helpers

private lemma negOnePow_smul_eq {K : Type*} [Ring K] (m : ℕ) (x : K) :
    Int.negOnePow m • x = (-1 : K) ^ m * x := by
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

private lemma factorial_mul_ringChoose {K : Type*} [Field K] [CharZero K] (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_pos_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ring_choose_add_pos {a : ℝ} (ha : -1 < a) (n : ℕ) :
    0 < Ring.choose (a + n) n := by
  have hmul := factorial_mul_ringChoose (a + 1) n
  rw [show a + 1 + (n : ℝ) - 1 = a + n by ring] at hmul
  have hpos : 0 < (ascPochhammer ℝ n).eval (a + 1) :=
    ascPochhammer_eval_pos_of_pos (by linarith) n
  have hfac : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact pos_of_mul_pos_right (hmul.symm ▸ hpos) hfac.le

private lemma ascPochhammer_eval_add (a : ℝ) (p q : ℕ) :
    (ascPochhammer ℝ (p + q)).eval a =
      (ascPochhammer ℝ p).eval a * (ascPochhammer ℝ q).eval (a + p) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, Nat.cast_add]; ring

private lemma ascPochhammer_two_mul_eval (x : ℝ) (k : ℕ) :
    (ascPochhammer ℝ (2 * k)).eval (2 * x) =
      (4 : ℝ) ^ k * (ascPochhammer ℝ k).eval x * (ascPochhammer ℝ k).eval (x + 1 / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    push_cast; ring

private lemma ascPochhammer_two_mul_add_one_eval (x : ℝ) (k : ℕ) :
    (ascPochhammer ℝ (2 * k + 1)).eval (2 * x) =
      (2 : ℝ) ^ (2 * k + 1) * (ascPochhammer ℝ (k + 1)).eval x *
        (ascPochhammer ℝ k).eval (x + 1 / 2) := by
  have h1 : (ascPochhammer ℝ (2 * k + 1)).eval (2 * x) =
      2 * x * (ascPochhammer ℝ (2 * k)).eval (2 * (x + 1 / 2)) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_X]
    have hcomp : ((ascPochhammer ℝ (2 * k)).comp (X + 1)).eval (2 * x) =
        (ascPochhammer ℝ (2 * k)).eval (2 * (x + 1 / 2)) := by
      simp only [eval_comp, eval_add, eval_X, eval_one]; congr 1; ring
    rw [hcomp]
  have h2 : (ascPochhammer ℝ (k + 1)).eval x = x * (ascPochhammer ℝ k).eval (x + 1) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
  rw [h1, ascPochhammer_two_mul_eval, show x + 1 / 2 + 1 / 2 = x + 1 by ring, h2, pow_succ,
    show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by rw [pow_mul]; norm_num]
  ring

private lemma choose_mul_gamma {r s : ℝ} {m : ℕ} (hrs : r = s + m - 1)
    (hs : ∀ k : ℕ, s ≠ -(k : ℝ)) :
    Ring.choose r m * Real.Gamma s = Real.Gamma (s + m) / (m ! : ℝ) := by
  have h1 := factorial_mul_ringChoose s m
  have h2 := Real.Gamma_add_nat_div_Gamma_eq (n := m) s hs
  rw [← hrs] at h1
  rw [← h1] at h2
  have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hΓ : Real.Gamma s ≠ 0 := Real.Gamma_ne_zero hs
  field_simp [hm, hΓ] at h2 ⊢; linear_combination -h2

private lemma integral_jacobiWeight_mul_half_pow {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (a b : ℕ) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * ((1 - x) / 2) ^ a * ((1 + x) / 2) ^ b =
      2 ^ (α + β + 1) * ProbabilityTheory.beta (β + b + 1) (α + a + 1) := by
  have ha : 0 < β + b + 1 := by linarith [Nat.cast_nonneg (α := ℝ) b]
  have hb : 0 < α + a + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hsub := intervalIntegral.smul_integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (f := fun x ↦ (1 - x) ^ α * (1 + x) ^ β * ((1 - x) / 2) ^ a * ((1 + x) / 2) ^ b) 2 1
  rw [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
  have hcon : ∫ t in (0 : ℝ)..1, (1 - (2 * t - 1)) ^ α * (1 + (2 * t - 1)) ^ β *
      ((1 - (2 * t - 1)) / 2) ^ a * ((1 + (2 * t - 1)) / 2) ^ b =
      2 ^ (α + β) * ∫ t in (0 : ℝ)..1, t ^ (β + b + 1 - 1) * (1 - t) ^ (α + a + 1 - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 < t := ht.1
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [show (1 : ℝ) - (2 * 1 - 1) = 0 by norm_num,
        show (1 : ℝ) + (2 * 1 - 1) = 2 by norm_num,
        show (1 : ℝ) - 1 = 0 by norm_num, zero_div, show (2 : ℝ) / 2 = 1 by norm_num,
        Real.one_rpow, one_pow, add_sub_cancel_right, mul_one]
      cases a with
      | zero =>
        simp only [pow_zero, mul_one, Nat.cast_zero, add_zero]
        by_cases hα0 : α = 0 <;> simp [hα0, Real.zero_rpow]
      | succ a' =>
        have ha' : α + ((a' + 1 : ℕ) : ℝ) ≠ 0 := by push_cast; linarith
        rw [Real.zero_rpow ha', zero_pow (Nat.succ_ne_zero a')]; simp
    · have h1t : 0 < 1 - t := sub_pos.mpr ht1
      rw [show 1 - (2 * t - 1) = 2 * (1 - t) by ring, show 1 + (2 * t - 1) = 2 * t by ring,
        show 2 * (1 - t) / 2 = 1 - t by ring, show 2 * t / 2 = t by ring,
        Real.mul_rpow (by norm_num) h1t.le, Real.mul_rpow (by norm_num) ht0.le,
        add_sub_cancel_right, add_sub_cancel_right, Real.rpow_add ht0, Real.rpow_add h1t,
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_add two_pos]
      ring
  have h2 : (2 : ℝ) * 2 ^ (α + β) = 2 ^ (α + β + 1) := by
    rw [Real.rpow_add two_pos (α + β) 1, Real.rpow_one, mul_comm]
  rw [← hsub, hcon, TauCeti.integral_rpow_mul_one_sub_rpow ha hb]
  linear_combination ProbabilityTheory.beta (β + b + 1) (α + a + 1) * h2

private lemma iteratedDeriv_jacobi_rodrigues_eq (a b : ℝ) (m : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    iteratedDeriv m (fun u : ℝ ↦ (1 - u) ^ (a + m) * (1 + u) ^ (b + m)) t =
      (-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m ! : ℝ) *
        ((1 - t) ^ a * (1 + t) ^ b * (jacobiPoly ℝ a b m).eval t) := by
  have hrod := jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv a b m ht
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hneg : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [jacobiWeight_def] at hrod
  have hmul := congrArg (((-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m ! : ℝ)) * ·) hrod
  calc iteratedDeriv m (fun u : ℝ ↦ (1 - u) ^ (a + m) * (1 + u) ^ (b + m)) t
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
          iteratedDeriv m (fun u : ℝ ↦ (1 - u) ^ (a + m) * (1 + u) ^ (b + m)) t := by
        rw [hneg, one_mul]
    _ = ((-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m ! : ℝ)) *
          (((-1 : ℝ) ^ m / ((2 : ℝ) ^ m * (m ! : ℝ))) *
            iteratedDeriv m (fun u : ℝ ↦ (1 - u) ^ (a + m) * (1 + u) ^ (b + m)) t) := by
        field_simp [h2m, hmf]
    _ = _ := hmul.symm

end Helpers

/-! ### Section 2: Iterated Derivatives and Rodrigues Integration by Parts -/

section IteratedDerivativeAndIBP

/-- `k`-fold formal derivative shift for classical Jacobi polynomials over any characteristic-zero
field `K`, valid for all `k ≤ n`:
`(P_n^{(α, β)})^(k) = ((n + α + β + 1)_k / 2^k) * P_{n - k}^{(α + k, β + k)}`. -/
theorem iterate_derivative_jacobiPoly (K : Type*) [Field K] [CharZero K] (α β : K)
    {n k : ℕ} (hk : k ≤ n) :
    Polynomial.derivative^[k] (jacobiPoly K α β n) =
      C ((ascPochhammer K k).eval ((n : K) + α + β + 1) / (2 : K) ^ k) *
        jacobiPoly K (α + k) (β + k) (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [Function.iterate_succ_apply', ih hk', derivative_C_mul, hsub,
      derivative_jacobiPoly_succ K (α + k) (β + k) (n - (k + 1)), ← mul_assoc, ← map_mul,
      ascPochhammer_succ_eval, pow_succ]
    have hcast : ((n - (k + 1) : ℕ) : K) + (α + (k : K)) + (β + (k : K)) + 2 =
        (n : K) + α + β + 1 + (k : K) := by
      rw [Nat.cast_sub hk]; push_cast; ring
    rw [hcast, show α + ((k + 1 : ℕ) : K) = α + (k : K) + 1 by push_cast; ring,
      show β + ((k + 1 : ℕ) : K) = β + (k : K) + 1 by push_cast; ring]
    congr 2; ring

/-- Any derivative of order strictly greater than `n` of `jacobiPoly K α β n` vanishes. -/
theorem iterate_derivative_jacobiPoly_of_lt (K : Type*) [Field K] [CharZero K] (α β : K)
    {n k : ℕ} (hnk : n < k) :
    Polynomial.derivative^[k] (jacobiPoly K α β n) = 0 :=
  iterate_derivative_eq_zero ((natDegree_jacobiPoly_le K α β n).trans_lt hnk)

private lemma intervalIntegrable_poly_mul_iteratedDeriv_jacobi {a b : ℝ} (ha : -1 < a)
    (hb : -1 < b) (m : ℕ) (P : ℝ[X]) :
    IntervalIntegrable (fun t : ℝ ↦ P.eval t *
      iteratedDeriv m (fun u : ℝ ↦ (1 - u) ^ (a + m) * (1 + u) ^ (b + m)) t) volume (-1) 1 := by
  let c : ℝ := (-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m ! : ℝ)
  have hint := (intervalIntegrable_jacobiWeight_mul ha hb
    (f := fun t ↦ (P * jacobiPoly ℝ a b m).eval t)
    (P * jacobiPoly ℝ a b m).continuous.continuousOn).const_mul c
  refine hint.congr_ae ?_
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ t ∂volume, t ≠ (1 : ℝ) by rw [ae_iff]; simp),
    ae_restrict_mem measurableSet_uIoc] with t ht1 ht
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  have hiter := iteratedDeriv_jacobi_rodrigues_eq a b m ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  simp only [eval_mul] at hiter ⊢
  rw [hiter]; dsimp only [c]; ring

private lemma integral_ibp_jacobi_step {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m : ℕ)
    (P : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, P.eval x *
        iteratedDeriv (m + 1) (fun t : ℝ ↦ (1 - t) ^ (α + ↑(m + 1)) * (1 + t) ^ (β + ↑(m + 1))) x =
      -(∫ x in (-1 : ℝ)..1, P.derivative.eval x *
        iteratedDeriv m (fun t : ℝ ↦ (1 - t) ^ (α + ↑(m + 1)) * (1 + t) ^ (β + ↑(m + 1))) x) := by
  let a' : ℝ := α + 1
  let b' : ℝ := β + 1
  have ha' : 0 < a' := by dsimp [a']; linarith
  have hb' : 0 < b' := by dsimp [b']; linarith
  let c : ℝ := (-1 : ℝ) ^ m * (2 : ℝ) ^ m * (m ! : ℝ)
  let F : ℝ → ℝ := fun t ↦ P.eval t *
    (c * ((1 - t) ^ a' * (1 + t) ^ b' * (jacobiPoly ℝ a' b' m).eval t))
  have hcont : ContinuousOn F (Set.Icc (-1 : ℝ) 1) := by
    have h1 : Continuous fun t : ℝ ↦ (1 - t) ^ a' :=
      Continuous.rpow_const (continuous_const.sub continuous_id) (fun _ ↦ Or.inr ha'.le)
    have h2 : Continuous fun t : ℝ ↦ (1 + t) ^ b' :=
      Continuous.rpow_const (continuous_const.add continuous_id) (fun _ ↦ Or.inr hb'.le)
    exact (P.continuous.mul (continuous_const.mul
      ((h1.mul h2).mul (jacobiPoly ℝ a' b' m).continuous))).continuousOn
  have hpow_eq : (fun t : ℝ ↦ (1 - t) ^ (α + ((m + 1 : ℕ) : ℝ)) *
      (1 + t) ^ (β + ((m + 1 : ℕ) : ℝ))) =
      fun t : ℝ ↦ (1 - t) ^ (a' + m) * (1 + t) ^ (b' + m) := by
    ext t; simp only [a', b', Nat.cast_add, Nat.cast_one]; ring_nf
  have hiter_eq : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      c * ((1 - t) ^ a' * (1 + t) ^ b' * (jacobiPoly ℝ a' b' m).eval t) =
        iteratedDeriv m (fun u : ℝ ↦ (1 - u) ^ (α + ↑(m + 1)) * (1 + u) ^ (β + ↑(m + 1))) t := by
    intro t ht
    rw [hpow_eq, iteratedDeriv_jacobi_rodrigues_eq a' b' m ht]
  have hderiv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F
      (P.derivative.eval t *
          iteratedDeriv m (fun u : ℝ ↦ (1 - u) ^ (α + ↑(m + 1)) * (1 + u) ^ (β + ↑(m + 1))) t +
        P.eval t *
          iteratedDeriv (m + 1) (fun u : ℝ ↦ (1 - u) ^ (α + ↑(m + 1)) *
            (1 + u) ^ (β + ↑(m + 1))) t) t := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have hloc :
        (fun u : ℝ ↦ c * ((1 - u) ^ a' * (1 + u) ^ b' * (jacobiPoly ℝ a' b' m).eval u)) =ᶠ[𝓝 t]
        iteratedDeriv m (fun u : ℝ ↦ (1 - u) ^ (α + ↑(m + 1)) * (1 + u) ^ (β + ↑(m + 1))) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact hiter_eq u hu
    have hd1 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ a') (-a' * (1 - t) ^ α) t :=
      ((Real.hasDerivAt_rpow_const (p := a') (Or.inl h1t.ne')).comp t
        ((hasDerivAt_id t).const_sub 1)).congr_deriv
        (by dsimp [a']; rw [add_sub_cancel_right]; ring)
    have hd2 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ b') (b' * (1 + t) ^ β) t :=
      ((Real.hasDerivAt_rpow_const (p := b') (Or.inl ht1.ne')).comp t
        ((hasDerivAt_id t).const_add 1)).congr_deriv
        (by dsimp [b']; rw [add_sub_cancel_right]; ring)
    have hd_iter : HasDerivAt
        (fun u : ℝ ↦ c * ((1 - u) ^ a' * (1 + u) ^ b' * (jacobiPoly ℝ a' b' m).eval u))
        (iteratedDeriv (m + 1) (fun u : ℝ ↦ (1 - u) ^ (α + ↑(m + 1)) *
          (1 + u) ^ (β + ↑(m + 1))) t) t := by
      rw [iteratedDeriv_succ, ← hloc.deriv_eq]
      exact (((hd1.differentiableAt.mul hd2.differentiableAt).mul
        (jacobiPoly ℝ a' b' m).differentiable.differentiableAt).const_mul c).hasDerivAt
    exact ((P.hasDerivAt t).mul hd_iter).congr_deriv (by rw [hloc.eq_of_nhds])
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ P.derivative.eval t *
      iteratedDeriv m (fun u : ℝ ↦ (1 - u) ^ (α + ↑(m + 1)) * (1 + u) ^ (β + ↑(m + 1))) t)
      volume (-1) 1 := by
    rw [hpow_eq]; exact intervalIntegrable_poly_mul_iteratedDeriv_jacobi
      (by dsimp [a']; linarith) (by dsimp [b']; linarith) m P.derivative
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ P.eval t *
      iteratedDeriv (m + 1) (fun u : ℝ ↦ (1 - u) ^ (α + ↑(m + 1)) * (1 + u) ^ (β + ↑(m + 1))) t)
      volume (-1) 1 :=
    intervalIntegrable_poly_mul_iteratedDeriv_jacobi hα hβ (m + 1) P
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hcont hderiv (hint1.add hint2)
  have hF1 : F 1 = 0 := by simp [F, Real.zero_rpow ha'.ne']
  have hFm1 : F (-1) = 0 := by simp [F, Real.zero_rpow hb'.ne']
  rw [hF1, hFm1, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

/-- **`k`-fold Rodrigues integration by parts** for classical Jacobi weights on `[-1, 1]`:
for `-1 < α`, `-1 < β`, `k : ℕ`, and any polynomial `P : ℝ[X]`,
`∫ x in -1..1, P(x) * d^k/dx^k [(1 - x)^(α + k) * (1 + x)^(β + k)]` equals
`(-1)^k * ∫ x in -1..1, P^(k)(x) * (1 - x)^(α + k) * (1 + x)^(β + k)`. -/
theorem integral_poly_mul_iteratedDeriv_jacobi {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (k : ℕ) (P : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, P.eval x *
        iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ (α + k) * (1 + t) ^ (β + k)) x =
      (-1 : ℝ) ^ k *
        ∫ x in (-1 : ℝ)..1, (Polynomial.derivative^[k] P).eval x *
          (1 - x) ^ (α + k) * (1 + x) ^ (β + k) := by
  induction k generalizing α β P with
  | zero =>
    simp only [Nat.cast_zero, add_zero, iteratedDeriv_zero, pow_zero, one_mul,
      Function.iterate_zero, Function.id_def]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  | succ k ih =>
    rw [integral_ibp_jacobi_step hα hβ k P]
    have hshift : ∫ x in (-1 : ℝ)..1, P.derivative.eval x *
          iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ (α + ↑(k + 1)) * (1 + t) ^ (β + ↑(k + 1))) x =
        (-1 : ℝ) ^ k * ∫ x in (-1 : ℝ)..1, (Polynomial.derivative^[k] P.derivative).eval x *
          (1 - x) ^ (α + ↑(k + 1)) * (1 + x) ^ (β + ↑(k + 1)) := by
      have hsub := ih (by linarith : -1 < α + 1) (by linarith : -1 < β + 1) P.derivative
      simpa only [show (α + 1) + (k : ℝ) = α + ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        show (β + 1) + (k : ℝ) = β + ((k + 1 : ℕ) : ℝ) by push_cast; ring] using hsub
    rw [hshift, Function.iterate_succ_apply, pow_succ]; ring

end IteratedDerivativeAndIBP

/-! ### Section 3: Asymmetric `(α, β) → (γ, β)` Jacobi Connection Formula -/

section AsymmetricConnection

/-- Explicit connection coefficient `c_{k, n}` expressing `P_n^{(α, β)}` in the basis
`{P_k^{(γ, β)}}_{k = 0}^n` (`0` when `n < k`). -/
@[expose] def jacobiAlphaConnCoeff (α γ β : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then
    (ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) *
        (ascPochhammer ℝ (n - k)).eval (α - γ) *
        (ascPochhammer ℝ (n - k)).eval ((k : ℝ) + β + 1) /
      (((n - k)! : ℝ) * (ascPochhammer ℝ k).eval ((k : ℝ) + γ + β + 1) *
        (ascPochhammer ℝ (n - k)).eval (2 * (k : ℝ) + γ + β + 2))
  else 0

/-- Definitional expansion of `Polynomial.jacobiAlphaConnCoeff`. -/
theorem jacobiAlphaConnCoeff_def (α γ β : ℝ) (n k : ℕ) :
    jacobiAlphaConnCoeff α γ β n k =
      if k ≤ n then
        (ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) *
            (ascPochhammer ℝ (n - k)).eval (α - γ) *
            (ascPochhammer ℝ (n - k)).eval ((k : ℝ) + β + 1) /
          (((n - k)! : ℝ) * (ascPochhammer ℝ k).eval ((k : ℝ) + γ + β + 1) *
            (ascPochhammer ℝ (n - k)).eval (2 * (k : ℝ) + γ + β + 2))
      else 0 :=
  rfl

/-- Vanishing of `jacobiAlphaConnCoeff α γ β n k` for `n < k`. -/
@[simp, grind =]
theorem jacobiAlphaConnCoeff_of_lt {α γ β : ℝ} {n k : ℕ} (hk : n < k) :
    jacobiAlphaConnCoeff α γ β n k = 0 := by
  rw [jacobiAlphaConnCoeff_def, ite_eq_right (by omega)]

/-- Diagonal connection coefficient `c_{n, n} = (n + α + β + 1)_n / (n + γ + β + 1)_n`. -/
theorem jacobiAlphaConnCoeff_self (α γ β : ℝ) (n : ℕ) :
    jacobiAlphaConnCoeff α γ β n n =
      (ascPochhammer ℝ n).eval ((n : ℝ) + α + β + 1) /
        (ascPochhammer ℝ n).eval ((n : ℝ) + γ + β + 1) := by
  simp [jacobiAlphaConnCoeff_def]

/-- Self-expansion diagonal coefficient equals `1` when `-1 < γ` and `-1 < β`. -/
@[simp, grind =]
theorem jacobiAlphaConnCoeff_diag_self {γ β : ℝ} (hγ : -1 < γ) (hβ : -1 < β) (n : ℕ) :
    jacobiAlphaConnCoeff γ γ β n n = 1 := by
  rw [jacobiAlphaConnCoeff_self]
  cases n with
  | zero => simp
  | succ m =>
    have hpos : 0 < (ascPochhammer ℝ (m + 1)).eval (((m + 1 : ℕ) : ℝ) + γ + β + 1) :=
      ascPochhammer_eval_pos_of_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]) (m + 1)
    exact div_self hpos.ne'

/-- Strict positivity of every coefficient `jacobiAlphaConnCoeff α γ β n k` (`k ≤ n`) when
`-1 < γ < α` and `-1 < β`. -/
theorem jacobiAlphaConnCoeff_pos {α γ β : ℝ} (hγ : -1 < γ) (hγα : γ < α) (hβ : -1 < β)
    {n k : ℕ} (hk : k ≤ n) :
    0 < jacobiAlphaConnCoeff α γ β n k := by
  rw [jacobiAlphaConnCoeff_def, ite_eq_left hk]
  have h1 : 0 < (ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) := by
    cases k with
    | zero => simp
    | succ k' =>
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      exact ascPochhammer_eval_pos_of_pos (by linarith) (k' + 1)
  have h2 : 0 < (ascPochhammer ℝ (n - k)).eval (α - γ) :=
    ascPochhammer_eval_pos_of_pos (sub_pos.mpr hγα) (n - k)
  have h3 : 0 < (ascPochhammer ℝ (n - k)).eval ((k : ℝ) + β + 1) :=
    ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (n - k)
  have h4 : (0 : ℝ) < ((n - k)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h5 : 0 < (ascPochhammer ℝ k).eval ((k : ℝ) + γ + β + 1) := by
    cases k with
    | zero => simp
    | succ k' =>
      exact ascPochhammer_eval_pos_of_pos
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k']) (k' + 1)
  have h6 : 0 < (ascPochhammer ℝ (n - k)).eval (2 * (k : ℝ) + γ + β + 2) :=
    ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (n - k)
  positivity

/-- Nonnegativity of `jacobiAlphaConnCoeff α γ β n k` when `-1 < γ ≤ α` and `-1 < β`. -/
theorem jacobiAlphaConnCoeff_nonneg {α γ β : ℝ} (hγ : -1 < γ) (hγα : γ ≤ α) (hβ : -1 < β)
    (n k : ℕ) :
    0 ≤ jacobiAlphaConnCoeff α γ β n k := by
  by_cases hk : k ≤ n
  · rcases eq_or_lt_of_le hγα with rfl | hlt
    · rcases eq_or_lt_of_le hk with rfl | hklt
      · rw [jacobiAlphaConnCoeff_diag_self hγ hβ]; exact zero_le_one
      · rw [jacobiAlphaConnCoeff_def, ite_eq_left hk, sub_self]
        have hpos : n - k = (n - k - 1) + 1 := by omega
        rw [hpos, ascPochhammer_succ_left, eval_mul, eval_X, zero_mul, mul_zero, zero_mul,
          zero_div]
    · exact (jacobiAlphaConnCoeff_pos hγ hlt hβ hk).le
  · rw [jacobiAlphaConnCoeff_of_lt (Nat.lt_of_not_le hk)]

private lemma integral_jacobiWeight_mul_jacobiPoly_diff {γ β : ℝ} (hγ : -1 < γ) (hβ : -1 < β)
    (α : ℝ) {n k : ℕ} (hk : k ≤ n) :
    ∫ x in (-1 : ℝ)..1, jacobiWeight γ β x * (jacobiPoly ℝ α β n).eval x *
        (jacobiPoly ℝ γ β k).eval x =
      jacobiAlphaConnCoeff α γ β n k * jacobiNormSq γ β k := by
  set m : ℕ := n - k
  have hmn : m + k = n := Nat.sub_add_cancel hk
  have hm_cast : (m : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hneg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hrod_int : ∫ x in (-1 : ℝ)..1, jacobiWeight γ β x * (jacobiPoly ℝ α β n).eval x *
        (jacobiPoly ℝ γ β k).eval x =
      ((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * (k ! : ℝ))) *
        ∫ x in (-1 : ℝ)..1, (jacobiPoly ℝ α β n).eval x *
          iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ (γ + k) * (1 + t) ^ (β + k)) x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 1 by rw [ae_iff]; simp] with x hx1 hx
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hrod := jacobiWeight_mul_jacobiPoly_eq_iteratedDeriv γ β k ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    linear_combination (jacobiPoly ℝ α β n).eval x * hrod
  have hderiv_int : ∫ x in (-1 : ℝ)..1,
        (Polynomial.derivative^[k] (jacobiPoly ℝ α β n)).eval x *
          (1 - x) ^ (γ + k) * (1 + x) ^ (β + k) =
      ((ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) / (2 : ℝ) ^ k) *
        ∫ x in (-1 : ℝ)..1, (1 - x) ^ (γ + k) * (1 + x) ^ (β + k) *
          (jacobiPoly ℝ (α + k) (β + k) m).eval x := by
    rw [iterate_derivative_jacobiPoly ℝ α β hk, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [eval_mul, eval_C]; ring
  have hibp := integral_poly_mul_iteratedDeriv_jacobi hγ hβ k (jacobiPoly ℝ α β n)
  have hexpand : (fun x : ℝ ↦ (1 - x) ^ (γ + k) * (1 + x) ^ (β + k) *
        (jacobiPoly ℝ (α + k) (β + k) m).eval x) =
      fun x : ℝ ↦ ∑ j ∈ range (m + 1),
        ((-1 : ℝ) ^ (m - j) * Ring.choose (α + n) j * Ring.choose (β + n) (m - j)) *
          ((1 - x) ^ (γ + k) * (1 + x) ^ (β + k) * ((1 - x) / 2) ^ (m - j) *
            ((1 + x) / 2) ^ j) := by
    ext x
    rw [jacobiPoly_def, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one]
    rw [show (α + (k : ℝ)) + (m : ℝ) = α + (n : ℝ) by rw [← hmn]; push_cast; ring,
      show (β + (k : ℝ)) + (m : ℝ) = β + (n : ℝ) by rw [← hmn]; push_cast; ring,
      show (2 : ℝ)⁻¹ * (x - 1) = -((1 - x) / 2) by ring,
      show (2 : ℝ)⁻¹ * (x + 1) = (1 + x) / 2 by ring, neg_pow]
    ring
  have hterm : ∀ j ∈ range (m + 1),
      ((-1 : ℝ) ^ (m - j) * Ring.choose (α + n) j * Ring.choose (β + n) (m - j)) *
        ∫ x in (-1 : ℝ)..1, (1 - x) ^ (γ + k) * (1 + x) ^ (β + k) *
          ((1 - x) / 2) ^ (m - j) * ((1 + x) / 2) ^ j =
      ((2 : ℝ) ^ (γ + β + 2 * (k : ℝ) + 1) * Real.Gamma (β + n + 1) * Real.Gamma (γ + k + 1) /
          Real.Gamma (γ + β + n + k + 2)) *
        (Ring.choose (α + n) j * Ring.choose (-(γ + (k : ℝ) + 1)) (m - j)) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hmj_f : ((m - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
    have hΓβ := choose_mul_gamma (r := β + n) (s := β + k + j + 1) (m := m - j)
      (by rw [Nat.cast_sub hjm, ← hmn]; push_cast; ring)
      (fun r _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) j,
        Nat.cast_nonneg (α := ℝ) r])
    rw [show β + (k : ℝ) + j + 1 + ((m - j : ℕ) : ℝ) = β + n + 1 by
      rw [Nat.cast_sub hjm, ← hmn]; push_cast; ring] at hΓβ
    have hΓγ := choose_mul_gamma (r := γ + k + ((m - j : ℕ) : ℝ)) (s := γ + k + 1) (m := m - j)
      (by ring) (fun r _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r])
    rw [show γ + (k : ℝ) + 1 + ((m - j : ℕ) : ℝ) = γ + (k : ℝ) + ((m - j : ℕ) : ℝ) + 1 by
      ring] at hΓγ
    have hneg_ch := Ring.choose_neg (γ + (k : ℝ) + 1) (m - j)
    rw [negOnePow_smul_eq, show γ + (k : ℝ) + 1 + ((m - j : ℕ) : ℝ) - 1 =
      γ + k + ((m - j : ℕ) : ℝ) by ring] at hneg_ch
    have hΓγ' : (-1 : ℝ) ^ (m - j) * Real.Gamma (γ + (k : ℝ) + ((m - j : ℕ) : ℝ) + 1) =
        ((m - j)! : ℝ) * Ring.choose (-(γ + (k : ℝ) + 1)) (m - j) * Real.Gamma (γ + k + 1) := by
      calc (-1 : ℝ) ^ (m - j) * Real.Gamma (γ + (k : ℝ) + ((m - j : ℕ) : ℝ) + 1)
          = (-1 : ℝ) ^ (m - j) *
              (((m - j)! : ℝ) * (Ring.choose (γ + k + ((m - j : ℕ) : ℝ)) (m - j) *
                Real.Gamma (γ + k + 1))) := by rw [hΓγ]; field_simp [hmj_f]
        _ = ((m - j)! : ℝ) * ((-1 : ℝ) ^ (m - j) *
              Ring.choose (γ + k + ((m - j : ℕ) : ℝ)) (m - j)) * Real.Gamma (γ + k + 1) := by ring
        _ = _ := by rw [← hneg_ch]
    rw [integral_jacobiWeight_mul_half_pow (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) (m - j) j, ProbabilityTheory.beta,
      show γ + (k : ℝ) + (β + (k : ℝ)) + 1 = γ + β + 2 * (k : ℝ) + 1 by ring,
      show β + (k : ℝ) + (j : ℝ) + 1 + (γ + (k : ℝ) + ((m - j : ℕ) : ℝ) + 1) =
        γ + β + n + k + 2 by rw [Nat.cast_sub hjm, ← hmn]; push_cast; ring]
    calc ((-1 : ℝ) ^ (m - j) * Ring.choose (α + n) j * Ring.choose (β + n) (m - j)) *
          (2 ^ (γ + β + 2 * (k : ℝ) + 1) * (Real.Gamma (β + k + j + 1) *
            Real.Gamma (γ + (k : ℝ) + ((m - j : ℕ) : ℝ) + 1) / Real.Gamma (γ + β + n + k + 2)))
        = 2 ^ (γ + β + 2 * (k : ℝ) + 1) * Ring.choose (α + n) j *
            (Ring.choose (β + n) (m - j) * Real.Gamma (β + k + j + 1)) *
            ((-1 : ℝ) ^ (m - j) * Real.Gamma (γ + (k : ℝ) + ((m - j : ℕ) : ℝ) + 1)) /
            Real.Gamma (γ + β + n + k + 2) := by ring
      _ = 2 ^ (γ + β + 2 * (k : ℝ) + 1) * Ring.choose (α + n) j *
            (Real.Gamma (β + n + 1) / ((m - j)! : ℝ)) *
            (((m - j)! : ℝ) * Ring.choose (-(γ + (k : ℝ) + 1)) (m - j) *
              Real.Gamma (γ + k + 1)) / Real.Gamma (γ + β + n + k + 2) := by
          rw [hΓβ, hΓγ']
      _ = _ := by field_simp [hmj_f]
  have hsum_collapse : ∑ j ∈ range (m + 1),
        Ring.choose (α + n) j * Ring.choose (-(γ + (k : ℝ) + 1)) (m - j) =
      (ascPochhammer ℝ m).eval (α - γ) / (m ! : ℝ) := by
    rw [← Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ Ring.choose (α + n) a * Ring.choose (-(γ + (k : ℝ) + 1)) b),
      ← Ring.add_choose_eq m (Commute.all (α + (n : ℝ)) (-(γ + (k : ℝ) + 1)))]
    have harg : α + (n : ℝ) + -(γ + (k : ℝ) + 1) = (α - γ) + (m : ℝ) - 1 := by
      linear_combination -hm_cast
    rw [harg, ← factorial_mul_ringChoose (α - γ) m]; field_simp [hmf]
  have hJ_eval : ∫ x in (-1 : ℝ)..1, (1 - x) ^ (γ + k) * (1 + x) ^ (β + k) *
        (jacobiPoly ℝ (α + k) (β + k) m).eval x =
      (2 : ℝ) ^ (γ + β + 2 * (k : ℝ) + 1) * Real.Gamma (β + n + 1) * Real.Gamma (γ + k + 1) /
          Real.Gamma (γ + β + n + k + 2) *
        ((ascPochhammer ℝ m).eval (α - γ) / (m ! : ℝ)) := by
    rw [hexpand, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, sum_congr rfl hterm, ← mul_sum, hsum_collapse]
    · intro j _
      have hcont : ContinuousOn (fun x : ℝ ↦ ((1 - x) / 2) ^ (m - j) * ((1 + x) / 2) ^ j)
          (Set.Icc (-1) 1) :=
        (((continuous_const.sub continuous_id).div_const 2 |>.pow (m - j)).mul
          ((continuous_const.add continuous_id).div_const 2 |>.pow j)).continuousOn
      simpa [mul_assoc] using (intervalIntegrable_jacobiWeight_mul
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) hcont).const_mul
        ((-1 : ℝ) ^ (m - j) * Ring.choose (α + n) j * Ring.choose (β + n) (m - j))
  have hpow2 : (2 : ℝ) ^ (γ + β + 2 * (k : ℝ) + 1) / ((2 : ℝ) ^ k * (2 : ℝ) ^ k) =
      (2 : ℝ) ^ (γ + β + 1) := by
    have h4 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (2 : ℝ) ^ (2 * (k : ℝ)) := by
      rw [← pow_add, ← two_mul, ← Real.rpow_natCast]; norm_cast
    rw [h4, div_eq_mul_inv, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
    congr 1; ring
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hΓn_k : Real.Gamma (γ + β + (n : ℝ) + (k : ℝ) + 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hI_eq : ∫ x in (-1 : ℝ)..1, jacobiWeight γ β x * (jacobiPoly ℝ α β n).eval x *
        (jacobiPoly ℝ γ β k).eval x =
      (2 : ℝ) ^ (γ + β + 1) * (ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) *
          (ascPochhammer ℝ m).eval (α - γ) * Real.Gamma (β + n + 1) * Real.Gamma (γ + k + 1) /
        ((k ! : ℝ) * (m ! : ℝ) * Real.Gamma (γ + β + n + k + 2)) := by
    rw [hrod_int, hibp, hderiv_int, hJ_eval]
    calc ((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * (k ! : ℝ))) *
          ((-1 : ℝ) ^ k * (((ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) / (2 : ℝ) ^ k) *
            ((2 : ℝ) ^ (γ + β + 2 * (k : ℝ) + 1) * Real.Gamma (β + n + 1) *
              Real.Gamma (γ + k + 1) / Real.Gamma (γ + β + n + k + 2) *
              ((ascPochhammer ℝ m).eval (α - γ) / (m ! : ℝ)))))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
            ((2 : ℝ) ^ (γ + β + 2 * (k : ℝ) + 1) / ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) *
            (ascPochhammer ℝ k).eval ((n : ℝ) + α + β + 1) * (ascPochhammer ℝ m).eval (α - γ) *
            Real.Gamma (β + n + 1) * Real.Gamma (γ + k + 1) /
            ((k ! : ℝ) * (m ! : ℝ) * Real.Gamma (γ + β + n + k + 2)) := by
          field_simp [h2k, hkf, hmf, hΓn_k]
      _ = _ := by rw [hneg, one_mul, hpow2]
  have hΓβ_rat : Real.Gamma (β + (n : ℝ) + 1) / Real.Gamma ((k : ℝ) + β + 1) =
      (ascPochhammer ℝ m).eval ((k : ℝ) + β + 1) := by
    have h := Real.Gamma_add_nat_div_Gamma_eq (n := m) ((k : ℝ) + β + 1)
      (fun r _ ↦ by have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith)
    rwa [show (k : ℝ) + β + 1 + (m : ℝ) = β + (n : ℝ) + 1 by
      rw [← hmn]; push_cast; ring] at h
  have hΓβ_k : Real.Gamma ((k : ℝ) + β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓγ_k : Real.Gamma (γ + (k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hβn_eq : Real.Gamma (β + (n : ℝ) + 1) =
      (ascPochhammer ℝ m).eval ((k : ℝ) + β + 1) * Real.Gamma ((k : ℝ) + β + 1) :=
    (div_eq_iff hΓβ_k).mp hΓβ_rat
  rw [hI_eq, jacobiAlphaConnCoeff_def, ite_eq_left hk]
  rcases eq_or_ne k 0 with rfl | hk_ne
  · have hm_eq : m = n := Nat.sub_zero n
    simp only [hm_eq, Nat.sub_zero, Nat.cast_zero, add_zero, zero_add, mul_zero,
      ascPochhammer_zero, eval_one, one_mul, Nat.factorial_zero,
      Nat.cast_one] at hβn_eq hΓβ_k hΓγ_k ⊢
    rw [jacobiNormSq_zero_eq hγ hβ, ProbabilityTheory.beta,
      show (γ + 1) + (β + 1) = γ + β + 2 by ring]
    have hΓden : Real.Gamma (γ + β + (n : ℝ) + 2) / Real.Gamma (γ + β + 2) =
        (ascPochhammer ℝ n).eval (γ + β + 2) := by
      have h := Real.Gamma_add_nat_div_Gamma_eq (n := n) (γ + β + 2)
        (fun r _ ↦ by have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith)
      rwa [show γ + β + 2 + (n : ℝ) = γ + β + (n : ℝ) + 2 by ring] at h
    have hΓ2 : Real.Gamma (γ + β + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hden_eq : Real.Gamma (γ + β + (n : ℝ) + 2) =
        (ascPochhammer ℝ n).eval (γ + β + 2) * Real.Gamma (γ + β + 2) :=
      (div_eq_iff hΓ2).mp hΓden
    have hpoch_ne : (ascPochhammer ℝ n).eval (γ + β + 2) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith) n).ne'
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [hβn_eq, hden_eq]
    field_simp [hΓ2, hΓβ_k, hΓγ_k, hpoch_ne, hnf]
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk_ne
    rw [jacobiNormSq_eq hγ hβ k (Or.inl hk_ne)]
    have hden1 : Real.Gamma (2 * (k : ℝ) + γ + β + 1) / Real.Gamma ((k : ℝ) + γ + β + 1) =
        (ascPochhammer ℝ k).eval ((k : ℝ) + γ + β + 1) := by
      have h := Real.Gamma_add_nat_div_Gamma_eq (n := k) ((k : ℝ) + γ + β + 1)
        (fun r _ ↦ by have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith)
      rwa [show (k : ℝ) + γ + β + 1 + (k : ℝ) = 2 * (k : ℝ) + γ + β + 1 by ring] at h
    have hden2 : Real.Gamma (γ + β + (n : ℝ) + (k : ℝ) + 2) /
        Real.Gamma (2 * (k : ℝ) + γ + β + 2) =
        (ascPochhammer ℝ m).eval (2 * (k : ℝ) + γ + β + 2) := by
      have h := Real.Gamma_add_nat_div_Gamma_eq (n := m) (2 * (k : ℝ) + γ + β + 2)
        (fun r _ ↦ by have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith)
      rwa [show 2 * (k : ℝ) + γ + β + 2 + (m : ℝ) = γ + β + (n : ℝ) + (k : ℝ) + 2 by
        rw [← hmn]; push_cast; ring] at h
    have hstep : Real.Gamma (2 * (k : ℝ) + γ + β + 2) =
        (2 * (k : ℝ) + γ + β + 1) * Real.Gamma (2 * (k : ℝ) + γ + β + 1) := by
      rw [show 2 * (k : ℝ) + γ + β + 2 = (2 * (k : ℝ) + γ + β + 1) + 1 by ring,
        Real.Gamma_add_one (by linarith)]
    have hΓk_gb : Real.Gamma ((k : ℝ) + γ + β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓ2k_gb : Real.Gamma (2 * (k : ℝ) + γ + β + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓ2k_gb2 : Real.Gamma (2 * (k : ℝ) + γ + β + 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hden_full : Real.Gamma (γ + β + (n : ℝ) + (k : ℝ) + 2) =
        (2 * (k : ℝ) + γ + β + 1) * (ascPochhammer ℝ k).eval ((k : ℝ) + γ + β + 1) *
          (ascPochhammer ℝ m).eval (2 * (k : ℝ) + γ + β + 2) *
          Real.Gamma ((k : ℝ) + γ + β + 1) := by
      have e1 : Real.Gamma (γ + β + (n : ℝ) + (k : ℝ) + 2) =
          (ascPochhammer ℝ m).eval (2 * (k : ℝ) + γ + β + 2) *
            Real.Gamma (2 * (k : ℝ) + γ + β + 2) := (div_eq_iff hΓ2k_gb2).mp hden2
      have e2 : Real.Gamma (2 * (k : ℝ) + γ + β + 1) =
          (ascPochhammer ℝ k).eval ((k : ℝ) + γ + β + 1) *
            Real.Gamma ((k : ℝ) + γ + β + 1) := (div_eq_iff hΓk_gb).mp hden1
      rw [e1, hstep, e2]; ring
    have hp1 : (ascPochhammer ℝ k).eval ((k : ℝ) + γ + β + 1) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith) k).ne'
    have hp2 : (ascPochhammer ℝ m).eval (2 * (k : ℝ) + γ + β + 2) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith) m).ne'
    have h2k_ne : 2 * (k : ℝ) + γ + β + 1 ≠ 0 := by linarith
    rw [hβn_eq, hden_full, show (k : ℝ) + γ + 1 = γ + (k : ℝ) + 1 by ring]
    field_simp [hkf, hmf, hΓβ_k, hΓγ_k, hΓk_gb, hp1, hp2, h2k_ne]
    ring

/-- **Same-`β` Jacobi connection formula**: for `-1 < γ`, `-1 < β`, and any `α : ℝ`,
`P_n^{(α, β)}` expands in `{P_k^{(γ, β)}}_{k = 0}^n` with coefficients
`jacobiAlphaConnCoeff α γ β n k` (all strictly positive when `γ < α`). -/
theorem jacobiPoly_eq_sum_jacobiAlphaConnCoeff {γ β : ℝ} (hγ : -1 < γ) (hβ : -1 < β)
    (α : ℝ) (n : ℕ) :
    jacobiPoly ℝ α β n =
      ∑ k ∈ range (n + 1), C (jacobiAlphaConnCoeff α γ β n k) * jacobiPoly ℝ γ β k := by
  have hdeg : (jacobiPoly ℝ α β n).degree < ((n + 1 : ℕ) : WithBot ℕ) :=
    (degree_jacobiPoly_le ℝ α β n).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  rw [poly_eq_sum_jacobiPoly hγ hβ (n + 1) hdeg, Fin.sum_univ_eq_sum_range (f := fun k : ℕ ↦
    C ((jacobiNormSq γ β k)⁻¹ *
      ∫ x in (-1 : ℝ)..1, jacobiWeight γ β x * (jacobiPoly ℝ α β n).eval x *
        (jacobiPoly ℝ γ β k).eval x) * jacobiPoly ℝ γ β k)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [integral_jacobiWeight_mul_jacobiPoly_diff hγ hβ α hkn,
    mul_comm (jacobiAlphaConnCoeff α γ β n k),
    ← mul_assoc, inv_mul_cancel₀ (jacobiNormSq_ne_zero hγ hβ k), one_mul]

end AsymmetricConnection

/-! ### Section 4: Quadratic Transformations and Ultraspherical Connection Formula -/

section QuadraticAndSymmetricConnection

private lemma deriv_comp_two_X_sq_sub_one {K : Type*} [Field K] (P : K[X]) :
    (P.comp (2 * X ^ 2 - 1)).derivative = 4 * X * (P.derivative.comp (2 * X ^ 2 - 1)) := by
  rw [derivative_comp, derivative_sub, derivative_mul, derivative_ofNat, zero_mul, zero_add,
    derivative_X_pow, derivative_one, sub_zero]
  simp only [Nat.cast_ofNat, map_ofNat]
  ring

private lemma deriv_deriv_comp_two_X_sq_sub_one {K : Type*} [Field K] (P : K[X]) :
    (P.comp (2 * X ^ 2 - 1)).derivative.derivative =
      4 * (P.derivative.comp (2 * X ^ 2 - 1)) +
        16 * X ^ 2 * (P.derivative.derivative.comp (2 * X ^ 2 - 1)) := by
  rw [deriv_comp_two_X_sq_sub_one, derivative_mul, derivative_mul, derivative_ofNat, zero_mul,
    zero_add, derivative_X, mul_one, deriv_comp_two_X_sq_sub_one]
  ring

private lemma ode_even_comp {K : Type*} [Field K] [CharZero K] (ν : K) (m : ℕ) :
    let Q := (jacobiPoly K ν (-(1 / 2)) m).comp (2 * X ^ 2 - 1)
    (1 - X ^ 2) * Q.derivative.derivative +
      (C (ν - ν) - C (ν + ν + 2) * X) * Q.derivative +
      C (((2 * m : ℕ) : K) * (((2 * m : ℕ) : K) + ν + ν + 1)) * Q = 0 := by
  intro Q
  set Y : K[X] := 2 * X ^ 2 - 1
  set P := jacobiPoly K ν (-(1 / 2)) m
  have hode := congrArg (fun R ↦ (4 : K[X]) * R.comp Y) (jacobiPoly_ode K ν (-(1 / 2)) m)
  simp only [add_comp, mul_comp, sub_comp, C_comp, one_comp, pow_comp, X_comp, zero_comp,
    mul_zero] at hode
  have h1Y2 : (1 - Y ^ 2 : K[X]) = 4 * X ^ 2 * (1 - X ^ 2) := by dsimp [Y]; ring
  have hC1 : C (-(1 / 2 : K) - ν) + C (ν + -(1 / 2) + 2) = 1 := by
    rw [← map_add, show -(1 / 2 : K) - ν + (ν + -(1 / 2) + 2) = 1 by ring, map_one]
  have hC2 : (2 : K[X]) * C (ν + -(1 / 2) + 2) = C (2 * ν + 3) := by
    rw [← C_ofNat 2, ← map_mul]; congr 1; ring
  have hlin : (C (-(1 / 2 : K) - ν) - C (ν + -(1 / 2) + 2) * Y : K[X]) =
      1 - C (2 * ν + 3) * X ^ 2 := by
    dsimp [Y]; linear_combination hC1 - X ^ 2 * hC2
  have heig : (4 : K[X]) * C ((m : K) * ((m : K) + ν + -(1 / 2) + 1)) =
      C (((2 * m : ℕ) : K) * (((2 * m : ℕ) : K) + ν + ν + 1)) := by
    rw [← C_ofNat 4, ← map_mul]; congr 1
    push_cast
    have h42 : (4 : K) * (-(1 / 2 : K) + 1) = 2 := by norm_num
    linear_combination (m : K) * h42
  have h0 : C (ν - ν) = (0 : K[X]) := by rw [sub_self, map_zero]
  have h23 : (C (2 * ν + 3) : K[X]) = C (ν + ν + 2) + 1 := by
    rw [← map_one C, ← map_add]; congr 1; ring
  rw [h1Y2, hlin] at hode
  change (1 - X ^ 2) * (P.comp Y).derivative.derivative +
      (C (ν - ν) - C (ν + ν + 2) * X) * (P.comp Y).derivative +
      C (((2 * m : ℕ) : K) * (((2 * m : ℕ) : K) + ν + ν + 1)) * (P.comp Y) = 0
  rw [deriv_deriv_comp_two_X_sq_sub_one P, deriv_comp_two_X_sq_sub_one P, h0, zero_sub, ← heig]
  linear_combination hode + 4 * X ^ 2 * (P.derivative.comp Y) * h23

private lemma ode_odd_comp {K : Type*} [Field K] [CharZero K] (ν : K) (m : ℕ) :
    let Q := X * (jacobiPoly K ν (1 / 2) m).comp (2 * X ^ 2 - 1)
    (1 - X ^ 2) * Q.derivative.derivative +
      (C (ν - ν) - C (ν + ν + 2) * X) * Q.derivative +
      C (((2 * m + 1 : ℕ) : K) * (((2 * m + 1 : ℕ) : K) + ν + ν + 1)) * Q = 0 := by
  intro Q
  set Y : K[X] := 2 * X ^ 2 - 1
  set P := jacobiPoly K ν (1 / 2) m
  have hode := congrArg (fun R ↦ (4 : K[X]) * X * R.comp Y) (jacobiPoly_ode K ν (1 / 2) m)
  simp only [add_comp, mul_comp, sub_comp, C_comp, one_comp, pow_comp, X_comp, zero_comp,
    mul_zero] at hode
  have h1Y2 : (1 - Y ^ 2 : K[X]) = 4 * X ^ 2 * (1 - X ^ 2) := by dsimp [Y]; ring
  have hC1 : C ((1 / 2 : K) - ν) + C (ν + 1 / 2 + 2) = 3 := by
    rw [← map_add, show (1 / 2 : K) - ν + (ν + 1 / 2 + 2) = 3 by ring, map_ofNat]
  have hC2 : (2 : K[X]) * C (ν + 1 / 2 + 2) = C (2 * ν + 2) + 3 := by
    rw [← C_ofNat 2, ← map_mul, ← C_ofNat 3, ← map_add]; congr 1; ring
  have hlin : (C ((1 / 2 : K) - ν) - C (ν + 1 / 2 + 2) * Y : K[X]) =
      3 * (1 - X ^ 2) - C (2 * ν + 2) * X ^ 2 := by
    dsimp [Y]; linear_combination hC1 - X ^ 2 * hC2
  have heig : (4 : K[X]) * C ((m : K) * ((m : K) + ν + 1 / 2 + 1)) + C (2 * ν + 2) =
      C (((2 * m + 1 : ℕ) : K) * (((2 * m + 1 : ℕ) : K) + ν + ν + 1)) := by
    rw [← C_ofNat 4, ← map_mul, ← map_add]; congr 1
    push_cast
    have h42 : (4 : K) * (1 / 2 : K) = 2 := by norm_num
    linear_combination (m : K) * h42
  have h0 : C (ν - ν) = (0 : K[X]) := by rw [sub_self, map_zero]
  have h22 : (C (2 * ν + 2) : K[X]) = C (ν + ν + 2) := by congr 1; ring
  rw [h1Y2, hlin] at hode
  have hQd1 : Q.derivative = P.comp Y + 4 * X ^ 2 * (P.derivative.comp Y) := by
    dsimp [Q]; rw [derivative_mul, derivative_X, one_mul, deriv_comp_two_X_sq_sub_one]; ring
  have hQd2 : Q.derivative.derivative =
      12 * X * (P.derivative.comp Y) + 16 * X ^ 3 * (P.derivative.derivative.comp Y) := by
    rw [hQd1, derivative_add, deriv_comp_two_X_sq_sub_one, derivative_mul, derivative_mul,
      derivative_ofNat, zero_mul, zero_add, derivative_X_pow, deriv_comp_two_X_sq_sub_one]
    simp only [Nat.cast_ofNat, map_ofNat]; ring
  rw [hQd2, hQd1, h0, zero_sub, ← h22, ← heig]
  dsimp only [Q]
  linear_combination hode

/-- Cleared quadratic transformation for even-degree symmetric Jacobi polynomials over any
characteristic-zero field `K` (assuming `k + 2 * m + 2 * ν + 1 ≠ 0` for all `k < 2 * m`). -/
theorem choose_mul_jacobiPoly_two_mul {K : Type*} [Field K] [CharZero K] (ν : K) (m : ℕ)
    (hreg : ∀ k < 2 * m, (k : K) + 2 * m + ν + ν + 1 ≠ 0) :
    C (Ring.choose (ν + m) m) * jacobiPoly K ν ν (2 * m) =
      C (Ring.choose (ν + 2 * m) (2 * m)) * (jacobiPoly K ν (-(1 / 2)) m).comp (2 * X ^ 2 - 1) := by
  set Q := (jacobiPoly K ν (-(1 / 2)) m).comp (2 * X ^ 2 - 1)
  have hdeg : Q.natDegree ≤ 2 * m := by
    refine (natDegree_comp_le).trans ?_
    calc (jacobiPoly K ν (-(1 / 2)) m).natDegree * (2 * X ^ 2 - 1 : K[X]).natDegree
        ≤ m * 2 := Nat.mul_le_mul (natDegree_jacobiPoly_le K ν (-(1 / 2)) m) (by compute_degree!)
      _ = 2 * m := by ring
  have huniq := eq_C_mul_jacobiPoly_of_ode ν ν (2 * m)
    (fun k hk ↦ by push_cast; exact hreg k hk) hdeg (ode_even_comp ν m)
  set c := Q.coeff (2 * m) / (jacobiPoly K ν ν (2 * m)).coeff (2 * m)
  have hev := congrArg (eval (1 : K)) huniq
  simp only [Q, eval_comp, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one,
    eval_C, one_pow, mul_one, show (2 : K) - 1 = 1 by ring, eval_one_jacobiPoly] at hev
  rw [show ν + (2 * m : ℕ) = ν + 2 * (m : K) by push_cast; ring] at hev
  have hmul := congrArg (C (Ring.choose (ν + 2 * (m : K)) (2 * m)) * ·) huniq
  rw [← mul_assoc, ← map_mul, mul_comm (Ring.choose (ν + 2 * (m : K)) (2 * m)) c, ← hev] at hmul
  exact hmul.symm

/-- Quadratic transformation for real even-degree symmetric Jacobi polynomials (`-1 < ν`). -/
theorem jacobiPoly_two_mul_eq_comp {ν : ℝ} (hν : -1 < ν) (m : ℕ) :
    jacobiPoly ℝ ν ν (2 * m) =
      C (Ring.choose (ν + 2 * m) (2 * m) / Ring.choose (ν + m) m) *
        (jacobiPoly ℝ ν (-(1 / 2)) m).comp (2 * X ^ 2 - 1) := by
  have hreg : ∀ k < 2 * m, (k : ℝ) + 2 * m + ν + ν + 1 ≠ 0 := fun k hk ↦ by
    have hm1 : (1 : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : 1 ≤ 2 * m)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc_pos := ring_choose_add_pos hν m
  have hcleared := choose_mul_jacobiPoly_two_mul ν m hreg
  have hdiv := congrArg (C (Ring.choose (ν + m) m)⁻¹ * ·) hcleared
  rwa [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc_pos.ne', map_one,
    one_mul, mul_comm (Ring.choose (ν + m) m)⁻¹ _, ← div_eq_mul_inv] at hdiv

/-- Cleared quadratic transformation for odd-degree symmetric Jacobi polynomials over any
characteristic-zero field `K` (assuming `k + (2 * m + 1) + 2 * ν + 1 ≠ 0` for all
`k < 2 * m + 1`). -/
theorem choose_mul_jacobiPoly_two_mul_add_one {K : Type*} [Field K] [CharZero K] (ν : K) (m : ℕ)
    (hreg : ∀ k < 2 * m + 1, (k : K) + (2 * m + 1 : ℕ) + ν + ν + 1 ≠ 0) :
    C (Ring.choose (ν + m) m) * jacobiPoly K ν ν (2 * m + 1) =
      C (Ring.choose (ν + 2 * m + 1) (2 * m + 1)) * X *
        (jacobiPoly K ν (1 / 2) m).comp (2 * X ^ 2 - 1) := by
  set Q := X * (jacobiPoly K ν (1 / 2) m).comp (2 * X ^ 2 - 1)
  have hdeg : Q.natDegree ≤ 2 * m + 1 := by
    refine (natDegree_mul_le).trans ?_
    have hcomp : ((jacobiPoly K ν (1 / 2) m).comp (2 * X ^ 2 - 1)).natDegree ≤ 2 * m := by
      refine (natDegree_comp_le).trans ?_
      calc (jacobiPoly K ν (1 / 2) m).natDegree * (2 * X ^ 2 - 1 : K[X]).natDegree
          ≤ m * 2 := Nat.mul_le_mul (natDegree_jacobiPoly_le K ν (1 / 2) m) (by compute_degree!)
        _ = 2 * m := by ring
    calc (X : K[X]).natDegree + ((jacobiPoly K ν (1 / 2) m).comp (2 * X ^ 2 - 1)).natDegree
        ≤ 1 + 2 * m := Nat.add_le_add natDegree_X_le hcomp
      _ = 2 * m + 1 := by omega
  have huniq := eq_C_mul_jacobiPoly_of_ode ν ν (2 * m + 1) hreg hdeg (ode_odd_comp ν m)
  set c := Q.coeff (2 * m + 1) / (jacobiPoly K ν ν (2 * m + 1)).coeff (2 * m + 1)
  have hev := congrArg (eval (1 : K)) huniq
  simp only [Q, eval_mul, eval_comp, eval_sub, eval_ofNat, eval_pow, eval_X, eval_one,
    eval_C, one_pow, mul_one, one_mul, show (2 : K) - 1 = 1 by ring, eval_one_jacobiPoly] at hev
  rw [show ν + ((2 * m + 1 : ℕ) : K) = ν + 2 * (m : K) + 1 by push_cast; ring] at hev
  have hmul := congrArg (C (Ring.choose (ν + 2 * (m : K) + 1) (2 * m + 1)) * ·) huniq
  dsimp only [Q] at hmul
  have hR : C (Ring.choose (ν + 2 * (m : K) + 1) (2 * m + 1)) *
        (C c * jacobiPoly K ν ν (2 * m + 1)) =
      C (Ring.choose (ν + (m : K)) m) * jacobiPoly K ν ν (2 * m + 1) := by
    rw [← mul_assoc, ← map_mul, mul_comm (Ring.choose (ν + 2 * (m : K) + 1) (2 * m + 1)) c, ← hev]
  rw [hR, ← mul_assoc] at hmul
  exact hmul.symm

/-- Quadratic transformation for real odd-degree symmetric Jacobi polynomials (`-1 < ν`). -/
theorem jacobiPoly_two_mul_add_one_eq_comp {ν : ℝ} (hν : -1 < ν) (m : ℕ) :
    jacobiPoly ℝ ν ν (2 * m + 1) =
      C (Ring.choose (ν + 2 * m + 1) (2 * m + 1) / Ring.choose (ν + m) m) * X *
        (jacobiPoly ℝ ν (1 / 2) m).comp (2 * X ^ 2 - 1) := by
  have hreg : ∀ k < 2 * m + 1, (k : ℝ) + (2 * m + 1 : ℕ) + ν + ν + 1 ≠ 0 := fun k _ ↦ by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]
  have hc_pos := ring_choose_add_pos hν m
  have hcleared := choose_mul_jacobiPoly_two_mul_add_one ν m hreg
  have hdiv := congrArg (C (Ring.choose (ν + m) m)⁻¹ * ·) hcleared
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_pos.ne', map_one, one_mul] at hdiv
  rw [hdiv]
  have hcomm : C (Ring.choose (ν + m) m)⁻¹ *
      (C (Ring.choose (ν + 2 * (m : ℝ) + 1) (2 * m + 1)) * X) =
      C (Ring.choose (ν + 2 * (m : ℝ) + 1) (2 * m + 1) / Ring.choose (ν + m) m) * X := by
    rw [← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm (Ring.choose (ν + m) m)⁻¹ _]
  linear_combination (jacobiPoly ℝ ν (1 / 2) m).comp (2 * X ^ 2 - 1) * hcomm

/-- Explicit ultraspherical connection coefficient `c_{k, n}` expressing `P_n^{(γ, γ)}` in the
basis `{P_k^{(α, α)}}_{k = 0}^n` (`0` when `n < k` or `(n - k) % 2 = 1`). -/
@[expose] def jacobiSymmConnCoeff (γ α : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n ∧ (n - k) % 2 = 0 then
    let m := (n - k) / 2
    (ascPochhammer ℝ k).eval ((n : ℝ) + 2 * γ + 1) *
        (ascPochhammer ℝ m).eval (γ - α) *
        (ascPochhammer ℝ m).eval ((k : ℝ) + (m : ℝ) + γ + 1) /
      ((4 : ℝ) ^ m * (m ! : ℝ) * (ascPochhammer ℝ k).eval ((k : ℝ) + 2 * α + 1) *
        (ascPochhammer ℝ m).eval ((k : ℝ) + α + 3 / 2))
  else 0

/-- Definitional expansion of `Polynomial.jacobiSymmConnCoeff`. -/
theorem jacobiSymmConnCoeff_def (γ α : ℝ) (n k : ℕ) :
    jacobiSymmConnCoeff γ α n k =
      if k ≤ n ∧ (n - k) % 2 = 0 then
        let m := (n - k) / 2
        (ascPochhammer ℝ k).eval ((n : ℝ) + 2 * γ + 1) *
            (ascPochhammer ℝ m).eval (γ - α) *
            (ascPochhammer ℝ m).eval ((k : ℝ) + (m : ℝ) + γ + 1) /
          ((4 : ℝ) ^ m * (m ! : ℝ) * (ascPochhammer ℝ k).eval ((k : ℝ) + 2 * α + 1) *
            (ascPochhammer ℝ m).eval ((k : ℝ) + α + 3 / 2))
      else 0 :=
  rfl

/-- Vanishing of `jacobiSymmConnCoeff γ α n k` for `n < k`. -/
@[simp, grind =]
theorem jacobiSymmConnCoeff_of_lt {γ α : ℝ} {n k : ℕ} (hk : n < k) :
    jacobiSymmConnCoeff γ α n k = 0 := by
  rw [jacobiSymmConnCoeff_def, ite_eq_right (fun h ↦ by omega)]

/-- Vanishing of `jacobiSymmConnCoeff γ α n k` when `n - k` is odd. -/
@[simp, grind =]
theorem jacobiSymmConnCoeff_of_odd_sub {γ α : ℝ} {n k : ℕ} (hodd : (n - k) % 2 = 1) :
    jacobiSymmConnCoeff γ α n k = 0 := by
  rw [jacobiSymmConnCoeff_def, ite_eq_right (fun h ↦ by omega)]

/-- Diagonal symmetric connection coefficient
`c_{n, n} = (n + 2γ + 1)_n / (n + 2α + 1)_n`. -/
theorem jacobiSymmConnCoeff_self (γ α : ℝ) (n : ℕ) :
    jacobiSymmConnCoeff γ α n n =
      (ascPochhammer ℝ n).eval ((n : ℝ) + 2 * γ + 1) /
        (ascPochhammer ℝ n).eval ((n : ℝ) + 2 * α + 1) := by
  simp [jacobiSymmConnCoeff_def]

/-- Diagonal symmetric self-expansion coefficient equals `1` when `-1 < α`. -/
@[simp, grind =]
theorem jacobiSymmConnCoeff_diag_self {α : ℝ} (hα : -1 < α) (n : ℕ) :
    jacobiSymmConnCoeff α α n n = 1 := by
  rw [jacobiSymmConnCoeff_self]
  cases n with
  | zero => simp
  | succ m =>
    have hpos : 0 < (ascPochhammer ℝ (m + 1)).eval (((m + 1 : ℕ) : ℝ) + 2 * α + 1) :=
      ascPochhammer_eval_pos_of_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]) (m + 1)
    exact div_self hpos.ne'

/-- Strict positivity of `jacobiSymmConnCoeff γ α n k` when `-1 < α < γ`, `k ≤ n`, and
`k % 2 = n % 2`. -/
theorem jacobiSymmConnCoeff_pos {γ α : ℝ} (hα : -1 < α) (hαγ : α < γ) {n k : ℕ}
    (hk : k ≤ n) (hpar : k % 2 = n % 2) :
    0 < jacobiSymmConnCoeff γ α n k := by
  have heven : (n - k) % 2 = 0 := by omega
  rw [jacobiSymmConnCoeff_def, ite_eq_left ⟨hk, heven⟩]
  dsimp only
  set m := (n - k) / 2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : 0 < (ascPochhammer ℝ k).eval ((n : ℝ) + 2 * γ + 1) := by
    cases k with
    | zero => simp
    | succ k' =>
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      exact ascPochhammer_eval_pos_of_pos (by linarith) (k' + 1)
  have h2 : 0 < (ascPochhammer ℝ m).eval (γ - α) :=
    ascPochhammer_eval_pos_of_pos (sub_pos.mpr hαγ) m
  have h3 : 0 < (ascPochhammer ℝ m).eval ((k : ℝ) + (m : ℝ) + γ + 1) :=
    ascPochhammer_eval_pos_of_pos (by linarith) m
  have h4 : (0 : ℝ) < (4 : ℝ) ^ m * (m ! : ℝ) :=
    mul_pos (pow_pos (by norm_num) m) (Nat.cast_pos.mpr m.factorial_pos)
  have h5 : 0 < (ascPochhammer ℝ k).eval ((k : ℝ) + 2 * α + 1) := by
    cases k with
    | zero => simp
    | succ k' =>
      have hk'0 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
      exact ascPochhammer_eval_pos_of_pos (by push_cast; linarith) _
  have h6 : 0 < (ascPochhammer ℝ m).eval ((k : ℝ) + α + 3 / 2) :=
    ascPochhammer_eval_pos_of_pos (by linarith) m
  positivity

/-- Nonnegativity of `jacobiSymmConnCoeff γ α n k` for all `n, k : ℕ` when `-1 < α ≤ γ`. -/
theorem jacobiSymmConnCoeff_nonneg {γ α : ℝ} (hα : -1 < α) (hαγ : α ≤ γ) (n k : ℕ) :
    0 ≤ jacobiSymmConnCoeff γ α n k := by
  by_cases hcond : k ≤ n ∧ (n - k) % 2 = 0
  · rcases eq_or_lt_of_le hαγ with rfl | hlt
    · rcases eq_or_lt_of_le hcond.1 with rfl | hklt
      · rw [jacobiSymmConnCoeff_diag_self hα]; exact zero_le_one
      · rw [jacobiSymmConnCoeff_def, ite_eq_left hcond, sub_self]
        dsimp only
        have hmpos : 1 ≤ (n - k) / 2 := by omega
        rw [show (n - k) / 2 = (n - k) / 2 - 1 + 1 by omega, ascPochhammer_succ_left, eval_mul,
          eval_X, zero_mul, mul_zero, zero_mul, zero_div]
    · exact (jacobiSymmConnCoeff_pos hα hlt hcond.1 (by omega)).le
  · rw [jacobiSymmConnCoeff_def, ite_eq_right hcond]

private lemma sum_range_two_mul_add_one_filter_even {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    (hodd : ∀ j : ℕ, f (2 * j + 1) = 0) :
    ∀ M : ℕ, ∑ k ∈ range (2 * M + 1), f k = ∑ j ∈ range (M + 1), f (2 * j)
  | 0 => by simp
  | M + 1 => by
    rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ _ (M + 1), sum_range_two_mul_add_one_filter_even f hodd M, hodd M, add_zero]
    ring_nf

private lemma sum_range_two_mul_add_two_filter_odd {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    (heven : ∀ j : ℕ, f (2 * j) = 0) :
    ∀ M : ℕ, ∑ k ∈ range (2 * M + 2), f k = ∑ j ∈ range (M + 1), f (2 * j + 1)
  | 0 => by
    rw [sum_range_succ, sum_range_one, heven 0, zero_add, sum_range_one, mul_zero, zero_add]
  | M + 1 => by
    rw [show 2 * (M + 1) + 2 = (2 * M + 2) + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ _ (M + 1), sum_range_two_mul_add_two_filter_odd f heven M,
      show 2 * M + 2 = 2 * (M + 1) by omega, heven (M + 1), add_zero,
      show 2 * (M + 1) + 1 = 2 * M + 3 by omega]

private lemma symm_conn_coeff_even_eq {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) {M j : ℕ}
    (hjm : j ≤ M) :
    (Ring.choose (γ + 2 * (M : ℝ)) (2 * M) / Ring.choose (γ + (M : ℝ)) M) *
        jacobiAlphaConnCoeff γ α (-(1 / 2)) M j *
        (Ring.choose (α + (j : ℝ)) j / Ring.choose (α + 2 * (j : ℝ)) (2 * j)) =
      jacobiSymmConnCoeff γ α (2 * M) (2 * j) := by
  set m := M - j
  have hjm_eq : (2 * M - 2 * j) / 2 = m := by omega
  have h1 := ring_choose_add_pos hγ M
  have h2 := ring_choose_add_pos hα (2 * j)
  have hc_γ2 : ((2 * M)! : ℝ) * Ring.choose (γ + 2 * (M : ℝ)) (2 * M) =
      (ascPochhammer ℝ (2 * M)).eval (γ + 1) := by
    have h := factorial_mul_ringChoose (γ + 1) (2 * M)
    rwa [show γ + 1 + ((2 * M : ℕ) : ℝ) - 1 = γ + 2 * (M : ℝ) by push_cast; ring] at h
  have hc_γ1 : (M ! : ℝ) * Ring.choose (γ + (M : ℝ)) M = (ascPochhammer ℝ M).eval (γ + 1) := by
    have h := factorial_mul_ringChoose (γ + 1) M
    rwa [show γ + 1 + (M : ℝ) - 1 = γ + (M : ℝ) by ring] at h
  have hc_α1 : (j ! : ℝ) * Ring.choose (α + (j : ℝ)) j = (ascPochhammer ℝ j).eval (α + 1) := by
    have h := factorial_mul_ringChoose (α + 1) j
    rwa [show α + 1 + (j : ℝ) - 1 = α + (j : ℝ) by ring] at h
  have hc_α2 : ((2 * j)! : ℝ) * Ring.choose (α + 2 * (j : ℝ)) (2 * j) =
      (ascPochhammer ℝ (2 * j)).eval (α + 1) := by
    have h := factorial_mul_ringChoose (α + 1) (2 * j)
    rwa [show α + 1 + ((2 * j : ℕ) : ℝ) - 1 = α + 2 * (j : ℝ) by push_cast; ring] at h
  have hpoch_γ : (ascPochhammer ℝ (2 * M)).eval (γ + 1) =
      (ascPochhammer ℝ M).eval (γ + 1) * (ascPochhammer ℝ j).eval (γ + (M : ℝ) + 1) *
        (ascPochhammer ℝ m).eval (γ + (M : ℝ) + (j : ℝ) + 1) := by
    rw [show 2 * M = M + (j + m) by omega, ascPochhammer_eval_add, ascPochhammer_eval_add]
    ring_nf
  have hpoch_α : (ascPochhammer ℝ (2 * j)).eval (α + 1) =
      (ascPochhammer ℝ j).eval (α + 1) * (ascPochhammer ℝ j).eval (α + (j : ℝ) + 1) := by
    rw [show 2 * j = j + j by omega, ascPochhammer_eval_add, add_right_comm α (1 : ℝ) (j : ℝ)]
  have hfac_2M : ((2 * M)! : ℝ) = (4 : ℝ) ^ M * (M ! : ℝ) * (ascPochhammer ℝ M).eval (1 / 2) := by
    have h := ascPochhammer_two_mul_eval (1 / 2) M
    rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, ascPochhammer_eval_one,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ascPochhammer_eval_one] at h
    rw [h]; ring
  have hfac_2j : ((2 * j)! : ℝ) = (4 : ℝ) ^ j * (j ! : ℝ) * (ascPochhammer ℝ j).eval (1 / 2) := by
    have h := ascPochhammer_two_mul_eval (1 / 2) j
    rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, ascPochhammer_eval_one,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ascPochhammer_eval_one] at h
    rw [h]; ring
  have hhalf_M : (ascPochhammer ℝ M).eval (1 / 2) =
      (ascPochhammer ℝ j).eval (1 / 2) * (ascPochhammer ℝ m).eval ((j : ℝ) + 1 / 2) := by
    rw [show M = j + m by omega, ascPochhammer_eval_add, add_comm (1 / 2 : ℝ) (j : ℝ)]
  have hdup_γ : (ascPochhammer ℝ (2 * j)).eval (((2 * M : ℕ) : ℝ) + 2 * γ + 1) =
      (4 : ℝ) ^ j * (ascPochhammer ℝ j).eval ((M : ℝ) + γ + 1 / 2) *
        (ascPochhammer ℝ j).eval (γ + (M : ℝ) + 1) := by
    have h := ascPochhammer_two_mul_eval ((M : ℝ) + γ + 1 / 2) j
    rw [show 2 * ((M : ℝ) + γ + 1 / 2) = ((2 * M : ℕ) : ℝ) + 2 * γ + 1 by push_cast; ring,
      show (M : ℝ) + γ + 1 / 2 + 1 / 2 = γ + (M : ℝ) + 1 by ring] at h
    exact h
  have hdup_α : (ascPochhammer ℝ (2 * j)).eval (((2 * j : ℕ) : ℝ) + 2 * α + 1) =
      (4 : ℝ) ^ j * (ascPochhammer ℝ j).eval ((j : ℝ) + α + 1 / 2) *
        (ascPochhammer ℝ j).eval (α + (j : ℝ) + 1) := by
    have h := ascPochhammer_two_mul_eval ((j : ℝ) + α + 1 / 2) j
    rw [show 2 * ((j : ℝ) + α + 1 / 2) = ((2 * j : ℕ) : ℝ) + 2 * α + 1 by push_cast; ring,
      show (j : ℝ) + α + 1 / 2 + 1 / 2 = α + (j : ℝ) + 1 by ring] at h
    exact h
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h_γ_pos : (ascPochhammer ℝ M).eval (γ + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) M).ne'
  have h_α_pos : (ascPochhammer ℝ j).eval (α + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) j).ne'
  have h_αj_pos : (ascPochhammer ℝ j).eval (α + (j : ℝ) + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) j).ne'
  have h_halfj_pos : (ascPochhammer ℝ j).eval (1 / 2) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by norm_num) j).ne'
  have h_halfm_pos : (ascPochhammer ℝ m).eval ((j : ℝ) + 1 / 2) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) m).ne'
  have h_αhalf_pos : (ascPochhammer ℝ j).eval ((j : ℝ) + α + 1 / 2) ≠ 0 := by
    cases j with
    | zero => simp
    | succ j' =>
      have hj'0 : (0 : ℝ) ≤ j' := Nat.cast_nonneg j'
      exact (ascPochhammer_eval_pos_of_pos (by push_cast; linarith) (j' + 1)).ne'
  have h_αm_pos : (ascPochhammer ℝ m).eval (2 * (j : ℝ) + α + 3 / 2) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) m).ne'
  have hMf : (M ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.factorial_ne_zero
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have h2Mf : ((2 * M)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * M).factorial_ne_zero
  have h2jf : ((2 * j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * j).factorial_ne_zero
  have h4j : (4 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have h4m : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have h4M : (4 : ℝ) ^ M = (4 : ℝ) ^ j * (4 : ℝ) ^ m := by rw [← pow_add, show j + m = M by omega]
  have hratio_γ : Ring.choose (γ + 2 * (M : ℝ)) (2 * M) / Ring.choose (γ + (M : ℝ)) M =
      (ascPochhammer ℝ j).eval (γ + (M : ℝ) + 1) *
          (ascPochhammer ℝ m).eval (γ + (M : ℝ) + (j : ℝ) + 1) /
        ((4 : ℝ) ^ M * (ascPochhammer ℝ j).eval (1 / 2) *
          (ascPochhammer ℝ m).eval ((j : ℝ) + 1 / 2)) := by
    have e1 : Ring.choose (γ + 2 * (M : ℝ)) (2 * M) =
        (ascPochhammer ℝ (2 * M)).eval (γ + 1) / ((2 * M)! : ℝ) := (eq_div_iff h2Mf).mpr (by
          rw [mul_comm, hc_γ2])
    have e2 : Ring.choose (γ + (M : ℝ)) M =
        (ascPochhammer ℝ M).eval (γ + 1) / (M ! : ℝ) := (eq_div_iff hMf).mpr (by
          rw [mul_comm, hc_γ1])
    rw [e1, e2, hpoch_γ, hfac_2M, hhalf_M, h4M]
    field_simp [h_γ_pos, h_halfj_pos, h_halfm_pos, hMf, h4j, h4m]
  have hratio_α : Ring.choose (α + (j : ℝ)) j / Ring.choose (α + 2 * (j : ℝ)) (2 * j) =
      (4 : ℝ) ^ j * (ascPochhammer ℝ j).eval (1 / 2) /
        (ascPochhammer ℝ j).eval (α + (j : ℝ) + 1) := by
    have e1 : Ring.choose (α + (j : ℝ)) j =
        (ascPochhammer ℝ j).eval (α + 1) / (j ! : ℝ) := (eq_div_iff hjf).mpr (by
          rw [mul_comm, hc_α1])
    have e2 : Ring.choose (α + 2 * (j : ℝ)) (2 * j) =
        (ascPochhammer ℝ (2 * j)).eval (α + 1) / ((2 * j)! : ℝ) := (eq_div_iff h2jf).mpr (by
          rw [mul_comm, hc_α2])
    rw [e1, e2, hpoch_α, hfac_2j]
    field_simp [h_α_pos, h_αj_pos, h_halfj_pos, hjf, h4j]
  rw [hratio_γ, hratio_α, jacobiAlphaConnCoeff_def, ite_eq_left hjm, jacobiSymmConnCoeff_def,
    ite_eq_left ⟨Nat.mul_le_mul_left 2 hjm, by omega⟩]
  dsimp only
  rw [hjm_eq, show M - j = m from rfl, hdup_γ, hdup_α]
  have harg1 : (M : ℝ) + γ + -(1 / 2 : ℝ) + 1 = (M : ℝ) + γ + 1 / 2 := by ring
  have harg2 : (j : ℝ) + -(1 / 2 : ℝ) + 1 = (j : ℝ) + 1 / 2 := by ring
  have harg3 : (j : ℝ) + α + -(1 / 2 : ℝ) + 1 = (j : ℝ) + α + 1 / 2 := by ring
  have harg4 : 2 * (j : ℝ) + α + -(1 / 2 : ℝ) + 2 = 2 * (j : ℝ) + α + 3 / 2 := by ring
  have harg5 : ((2 * j : ℕ) : ℝ) + (m : ℝ) + γ + 1 = γ + (M : ℝ) + (j : ℝ) + 1 := by
    have : (M : ℝ) + (j : ℝ) = 2 * (j : ℝ) + (m : ℝ) := by
      exact_mod_cast (by omega : M + j = 2 * j + m)
    push_cast; linear_combination -this
  have harg6 : ((2 * j : ℕ) : ℝ) + α + 3 / 2 = 2 * (j : ℝ) + α + 3 / 2 := by push_cast; ring
  rw [harg1, harg2, harg3, harg4, harg5, harg6, h4M]
  set p_hj := (ascPochhammer ℝ j).eval (1 / 2)
  set p_hm := (ascPochhammer ℝ m).eval ((j : ℝ) + 1 / 2)
  set p_αj := (ascPochhammer ℝ j).eval (α + (j : ℝ) + 1)
  set p_αh := (ascPochhammer ℝ j).eval ((j : ℝ) + α + 1 / 2)
  set p_αm := (ascPochhammer ℝ m).eval (2 * (j : ℝ) + α + 3 / 2)
  have hp_hj : p_hj ≠ 0 := h_halfj_pos
  have hp_hm : p_hm ≠ 0 := h_halfm_pos
  have hp_αj : p_αj ≠ 0 := h_αj_pos
  have hp_αh : p_αh ≠ 0 := h_αhalf_pos
  have hp_αm : p_αm ≠ 0 := h_αm_pos
  field_simp [h4j, h4m, hMf, hjf, hmf, hp_hj, hp_hm, hp_αj, hp_αh, hp_αm]

private lemma symm_conn_coeff_odd_eq {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) {M j : ℕ}
    (hjm : j ≤ M) :
    (Ring.choose (γ + 2 * (M : ℝ) + 1) (2 * M + 1) / Ring.choose (γ + (M : ℝ)) M) *
        jacobiAlphaConnCoeff γ α (1 / 2) M j *
        (Ring.choose (α + (j : ℝ)) j / Ring.choose (α + 2 * (j : ℝ) + 1) (2 * j + 1)) =
      jacobiSymmConnCoeff γ α (2 * M + 1) (2 * j + 1) := by
  set m := M - j
  have hjm_eq : (2 * M + 1 - (2 * j + 1)) / 2 = m := by omega
  have hc_γ2 : ((2 * M + 1)! : ℝ) * Ring.choose (γ + 2 * (M : ℝ) + 1) (2 * M + 1) =
      (ascPochhammer ℝ (2 * M + 1)).eval (γ + 1) := by
    have h := factorial_mul_ringChoose (γ + 1) (2 * M + 1)
    rwa [show γ + 1 + ((2 * M + 1 : ℕ) : ℝ) - 1 = γ + 2 * (M : ℝ) + 1 by push_cast; ring] at h
  have hc_γ1 : (M ! : ℝ) * Ring.choose (γ + (M : ℝ)) M = (ascPochhammer ℝ M).eval (γ + 1) := by
    have h := factorial_mul_ringChoose (γ + 1) M
    rwa [show γ + 1 + (M : ℝ) - 1 = γ + (M : ℝ) by ring] at h
  have hc_α1 : (j ! : ℝ) * Ring.choose (α + (j : ℝ)) j = (ascPochhammer ℝ j).eval (α + 1) := by
    have h := factorial_mul_ringChoose (α + 1) j
    rwa [show α + 1 + (j : ℝ) - 1 = α + (j : ℝ) by ring] at h
  have hc_α2 : ((2 * j + 1)! : ℝ) * Ring.choose (α + 2 * (j : ℝ) + 1) (2 * j + 1) =
      (ascPochhammer ℝ (2 * j + 1)).eval (α + 1) := by
    have h := factorial_mul_ringChoose (α + 1) (2 * j + 1)
    rwa [show α + 1 + ((2 * j + 1 : ℕ) : ℝ) - 1 = α + 2 * (j : ℝ) + 1 by push_cast; ring] at h
  have hpoch_γ : (ascPochhammer ℝ (2 * M + 1)).eval (γ + 1) =
      (ascPochhammer ℝ M).eval (γ + 1) * (ascPochhammer ℝ (j + 1)).eval (γ + (M : ℝ) + 1) *
        (ascPochhammer ℝ m).eval (γ + (M : ℝ) + (j : ℝ) + 2) := by
    rw [show 2 * M + 1 = M + ((j + 1) + m) by omega, ascPochhammer_eval_add,
      ascPochhammer_eval_add]
    push_cast; ring_nf
  have hpoch_α : (ascPochhammer ℝ (2 * j + 1)).eval (α + 1) =
      (ascPochhammer ℝ j).eval (α + 1) * (ascPochhammer ℝ (j + 1)).eval (α + (j : ℝ) + 1) := by
    rw [show 2 * j + 1 = j + (j + 1) by omega, ascPochhammer_eval_add,
      add_right_comm α (1 : ℝ) (j : ℝ)]
  have hfac_2M : ((2 * M + 1)! : ℝ) =
      (4 : ℝ) ^ M * (M ! : ℝ) * (ascPochhammer ℝ M).eval (3 / 2) := by
    have h := ascPochhammer_two_mul_add_one_eval (1 / 2) M
    rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, ascPochhammer_eval_one,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ascPochhammer_eval_one,
      ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      show (2 : ℝ) ^ (2 * M + 1) = 2 * (4 : ℝ) ^ M by rw [pow_succ', pow_mul]; norm_num] at h
    rw [h]; ring
  have hfac_2j : ((2 * j + 1)! : ℝ) =
      (4 : ℝ) ^ j * (j ! : ℝ) * (ascPochhammer ℝ j).eval (3 / 2) := by
    have h := ascPochhammer_two_mul_add_one_eval (1 / 2) j
    rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, ascPochhammer_eval_one,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ascPochhammer_eval_one,
      ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      show (2 : ℝ) ^ (2 * j + 1) = 2 * (4 : ℝ) ^ j by rw [pow_succ', pow_mul]; norm_num] at h
    rw [h]; ring
  have hhalf_M : (ascPochhammer ℝ M).eval (3 / 2) =
      (ascPochhammer ℝ j).eval (3 / 2) * (ascPochhammer ℝ m).eval ((j : ℝ) + 3 / 2) := by
    rw [show M = j + m by omega, ascPochhammer_eval_add, add_comm (3 / 2 : ℝ) (j : ℝ)]
  have hdup_γ : (ascPochhammer ℝ (2 * j + 1)).eval (((2 * M + 1 : ℕ) : ℝ) + 2 * γ + 1) =
      (2 : ℝ) ^ (2 * j + 1) * (ascPochhammer ℝ (j + 1)).eval (γ + (M : ℝ) + 1) *
        (ascPochhammer ℝ j).eval ((M : ℝ) + γ + 3 / 2) := by
    have h := ascPochhammer_two_mul_add_one_eval (γ + (M : ℝ) + 1) j
    rw [show 2 * (γ + (M : ℝ) + 1) = ((2 * M + 1 : ℕ) : ℝ) + 2 * γ + 1 by push_cast; ring,
      show γ + (M : ℝ) + 1 + 1 / 2 = (M : ℝ) + γ + 3 / 2 by ring] at h
    exact h
  have hdup_α : (ascPochhammer ℝ (2 * j + 1)).eval (((2 * j + 1 : ℕ) : ℝ) + 2 * α + 1) =
      (2 : ℝ) ^ (2 * j + 1) * (ascPochhammer ℝ (j + 1)).eval (α + (j : ℝ) + 1) *
        (ascPochhammer ℝ j).eval ((j : ℝ) + α + 3 / 2) := by
    have h := ascPochhammer_two_mul_add_one_eval (α + (j : ℝ) + 1) j
    rw [show 2 * (α + (j : ℝ) + 1) = ((2 * j + 1 : ℕ) : ℝ) + 2 * α + 1 by push_cast; ring,
      show α + (j : ℝ) + 1 + 1 / 2 = (j : ℝ) + α + 3 / 2 by ring] at h
    exact h
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h_γ_pos : (ascPochhammer ℝ M).eval (γ + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) M).ne'
  have h_α_pos : (ascPochhammer ℝ j).eval (α + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) j).ne'
  have h_αj1_pos : (ascPochhammer ℝ (j + 1)).eval (α + (j : ℝ) + 1) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) (j + 1)).ne'
  have h_halfj_pos : (ascPochhammer ℝ j).eval (3 / 2) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by norm_num) j).ne'
  have h_halfm_pos : (ascPochhammer ℝ m).eval ((j : ℝ) + 3 / 2) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) m).ne'
  have h_αhalf_pos : (ascPochhammer ℝ j).eval ((j : ℝ) + α + 3 / 2) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) j).ne'
  have h_αm_pos : (ascPochhammer ℝ m).eval (2 * (j : ℝ) + α + 5 / 2) ≠ 0 :=
    (ascPochhammer_eval_pos_of_pos (by linarith) m).ne'
  have hMf : (M ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.factorial_ne_zero
  have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have h2Mf : ((2 * M + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * M + 1).factorial_ne_zero
  have h2jf : ((2 * j + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * j + 1).factorial_ne_zero
  have h4j : (4 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have h4m : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have h4M : (4 : ℝ) ^ M = (4 : ℝ) ^ j * (4 : ℝ) ^ m := by rw [← pow_add, show j + m = M by omega]
  have hratio_γ : Ring.choose (γ + 2 * (M : ℝ) + 1) (2 * M + 1) / Ring.choose (γ + (M : ℝ)) M =
      (ascPochhammer ℝ (j + 1)).eval (γ + (M : ℝ) + 1) *
          (ascPochhammer ℝ m).eval (γ + (M : ℝ) + (j : ℝ) + 2) /
        ((4 : ℝ) ^ M * (ascPochhammer ℝ j).eval (3 / 2) *
          (ascPochhammer ℝ m).eval ((j : ℝ) + 3 / 2)) := by
    have e1 : Ring.choose (γ + 2 * (M : ℝ) + 1) (2 * M + 1) =
        (ascPochhammer ℝ (2 * M + 1)).eval (γ + 1) / ((2 * M + 1)! : ℝ) := (eq_div_iff h2Mf).mpr
          (by rw [mul_comm, hc_γ2])
    have e2 : Ring.choose (γ + (M : ℝ)) M =
        (ascPochhammer ℝ M).eval (γ + 1) / (M ! : ℝ) := (eq_div_iff hMf).mpr (by
          rw [mul_comm, hc_γ1])
    rw [e1, e2, hpoch_γ, hfac_2M, hhalf_M, h4M]
    field_simp [h_γ_pos, h_halfj_pos, h_halfm_pos, hMf, h4j, h4m]
  have hratio_α : Ring.choose (α + (j : ℝ)) j / Ring.choose (α + 2 * (j : ℝ) + 1) (2 * j + 1) =
      (4 : ℝ) ^ j * (ascPochhammer ℝ j).eval (3 / 2) /
        (ascPochhammer ℝ (j + 1)).eval (α + (j : ℝ) + 1) := by
    have e1 : Ring.choose (α + (j : ℝ)) j =
        (ascPochhammer ℝ j).eval (α + 1) / (j ! : ℝ) := (eq_div_iff hjf).mpr (by
          rw [mul_comm, hc_α1])
    have e2 : Ring.choose (α + 2 * (j : ℝ) + 1) (2 * j + 1) =
        (ascPochhammer ℝ (2 * j + 1)).eval (α + 1) / ((2 * j + 1)! : ℝ) := (eq_div_iff h2jf).mpr
          (by rw [mul_comm, hc_α2])
    rw [e1, e2, hpoch_α, hfac_2j]
    field_simp [h_α_pos, h_αj1_pos, h_halfj_pos, hjf, h4j]
  rw [hratio_γ, hratio_α, jacobiAlphaConnCoeff_def, ite_eq_left hjm, jacobiSymmConnCoeff_def,
    ite_eq_left ⟨by omega, by omega⟩]
  dsimp only
  rw [hjm_eq, show M - j = m from rfl, hdup_γ, hdup_α]
  have harg1 : (M : ℝ) + γ + (1 / 2 : ℝ) + 1 = (M : ℝ) + γ + 3 / 2 := by ring
  have harg2 : (j : ℝ) + (1 / 2 : ℝ) + 1 = (j : ℝ) + 3 / 2 := by ring
  have harg3 : (j : ℝ) + α + (1 / 2 : ℝ) + 1 = (j : ℝ) + α + 3 / 2 := by ring
  have harg4 : 2 * (j : ℝ) + α + (1 / 2 : ℝ) + 2 = 2 * (j : ℝ) + α + 5 / 2 := by ring
  have harg5 : ((2 * j + 1 : ℕ) : ℝ) + (m : ℝ) + γ + 1 = γ + (M : ℝ) + (j : ℝ) + 2 := by
    have : (M : ℝ) + (j : ℝ) = 2 * (j : ℝ) + (m : ℝ) := by
      exact_mod_cast (by omega : M + j = 2 * j + m)
    push_cast; linear_combination -this
  have harg6 : ((2 * j + 1 : ℕ) : ℝ) + α + 3 / 2 = 2 * (j : ℝ) + α + 5 / 2 := by push_cast; ring
  have h2pow_ne : (2 : ℝ) ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [harg1, harg2, harg3, harg4, harg5, harg6, h4M]
  set p_hj := (ascPochhammer ℝ j).eval (3 / 2)
  set p_hm := (ascPochhammer ℝ m).eval ((j : ℝ) + 3 / 2)
  set p_αj := (ascPochhammer ℝ (j + 1)).eval (α + (j : ℝ) + 1)
  set p_αh := (ascPochhammer ℝ j).eval ((j : ℝ) + α + 3 / 2)
  set p_αm := (ascPochhammer ℝ m).eval (2 * (j : ℝ) + α + 5 / 2)
  have hp_hj : p_hj ≠ 0 := h_halfj_pos
  have hp_hm : p_hm ≠ 0 := h_halfm_pos
  have hp_αj : p_αj ≠ 0 := h_αj1_pos
  have hp_αh : p_αh ≠ 0 := h_αhalf_pos
  have hp_αm : p_αm ≠ 0 := h_αm_pos
  field_simp [h4j, h4m, h2pow_ne, hMf, hjf, hmf, hp_hj, hp_hm, hp_αj, hp_αh, hp_αm]

/-- **Symmetric Jacobi (ultraspherical) connection formula**: for all `-1 < α` and `-1 < γ`,
`P_n^{(γ, γ)}` expands in `{P_k^{(α, α)}}_{k = 0}^n` with coefficients
`jacobiSymmConnCoeff γ α n k` (nonnegative when `α ≤ γ`, vanishing when `k ≢ n mod 2`,
and strictly positive on `k ≡ n (mod 2)` when `α < γ`). -/
theorem jacobiPoly_eq_sum_jacobiSymmConnCoeff {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) (n : ℕ) :
    jacobiPoly ℝ γ γ n =
      ∑ k ∈ range (n + 1), C (jacobiSymmConnCoeff γ α n k) * jacobiPoly ℝ α α k := by
  rcases Nat.even_or_odd n with ⟨M, rfl⟩ | ⟨M, rfl⟩
  · rw [← two_mul]
    rw [sum_range_two_mul_add_one_filter_even
      (fun k ↦ C (jacobiSymmConnCoeff γ α (2 * M) k) * jacobiPoly ℝ α α k)
      (fun j ↦ by
        by_cases hj : j < M
        · rw [jacobiSymmConnCoeff_of_odd_sub (by omega), map_zero, zero_mul]
        · rw [jacobiSymmConnCoeff_of_lt (by omega), map_zero, zero_mul])]
    rw [jacobiPoly_two_mul_eq_comp hγ M,
      jacobiPoly_eq_sum_jacobiAlphaConnCoeff hα (by norm_num : (-1 : ℝ) < -(1 / 2)) γ M,
      sum_comp, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [mul_comp, C_comp]
    have hrev := jacobiPoly_two_mul_eq_comp hα j
    have hpos1 := ring_choose_add_pos hα j
    have hpos2 := ring_choose_add_pos hα (2 * j)
    have hprod : (Ring.choose (α + (j : ℝ)) j / Ring.choose (α + 2 * (j : ℝ)) (2 * j)) *
        (Ring.choose (α + 2 * (j : ℝ)) (2 * j) / Ring.choose (α + (j : ℝ)) j) = 1 := by
      have hp2 : Ring.choose (α + 2 * (j : ℝ)) (2 * j) ≠ 0 := by
        rw [show (2 : ℝ) * (j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring]
        exact hpos2.ne'
      rw [div_mul_div_comm, mul_comm (Ring.choose (α + (j : ℝ)) j),
        div_self (mul_ne_zero hp2 hpos1.ne')]
    have hcomp_eq : (jacobiPoly ℝ α (-(1 / 2)) j).comp (2 * X ^ 2 - 1) =
        C (Ring.choose (α + (j : ℝ)) j / Ring.choose (α + 2 * (j : ℝ)) (2 * j)) *
          jacobiPoly ℝ α α (2 * j) := by
      have hmul := congrArg (C (Ring.choose (α + (j : ℝ)) j /
          Ring.choose (α + 2 * (j : ℝ)) (2 * j)) * ·) hrev
      rw [← mul_assoc, ← map_mul, hprod, map_one, one_mul] at hmul
      exact hmul.symm
    rw [hcomp_eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      symm_conn_coeff_even_eq hα hγ hjm]
  · rw [sum_range_two_mul_add_two_filter_odd
      (fun k ↦ C (jacobiSymmConnCoeff γ α (2 * M + 1) k) * jacobiPoly ℝ α α k)
      (fun j ↦ by
        by_cases hj : j ≤ M
        · rw [jacobiSymmConnCoeff_of_odd_sub (by omega), map_zero, zero_mul]
        · rw [jacobiSymmConnCoeff_of_lt (by omega), map_zero, zero_mul])]
    rw [jacobiPoly_two_mul_add_one_eq_comp hγ M,
      jacobiPoly_eq_sum_jacobiAlphaConnCoeff hα (by norm_num : (-1 : ℝ) < 1 / 2) γ M,
      sum_comp, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [mul_comp, C_comp]
    have hrev := jacobiPoly_two_mul_add_one_eq_comp hα j
    have hpos1 := ring_choose_add_pos hα j
    have hpos2 := ring_choose_add_pos hα (2 * j + 1)
    have hprod : (Ring.choose (α + (j : ℝ)) j / Ring.choose (α + 2 * (j : ℝ) + 1) (2 * j + 1)) *
        (Ring.choose (α + 2 * (j : ℝ) + 1) (2 * j + 1) / Ring.choose (α + (j : ℝ)) j) = 1 := by
      have hp2 : Ring.choose (α + 2 * (j : ℝ) + 1) (2 * j + 1) ≠ 0 := by
        rw [show α + 2 * (j : ℝ) + 1 = α + ((2 * j + 1 : ℕ) : ℝ) by push_cast; ring]
        exact hpos2.ne'
      rw [div_mul_div_comm, mul_comm (Ring.choose (α + (j : ℝ)) j),
        div_self (mul_ne_zero hp2 hpos1.ne')]
    have hX_comp : X * (jacobiPoly ℝ α (1 / 2) j).comp (2 * X ^ 2 - 1) =
        C (Ring.choose (α + (j : ℝ)) j / Ring.choose (α + 2 * (j : ℝ) + 1) (2 * j + 1)) *
          jacobiPoly ℝ α α (2 * j + 1) := by
      have hmul := congrArg (C (Ring.choose (α + (j : ℝ)) j /
          Ring.choose (α + 2 * (j : ℝ) + 1) (2 * j + 1)) * ·) hrev
      rw [← mul_assoc, ← mul_assoc, ← map_mul, hprod, map_one, one_mul] at hmul
      exact hmul.symm
    have heq_mul : C (Ring.choose (γ + 2 * (M : ℝ) + 1) (2 * M + 1) / Ring.choose (γ + (M : ℝ)) M) *
          X * (C (jacobiAlphaConnCoeff γ α (1 / 2) M j) *
            (jacobiPoly ℝ α (1 / 2) j).comp (2 * X ^ 2 - 1)) =
        C (Ring.choose (γ + 2 * (M : ℝ) + 1) (2 * M + 1) / Ring.choose (γ + (M : ℝ)) M *
            jacobiAlphaConnCoeff γ α (1 / 2) M j) *
          (X * (jacobiPoly ℝ α (1 / 2) j).comp (2 * X ^ 2 - 1)) := by
      rw [map_mul]; ring
    rw [heq_mul, hX_comp, ← mul_assoc, ← map_mul, symm_conn_coeff_odd_eq hα hγ hjm]

end QuadraticAndSymmetricConnection

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete positive expansion witness for `jacobiPoly_eq_sum_jacobiAlphaConnCoeff`:
`P_2^{(1/2, -1/2)} = (3/8) P_0^{(-1/2, -1/2)} + (3/2) P_1^{(-1/2, -1/2)} + 2 P_2^{(-1/2, -1/2)}`,
with all three connection coefficients strictly positive. -/
theorem jacobiPoly_half_neg_half_two_eq_sum :
    jacobiAlphaConnCoeff (1 / 2) (-(1 / 2)) (-(1 / 2)) 2 0 = 3 / 8 ∧
      jacobiAlphaConnCoeff (1 / 2) (-(1 / 2)) (-(1 / 2)) 2 1 = 3 / 2 ∧
      jacobiAlphaConnCoeff (1 / 2) (-(1 / 2)) (-(1 / 2)) 2 2 = 2 ∧
      jacobiPoly ℝ (1 / 2) (-(1 / 2)) 2 =
        C (3 / 8 : ℝ) * jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) 0 +
        C (3 / 2 : ℝ) * jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) 1 +
        C (2 : ℝ) * jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) 2 := by
  have hc0 : jacobiAlphaConnCoeff (1 / 2) (-(1 / 2)) (-(1 / 2)) 2 0 = 3 / 8 := by
    rw [jacobiAlphaConnCoeff_def, ite_eq_left (by omega)]
    norm_num [ascPochhammer_succ_eval]
  have hc1 : jacobiAlphaConnCoeff (1 / 2) (-(1 / 2)) (-(1 / 2)) 2 1 = 3 / 2 := by
    rw [jacobiAlphaConnCoeff_def, ite_eq_left (by omega)]
    norm_num [ascPochhammer_succ_eval]
  have hc2 : jacobiAlphaConnCoeff (1 / 2) (-(1 / 2)) (-(1 / 2)) 2 2 = 2 := by
    rw [jacobiAlphaConnCoeff_self]
    norm_num [ascPochhammer_succ_eval]
  refine ⟨hc0, hc1, hc2, ?_⟩
  have hexp := jacobiPoly_eq_sum_jacobiAlphaConnCoeff
    (γ := -(1 / 2)) (β := -(1 / 2)) (by norm_num) (by norm_num) (1 / 2) 2
  rw [sum_range_succ, sum_range_succ, sum_range_one, hc0, hc1, hc2] at hexp
  exact hexp

/-- Concrete boundary witness for `jacobiPoly_eq_sum_jacobiSymmConnCoeff` at `α = -1 / 2`
(where `gegenbauerPoly ℝ (α + 1 / 2) (k + 1)` vanishes identically):
`P_3^{(1/2, 1/2)} = (35/16) P_1^{(-1/2, -1/2)} + (7/2) P_3^{(-1/2, -1/2)}`, with vanishing even
coefficients and strictly positive odd coefficients. -/
theorem jacobiPoly_half_half_three_eq_sum :
    jacobiSymmConnCoeff (1 / 2) (-(1 / 2)) 3 0 = 0 ∧
      jacobiSymmConnCoeff (1 / 2) (-(1 / 2)) 3 1 = 35 / 16 ∧
      jacobiSymmConnCoeff (1 / 2) (-(1 / 2)) 3 2 = 0 ∧
      jacobiSymmConnCoeff (1 / 2) (-(1 / 2)) 3 3 = 7 / 2 ∧
      jacobiPoly ℝ (1 / 2) (1 / 2) 3 =
        C (35 / 16 : ℝ) * jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) 1 +
        C (7 / 2 : ℝ) * jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) 3 := by
  have hc0 : jacobiSymmConnCoeff (1 / 2) (-(1 / 2)) 3 0 = 0 :=
    jacobiSymmConnCoeff_of_odd_sub (by norm_num)
  have hc1 : jacobiSymmConnCoeff (1 / 2) (-(1 / 2)) 3 1 = 35 / 16 := by
    rw [jacobiSymmConnCoeff_def, ite_eq_left ⟨by omega, by norm_num⟩]
    norm_num [ascPochhammer_succ_eval]
  have hc2 : jacobiSymmConnCoeff (1 / 2) (-(1 / 2)) 3 2 = 0 :=
    jacobiSymmConnCoeff_of_odd_sub (by norm_num)
  have hc3 : jacobiSymmConnCoeff (1 / 2) (-(1 / 2)) 3 3 = 7 / 2 := by
    rw [jacobiSymmConnCoeff_self]
    norm_num [ascPochhammer_succ_eval]
  refine ⟨hc0, hc1, hc2, hc3, ?_⟩
  have hexp := jacobiPoly_eq_sum_jacobiSymmConnCoeff (α := -(1 / 2)) (γ := 1 / 2)
    (by norm_num) (by norm_num) 3
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, hc0, hc1, hc2, hc3] at hexp
  simpa using hexp

/-- Sharpness witness for `γ < α` positivity: when `α < γ` (`α = -1/2 < 1/2 = γ`), the constant
connection coefficient `jacobiAlphaConnCoeff (-1/2) (1/2) 0 1 0 = -1/2 < 0` is strictly negative.
-/
theorem jacobiAlphaConnCoeff_neg_of_lt :
    jacobiAlphaConnCoeff (-(1 / 2)) (1 / 2) 0 1 0 < 0 := by
  rw [jacobiAlphaConnCoeff_def, ite_eq_left (by omega)]
  norm_num [ascPochhammer_succ_eval]

end ConcreteWitnesses

end Polynomial
