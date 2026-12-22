module

public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Simultaneous $C^1$ Multivariate Polynomial Approximation by Hyperbolic Tangent Networks

This module establishes simultaneous $C^1$ (function value and Fréchet derivative norm) uniform
approximation of multivariate polynomials on compact subsets of `EuclideanSpace ℝ (Fin d)` by
single-hidden-layer `Real.tanh` feedforward neural networks (Deng, Shin, Lu, Zhang, and
Karniadakis 2022), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Non-polynomiality of `Real.tanh`**: `NeuralNetwork.not_isPolynomialFun_tanh`.
2. **Univariate $C^1([-R, R])$ monomial approximation via forward differences and Taylor
   remainder**: `NeuralNetwork.exists_tanh_c1_approx_pow`.
3. **Multilinear polarization identity**: `NeuralNetwork.prod_eq_polarization_sum`, expressing any
   $k$-fold product $\prod_{r = 0}^{k - 1} y_r$ as an alternating linear combination of $k$-th
   powers $(\sum_{r \in S} y_r)^k$ over subsets $S \subseteq \{0, \dots, k - 1\}$.
4. **Multivariate $C^1$ polynomial approximation on compact sets**:
   `NeuralNetwork.exists_singleHiddenLayerZeroBias_c1_poly_approx_compact` and
   `NeuralNetwork.exists_singleHiddenLayer_c1_poly_approx_compact`.
5. **Non-vacuity witness**: `NeuralNetwork.exists_tanh_c1_approx_witness`.

## Main declarations

- `NeuralNetwork.not_isPolynomialFun_tanh`
- `NeuralNetwork.exists_tanh_c1_approx_pow`
- `NeuralNetwork.prod_eq_polarization_sum`
- `NeuralNetwork.exists_singleHiddenLayerZeroBias_c1_poly_approx_compact`
- `NeuralNetwork.exists_singleHiddenLayer_c1_poly_approx_compact`
- `NeuralNetwork.exists_tanh_c1_approx_witness`

## References

* Maxence Lamarque, Luke Bhan, Yuanyuan Shi, Miroslav Krstic, *Adaptive Neural-Operator
  Backstepping Control of a Benchmark Hyperbolic PDE*, arXiv:2401.07862 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace NeuralNetwork

open Filter Set Topology fwdDiff
open scoped ContDiff Nat

/-! ### 1. Non-Polynomiality of `Real.tanh` -/

section TanhNonPolynomial

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  refine abs_lt.mpr ⟨?_, Real.tanh_lt_one x⟩
  have hneg := Real.tanh_lt_one (-x)
  rw [Real.tanh_neg] at hneg
  linarith

/-- The hyperbolic tangent `Real.tanh` is not a polynomial function. -/
theorem not_isPolynomialFun_tanh : ¬ IsPolynomialFun Real.tanh := by
  rintro ⟨p, hp⟩
  by_cases hdeg : p.natDegree = 0
  · have hC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have h01 : Real.tanh 0 = Real.tanh 1 := by
      rw [← hp 0, ← hp 1, hC]
      simp
    exact zero_ne_one (Real.tanh_injective h01)
  · have hdeg_pos : 0 < p.degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
    have htend : Tendsto (fun x : ℝ ↦ |p.eval x|) atTop atTop :=
      Polynomial.tendsto_abv_atTop abs p hdeg_pos tendsto_abs_atTop_atTop
    obtain ⟨x, hx⟩ := (htend.eventually_gt_atTop (1 : ℝ)).exists
    have hlt := abs_tanh_lt_one x
    rw [← hp x] at hlt
    linarith

end TanhNonPolynomial

/-! ### 2. Univariate $C^1([-R, R])$ Monomial Approximation -/

section UnivariateC1Pow

private lemma sum_neg_one_pow_choose_mul_pow (k j : ℕ) (hj : j ≤ k) :
    ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - r) * (k.choose r : ℝ) * (r : ℝ) ^ j =
      if j = k then (k ! : ℝ) else 0 := by
  have hshift := fwdDiff_iter_eq_sum_shift (1 : ℝ) (fun t : ℝ ↦ t ^ j) k 0
  have hrhs : (∑ r ∈ Finset.range (k + 1),
      ((-1 : ℤ) ^ (k - r) * k.choose r) • ((0 : ℝ) + r • (1 : ℝ)) ^ j) =
      ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - r) * (k.choose r : ℝ) * (r : ℝ) ^ j := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [zsmul_eq_mul, nsmul_eq_mul, mul_assoc]
  rw [← hrhs, ← hshift]
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · simp [fwdDiff_iter_eq_factorial]
  · simp [hlt.ne, fwdDiff_iter_pow_eq_zero_of_lt hlt]

private lemma contDiff_iteratedDeriv_tanh (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n Real.tanh) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using (contDiff_tanh (k := ∞))
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp ih).2

/-- Univariate $C^1([-R, R])$ approximation of `t ↦ t^k` by finite linear combinations of scaled
and shifted `Real.tanh` activations `w r * Real.tanh (a r * t + b r)`. -/
theorem exists_tanh_c1_approx_pow (k : ℕ) {R ε : ℝ} (_hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ (M : ℕ) (a b w : Fin M → ℝ), ∀ t ∈ Set.Icc (-R) R,
      |(∑ r : Fin M, w r * Real.tanh (a r * t + b r)) - t ^ k| < ε ∧
      |deriv (fun s ↦ ∑ r : Fin M, w r * Real.tanh (a r * s + b r)) t -
        deriv (fun s : ℝ ↦ s ^ k) t| < ε := by
  cases k with
  | zero =>
      have ht1 : Real.tanh 1 ≠ 0 := fun h ↦
        one_ne_zero (Real.tanh_injective (by simpa [Real.tanh_zero] using h))
      refine ⟨1, 0, fun _ ↦ 1, fun _ ↦ (Real.tanh 1)⁻¹, fun t _ ↦ ?_⟩
      have hfn :
          (fun s : ℝ ↦ ∑ r : Fin 1, (Real.tanh 1)⁻¹ * Real.tanh ((0 : Fin 1 → ℝ) r * s + 1)) =
          fun _ ↦ 1 := by ext s; simp [inv_mul_cancel₀ ht1]
      rw [hfn]
      simp [inv_mul_cancel₀ ht1, hε]
  | succ m =>
      let k := m + 1
      have hct : ContDiff ℝ ∞ Real.tanh := contDiff_tanh
      have hex : ∃ c : ℝ, iteratedDeriv k Real.tanh c ≠ 0 := by
        by_contra! hall
        exact not_isPolynomialFun_tanh (isPolynomialFun_of_iteratedDeriv_eq_zero hct hall)
      obtain ⟨c, hc⟩ := hex
      let a₀ : ℝ := iteratedDeriv k Real.tanh c
      have ha₀ : a₀ ≠ 0 := hc
      let R₁ : ℝ := max R 1
      have hR_le : R ≤ R₁ := le_max_left R 1
      let I : Set ℝ := Set.Icc (c - (k : ℝ) * R₁) (c + (k : ℝ) * R₁)
      obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.image
        (contDiff_iteratedDeriv_tanh (k + 1)).continuous.norm).isBounded.subset_closedBall (0 : ℝ)
      let B : ℝ := max B₀ 0
      have hB : ∀ z ∈ I, |iteratedDeriv (k + 1) Real.tanh z| ≤ B := fun z hz ↦ by
        have hzB := hB₀ ⟨z, hz, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_norm] at hzB
        exact hzB.trans (le_max_left _ _)
      let S₀ : ℝ := ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ)
      let S₁ : ℝ := ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * (r : ℝ)
      let C_val : ℝ := S₀ * B * ((k : ℝ) * R₁) ^ (k + 1) / (|a₀| * ((k + 1)! : ℝ))
      let C_der : ℝ := S₁ * B * ((k : ℝ) * R₁) ^ k / (|a₀| * (k ! : ℝ))
      have hC_nonneg : 0 ≤ C_val + C_der := by dsimp [C_val, C_der, S₀, S₁]; positivity
      let h : ℝ := min 1 (ε / (2 * (C_val + C_der + 1)))
      have hh_pos : 0 < h := lt_min one_pos (div_pos hε (by linarith))
      have hh_le_one : h ≤ 1 := min_le_left _ _
      have hh_bound : (C_val + C_der) * h < ε := by
        have hh2 : h ≤ ε / (2 * (C_val + C_der + 1)) := min_le_right _ _
        calc
          (C_val + C_der) * h ≤ (C_val + C_der) * (ε / (2 * (C_val + C_der + 1))) :=
            mul_le_mul_of_nonneg_left hh2 hC_nonneg
          _ < (C_val + C_der + 1) * (ε / (2 * (C_val + C_der + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
          _ = ε / 2 := by field_simp [show C_val + C_der + 1 ≠ 0 by linarith]
          _ < ε := half_lt_self hε
      let w : Fin (k + 1) → ℝ :=
        fun r ↦ (-1 : ℝ) ^ (k - (r : ℕ)) * (k.choose (r : ℕ) : ℝ) / (a₀ * h ^ k)
      refine ⟨k + 1, fun r ↦ (r : ℝ) * h, fun _ ↦ c, w, fun t ht ↦ ?_⟩
      have ht_abs : |t| ≤ R₁ := (abs_le.mpr ht).trans hR_le
      have hstep : ∀ r : Fin (k + 1), |(r : ℝ) * h * t| ≤ (k : ℝ) * R₁ * h := fun r ↦ by
        have hr_le : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ r.isLt
        have hrh : 0 ≤ (r : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
        have hR_pos : 0 ≤ R₁ := by positivity
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hh_pos]
        calc
          (r : ℝ) * h * |t| ≤ (r : ℝ) * h * R₁ := mul_le_mul_of_nonneg_left ht_abs hrh
          _ = (r : ℝ) * (R₁ * h) := by ring
          _ ≤ (k : ℝ) * (R₁ * h) :=
              mul_le_mul_of_nonneg_right hr_le (mul_nonneg hR_pos hh_pos.le)
          _ = (k : ℝ) * R₁ * h := by ring
      have hmem_I : ∀ r : Fin (k + 1), ∀ z ∈ Set.uIcc c (c + (r : ℝ) * h * t), z ∈ I :=
        fun r z hz ↦ by
          have hdist : |z - c| ≤ |(c + (r : ℝ) * h * t) - c| := abs_sub_left_of_mem_uIcc hz
          rw [add_sub_cancel_left] at hdist
          have hkR : 0 ≤ (k : ℝ) * R₁ := by positivity
          have h1 : |z - c| ≤ (k : ℝ) * R₁ :=
            hdist.trans ((hstep r).trans (mul_le_of_le_one_right hkR hh_le_one))
          exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
      have hval_taylor : ∀ r : Fin (k + 1),
          |Real.tanh ((r : ℝ) * h * t + c) -
            taylorWithinEval Real.tanh k Set.univ c (c + (r : ℝ) * h * t)| ≤
            B * ((k : ℝ) * R₁) ^ (k + 1) * h ^ (k + 1) / ((k + 1)! : ℝ) := fun r ↦ by
        rw [add_comm ((r : ℝ) * h * t) c]
        have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := Real.tanh) (n := k) (M := B)
          (x₀ := c) (x := c + (r : ℝ) * h * t)
          (fun _ _ ↦ hct.contDiffAt.of_le (mod_cast le_top))
          (fun z hz ↦ hB z (hmem_I r z (Set.uIoo_subset_uIcc_self hz)))
        rw [add_sub_cancel_left] at hrem
        refine hrem.trans ?_
        rw [show B * ((k : ℝ) * R₁) ^ (k + 1) * h ^ (k + 1) / ((k + 1)! : ℝ) =
          B * ((k : ℝ) * R₁ * h) ^ (k + 1) / ((k + 1)! : ℝ) by ring]
        gcongr
        exact hstep r
      have hval_main :
          (∑ r : Fin (k + 1),
            w r * taylorWithinEval Real.tanh k Set.univ c (c + (r : ℝ) * h * t)) = t ^ k := by
        have hterm : ∀ r : Fin (k + 1),
            w r * taylorWithinEval Real.tanh k Set.univ c (c + (r : ℝ) * h * t) =
              ∑ j ∈ Finset.range (k + 1),
                (iteratedDeriv j Real.tanh c / ((j ! : ℝ) * a₀ * h ^ k)) * (h * t) ^ j *
                  ((-1 : ℝ) ^ (k - (r : ℕ)) * (k.choose (r : ℕ) : ℝ) * (r : ℝ) ^ j) := by
          intro r
          rw [taylor_within_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [iteratedDerivWithin_univ, add_sub_cancel_left, smul_eq_mul]
          dsimp [w]
          rw [show ((r : ℝ) * h * t) ^ j = (r : ℝ) ^ j * (h * t) ^ j by ring]
          ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        have hswap : ∀ j ∈ Finset.range (k + 1),
            (∑ r : Fin (k + 1),
              (iteratedDeriv j Real.tanh c / ((j ! : ℝ) * a₀ * h ^ k)) * (h * t) ^ j *
                ((-1 : ℝ) ^ (k - (r : ℕ)) * (k.choose (r : ℕ) : ℝ) * (r : ℝ) ^ j)) =
              (iteratedDeriv j Real.tanh c / ((j ! : ℝ) * a₀ * h ^ k)) * (h * t) ^ j *
                (if j = k then (k ! : ℝ) else 0) := fun j hj ↦ by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
            (fun r ↦ (-1 : ℝ) ^ (k - r) * (k.choose r : ℝ) * (r : ℝ) ^ j)]
          rw [sum_neg_one_pow_choose_mul_pow k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        rw [Finset.sum_congr rfl hswap]
        simp_rw [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hmem ↦
          False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self k)))]
        have hk_fac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [show iteratedDeriv k Real.tanh c = a₀ from rfl, mul_pow]
        field_simp [ha₀, hk_fac, pow_ne_zero k hh_pos.ne']
      have hval_err :
          |(∑ r : Fin (k + 1), w r * Real.tanh ((r : ℝ) * h * t + c)) - t ^ k| ≤ C_val * h := by
        rw [← hval_main, ← Finset.sum_sub_distrib]
        calc
          |∑ r : Fin (k + 1), (w r * Real.tanh ((r : ℝ) * h * t + c) -
              w r * taylorWithinEval Real.tanh k Set.univ c (c + (r : ℝ) * h * t))|
            ≤ ∑ r : Fin (k + 1), |w r| *
                (B * ((k : ℝ) * R₁) ^ (k + 1) * h ^ (k + 1) / ((k + 1)! : ℝ)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
              rw [← mul_sub, abs_mul]
              exact mul_le_mul_of_nonneg_left (hval_taylor r) (abs_nonneg _)
          _ = C_val * h := by
              have hw_abs : ∀ r : Fin (k + 1),
                  |w r| = (k.choose (r : ℕ) : ℝ) / (|a₀| * h ^ k) := fun r ↦ by
                dsimp [w]
                rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  Nat.abs_cast, abs_mul, abs_pow, abs_of_pos hh_pos]
              simp_rw [hw_abs, ← Finset.sum_mul, ← Finset.sum_div]
              rw [Fin.sum_univ_eq_sum_range (fun r ↦ (k.choose r : ℝ)) (k + 1)]
              have hk1 : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
              dsimp [C_val, S₀]
              rw [pow_succ h k]
              field_simp [hk1, abs_ne_zero.mpr ha₀, pow_ne_zero k hh_pos.ne']
      have hhas_deriv : HasDerivAt
          (fun s ↦ ∑ r : Fin (k + 1), w r * Real.tanh ((r : ℝ) * h * s + c))
          (∑ r : Fin (k + 1), w r * ((r : ℝ) * h * deriv Real.tanh ((r : ℝ) * h * t + c))) t := by
        refine HasDerivAt.fun_sum fun r _ ↦ ?_
        have hlin : HasDerivAt (fun s : ℝ ↦ (r : ℝ) * h * s + c) ((r : ℝ) * h) t := by
          simpa using ((hasDerivAt_id t).const_mul ((r : ℝ) * h)).add_const c
        have htanh : HasDerivAt Real.tanh (deriv Real.tanh ((r : ℝ) * h * t + c))
            ((r : ℝ) * h * t + c) := by
          rw [Real.deriv_tanh]; exact Real.hasDerivAt_tanh _
        have h1 := (htanh.comp t hlin).const_mul (w r)
        convert h1 using 1
        · rfl
        · ring
      have hder_taylor : ∀ r : Fin (k + 1),
          |deriv Real.tanh ((r : ℝ) * h * t + c) -
            taylorWithinEval (deriv Real.tanh) m Set.univ c (c + (r : ℝ) * h * t)| ≤
            B * ((k : ℝ) * R₁) ^ k * h ^ k / (k ! : ℝ) := fun r ↦ by
        rw [add_comm ((r : ℝ) * h * t) c]
        have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := deriv Real.tanh) (n := m) (M := B)
          (x₀ := c) (x := c + (r : ℝ) * h * t)
          (fun _ _ ↦ (contDiff_infty_iff_deriv.mp hct).2.contDiffAt.of_le (mod_cast le_top))
          (fun z hz ↦ by
            rw [← iteratedDeriv_succ']
            exact hB z (hmem_I r z (Set.uIoo_subset_uIcc_self hz)))
        rw [add_sub_cancel_left] at hrem
        refine hrem.trans ?_
        rw [show m + 1 = k from rfl,
          show B * ((k : ℝ) * R₁) ^ k * h ^ k / (k ! : ℝ) =
            B * ((k : ℝ) * R₁ * h) ^ k / (k ! : ℝ) by ring]
        gcongr
        exact hstep r
      have hder_main :
          (∑ r : Fin (k + 1), w r * ((r : ℝ) * h) *
            taylorWithinEval (deriv Real.tanh) m Set.univ c (c + (r : ℝ) * h * t)) =
            (k : ℝ) * t ^ m := by
        have hterm : ∀ r : Fin (k + 1),
            w r * ((r : ℝ) * h) *
              taylorWithinEval (deriv Real.tanh) m Set.univ c (c + (r : ℝ) * h * t) =
              ∑ j ∈ Finset.range (m + 1),
                (iteratedDeriv (j + 1) Real.tanh c / ((j ! : ℝ) * a₀ * h ^ m)) * (h * t) ^ j *
                  ((-1 : ℝ) ^ (k - (r : ℕ)) * (k.choose (r : ℕ) : ℝ) * (r : ℝ) ^ (j + 1)) := by
          intro r
          rw [taylor_within_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [iteratedDerivWithin_univ, ← iteratedDeriv_succ', add_sub_cancel_left, smul_eq_mul]
          dsimp [w]
          rw [show ((r : ℝ) * h * t) ^ j = (r : ℝ) ^ j * (h * t) ^ j by ring,
            show (r : ℝ) ^ (j + 1) = (r : ℝ) * (r : ℝ) ^ j by ring,
            show h ^ k = h * h ^ m by simp [k, pow_succ']]
          field_simp [ha₀, hh_pos.ne']
        simp_rw [hterm]
        rw [Finset.sum_comm]
        have hswap : ∀ j ∈ Finset.range (m + 1),
            (∑ r : Fin (k + 1),
              (iteratedDeriv (j + 1) Real.tanh c / ((j ! : ℝ) * a₀ * h ^ m)) * (h * t) ^ j *
                ((-1 : ℝ) ^ (k - (r : ℕ)) * (k.choose (r : ℕ) : ℝ) * (r : ℝ) ^ (j + 1))) =
              if j = m then
                (iteratedDeriv (m + 1) Real.tanh c / ((m ! : ℝ) * a₀ * h ^ m)) *
                  (h * t) ^ m * (k ! : ℝ)
              else 0 := fun j hj ↦ by
          have hj_le : j + 1 ≤ k := by have := Finset.mem_range.mp hj; dsimp [k]; omega
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
            (fun r ↦ (-1 : ℝ) ^ (k - r) * (k.choose r : ℝ) * (r : ℝ) ^ (j + 1)),
            sum_neg_one_pow_choose_mul_pow k (j + 1) hj_le]
          by_cases hjm : j = m
          · subst hjm; simp [k]
          · have hjne : j + 1 ≠ k := by omega
            simp [hjm, hjne]
        rw [Finset.sum_congr rfl hswap, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hmem ↦
          False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self m)))]
        have hk_fac_eq : (k ! : ℝ) = (k : ℝ) * (m ! : ℝ) := by
          dsimp [k]; rw [Nat.factorial_succ]; push_cast; ring
        rw [show iteratedDeriv (m + 1) Real.tanh c = a₀ from rfl, hk_fac_eq, mul_pow]
        field_simp [ha₀, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), pow_ne_zero m hh_pos.ne']
      have hder_err :
          |deriv (fun s ↦ ∑ r : Fin (k + 1), w r * Real.tanh ((r : ℝ) * h * s + c)) t -
            deriv (fun s : ℝ ↦ s ^ k) t| ≤ C_der * h := by
        rw [hhas_deriv.deriv, (hasDerivAt_pow k t).deriv, show k - 1 = m from rfl, ← hder_main]
        simp_rw [← mul_assoc]
        rw [← Finset.sum_sub_distrib]
        calc
          |∑ x : Fin (k + 1), (w x * (x : ℝ) * h * deriv Real.tanh ((x : ℝ) * h * t + c) -
              w x * (x : ℝ) * h *
                taylorWithinEval (deriv Real.tanh) m Set.univ c (c + (x : ℝ) * h * t))|
            ≤ ∑ r : Fin (k + 1), |w r * ((r : ℝ) * h)| *
                (B * ((k : ℝ) * R₁) ^ k * h ^ k / (k ! : ℝ)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
              rw [mul_assoc (w r), ← mul_sub, abs_mul]
              exact mul_le_mul_of_nonneg_left (hder_taylor r) (abs_nonneg _)
          _ = C_der * h := by
              have hw_abs : ∀ r : Fin (k + 1), |w r * ((r : ℝ) * h)| =
                  (k.choose (r : ℕ) : ℝ) * (r : ℝ) / (|a₀| * h ^ m) := fun r ↦ by
                have hr_abs : |(r : ℝ)| = (r : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
                dsimp [w]
                rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  Nat.abs_cast, abs_mul, abs_pow, abs_of_pos hh_pos, abs_mul, hr_abs,
                  abs_of_pos hh_pos, show h ^ k = h * h ^ m by simp [k, pow_succ']]
                field_simp [hh_pos.ne']
              simp_rw [hw_abs, ← Finset.sum_mul, ← Finset.sum_div]
              rw [Fin.sum_univ_eq_sum_range (fun r ↦ (k.choose r : ℝ) * (r : ℝ)) (k + 1)]
              have hk_fac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              dsimp [C_der, S₁]
              rw [show h ^ k = h ^ m * h by simp [k, pow_succ]]
              field_simp [hk_fac, abs_ne_zero.mpr ha₀, pow_ne_zero m hh_pos.ne']
      refine ⟨hval_err.trans_lt ?_, hder_err.trans_lt ?_⟩
      · have : 0 ≤ C_der * h := mul_nonneg (by dsimp [C_der, S₁]; positivity) hh_pos.le
        linarith
      · have : 0 ≤ C_val * h := mul_nonneg (by dsimp [C_val, S₀]; positivity) hh_pos.le
        linarith

end UnivariateC1Pow

/-! ### 3. Polarization Identity and Multivariate $C^1$ Polynomial Approximation -/

section MultivariateC1Poly

private lemma sum_pow_eq_sum_functions {k n : ℕ} (S : Finset (Fin k)) (y : Fin k → ℝ) :
    (∑ r ∈ S, y r) ^ n =
      ∑ f : Fin n → Fin k, if ∀ i : Fin n, f i ∈ S then ∏ i : Fin n, y (f i) else 0 := by
  induction n with
  | zero =>
      have : Unique (Fin 0 → Fin k) := inferInstance
      rw [pow_zero, Fintype.sum_unique]
      simp
  | succ n ih =>
      have hS : ∑ r ∈ S, y r = ∑ r : Fin k, if r ∈ S then y r else 0 := by
        simp [Finset.sum_ite_mem]
      rw [pow_succ', ih, hS]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      let hbij : (Fin k × (Fin n → Fin k)) ≃ (Fin (n + 1) → Fin k) :=
        ⟨fun p ↦ Fin.cons p.1 p.2, fun f ↦ (f 0, Fin.tail f),
          fun p ↦ by ext <;> simp [Fin.tail], fun f ↦ Fin.cons_self_tail f⟩
      rw [← hbij.sum_comp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      let f : Fin (n + 1) → Fin k := Fin.cons p.1 p.2
      change (if p.1 ∈ S then y p.1 else 0) *
          (if ∀ i : Fin n, p.2 i ∈ S then ∏ i : Fin n, y (p.2 i) else 0) =
        if ∀ i : Fin (n + 1), f i ∈ S then ∏ i : Fin (n + 1), y (f i) else 0
      by_cases hp1 : p.1 ∈ S <;> by_cases hp2 : ∀ i : Fin n, p.2 i ∈ S
      · have hall : ∀ i : Fin (n + 1), f i ∈ S := Fin.cases hp1 hp2
        simp [f, hp1, hp2, hall, Fin.prod_univ_succ]
      · have hnot : ¬ ∀ i : Fin (n + 1), f i ∈ S :=
          fun hall ↦ hp2 fun i ↦ by simpa [f] using hall i.succ
        simp [hp1, hp2, hnot]
      · have hnot : ¬ ∀ i : Fin (n + 1), f i ∈ S :=
          fun hall ↦ hp1 (by simpa [f] using hall 0)
        simp [hp1, hp2, hnot]
      · have hnot : ¬ ∀ i : Fin (n + 1), f i ∈ S :=
          fun hall ↦ hp1 (by simpa [f] using hall 0)
        simp [hp1, hp2, hnot]

/-- Exact polarization identity expressing the `k`-fold product `∏ r : Fin k, y r` as a linear
combination of `k`-th powers `(∑ r ∈ S, y r) ^ k` over subsets `S : Finset (Fin k)`. -/
theorem prod_eq_polarization_sum (k : ℕ) (y : Fin k → ℝ) :
    ∏ r : Fin k, y r =
      ((k ! : ℝ)⁻¹) * ∑ S : Finset (Fin k),
        (-1 : ℝ) ^ (k - S.card) * (∑ r ∈ S, y r) ^ k := by
  classical
  have hsum : ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) * (∑ r ∈ S, y r) ^ k =
      (k ! : ℝ) * ∏ r : Fin k, y r := by
    have hstep1 : ∀ S : Finset (Fin k),
        (-1 : ℝ) ^ (k - S.card) * (∑ r ∈ S, y r) ^ k =
          ∑ f : Fin k → Fin k,
            if ∀ i : Fin k, f i ∈ S then (-1 : ℝ) ^ (k - S.card) * ∏ i : Fin k, y (f i)
            else 0 := fun S ↦ by
      rw [sum_pow_eq_sum_functions, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hterm : ∀ f : Fin k → Fin k,
        (∑ S : Finset (Fin k),
          if ∀ i : Fin k, f i ∈ S then (-1 : ℝ) ^ (k - S.card) * ∏ i : Fin k, y (f i) else 0) =
          if f.Bijective then ∏ i : Fin k, y i else 0 := fun f ↦ by
      by_cases hbij : f.Bijective
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hbij)]
        have heq_univ : ∀ S : Finset (Fin k), (∀ i : Fin k, f i ∈ S) ↔ S = Finset.univ := fun S ↦
          ⟨fun hS ↦ Finset.eq_univ_iff_forall.mpr fun j ↦ (hbij.2 j).elim fun i hi ↦ hi ▸ hS i,
            fun hS i ↦ hS ▸ Finset.mem_univ _⟩
        have honly : ∀ S : Finset (Fin k),
            (if ∀ i : Fin k, f i ∈ S then (-1 : ℝ) ^ (k - S.card) * ∏ i : Fin k, y (f i) else 0) =
              if S = Finset.univ then ∏ i : Fin k, y i else 0 := fun S ↦ by
          by_cases hS : S = Finset.univ
          · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h fun i ↦ hS ▸ Finset.mem_univ _),
              ite_eq_left_iff.mpr fun h ↦ False.elim (h hS),
              hS, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul]
            exact Equiv.prod_comp (Equiv.ofBijective f hbij) y
          · have h1 : ¬ ∀ i : Fin k, f i ∈ S := fun h ↦ hS ((heq_univ S).mp h)
            simp [hS, h1]
        simp_rw [honly]
        simp
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hbij h)]
        have hnsurj : ¬ Function.Surjective f :=
          fun hsurj ↦ hbij ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
        have hex : ∃ j₀ : Fin k, ∀ i : Fin k, f i ≠ j₀ := by
          simpa [Function.Surjective] using hnsurj
        obtain ⟨j₀, hj₀⟩ := hex
        refine Finset.sum_involution
          (fun S _ ↦ if j₀ ∈ S then S.erase j₀ else insert j₀ S)
          (fun S _ ↦ by
            by_cases hj : j₀ ∈ S
            · have hcard : (S.erase j₀).card = S.card - 1 := Finset.card_erase_of_mem hj
              have hle : 1 ≤ S.card := Finset.card_pos.mpr ⟨j₀, hj⟩
              have hkle : S.card ≤ k := by simpa using Finset.card_le_univ S
              have hmem : (∀ i : Fin k, f i ∈ S.erase j₀) ↔ (∀ i : Fin k, f i ∈ S) :=
                ⟨fun h i ↦ Finset.mem_of_mem_erase (h i),
                  fun h i ↦ Finset.mem_erase.mpr ⟨hj₀ i, h i⟩⟩
              simp only [hj, ↓reduceIte, hmem, hcard]
              by_cases hfS : ∀ i : Fin k, f i ∈ S
              · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hfS),
                  ite_eq_left_iff.mpr fun h ↦ False.elim (h hfS),
                  show k - (S.card - 1) = (k - S.card) + 1 by omega, pow_succ]
                ring
              · simp [hfS]
            · have hcard : (insert j₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hj
              have hkle : S.card + 1 ≤ k := by
                have hlt : S.card < (Finset.univ : Finset (Fin k)).card :=
                  Finset.card_lt_card
                    (Finset.ssubset_univ_iff.mpr fun h ↦ hj (h ▸ Finset.mem_univ j₀))
                simpa using hlt
              have hmem : (∀ i : Fin k, f i ∈ insert j₀ S) ↔ (∀ i : Fin k, f i ∈ S) :=
                ⟨fun h i ↦ (Finset.mem_insert.mp (h i)).resolve_left (hj₀ i),
                  fun h i ↦ Finset.mem_insert_of_mem (h i)⟩
              simp only [hj, ↓reduceIte, hmem, hcard]
              by_cases hfS : ∀ i : Fin k, f i ∈ S
              · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hfS),
                  ite_eq_left_iff.mpr fun h ↦ False.elim (h hfS),
                  show k - S.card = (k - (S.card + 1)) + 1 by omega, pow_succ]
                ring
              · simp [hfS])
          (fun S _ _ ↦ by by_cases hj : j₀ ∈ S <;> simp [hj])
          (fun _ _ ↦ Finset.mem_univ _)
          (fun S _ ↦ by by_cases hj : j₀ ∈ S <;> simp [hj])
    simp_rw [hterm, ← Finset.sum_filter (p := fun f : Fin k → Fin k ↦ f.Bijective)]
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun f : Fin k → Fin k ↦ f.Bijective)).card = k ! := by
      have heq : (Finset.univ.filter (fun f : Fin k → Fin k ↦ f.Bijective)).card =
          Fintype.card (Equiv.Perm (Fin k)) :=
        Finset.card_bij (fun f hf ↦ Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ funext fun x ↦ Equiv.ext_iff.mp h x)
          (fun σ _ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, by ext; rfl⟩)
      rw [heq, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hcard
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]

private def ZeroBiasC1Set (d : ℕ) (σ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {u | ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ),
    u = fun x : EuclideanSpace ℝ (Fin d) ↦
      (ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl x}

private lemma zero_mem_zeroBiasC1Set (d : ℕ) (σ : ℝ → ℝ) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ ZeroBiasC1Set d σ :=
  ⟨0, 0, 0, 0, funext fun x ↦ by
    rw [Pi.zero_apply, ANN.realizeEuclidScalar_singleHiddenLayerZeroBias]
    simp⟩

private lemma add_mem_zeroBiasC1Set {d : ℕ} {σ : ℝ → ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ ZeroBiasC1Set d σ) (hv : v ∈ ZeroBiasC1Set d σ) :
    u + v ∈ ZeroBiasC1Set d σ := by
  rcases hu with ⟨N₁, W₁, b₁, w₂, rfl⟩
  rcases hv with ⟨N₂, W₁', b₁', w₂', rfl⟩
  let W : Matrix (Fin (N₁ + N₂)) (Fin d) ℝ :=
    Matrix.of fun k j ↦ Fin.addCases (fun i ↦ W₁ i j) (fun i ↦ W₁' i j) k
  refine ⟨N₁ + N₂, W, Fin.addCases b₁ b₁', Fin.addCases w₂ w₂', funext fun x ↦ ?_⟩
  change (ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl x +
      (ANN.singleHiddenLayerZeroBias W₁' b₁' w₂').realizeEuclidScalar σ rfl rfl x = _
  rw [ANN.realizeEuclidScalar_singleHiddenLayerZeroBias,
    ANN.realizeEuclidScalar_singleHiddenLayerZeroBias,
    ANN.realizeEuclidScalar_singleHiddenLayerZeroBias, Fin.sum_univ_add]
  have hl : ∀ i : Fin N₁, (W.mulVec x.ofLp) (Fin.castAdd N₂ i) = (W₁.mulVec x.ofLp) i :=
    fun i ↦ by simp [W, Matrix.mulVec, dotProduct]
  have hr : ∀ i : Fin N₂, (W.mulVec x.ofLp) (Fin.natAdd N₁ i) = (W₁'.mulVec x.ofLp) i :=
    fun i ↦ by simp [W, Matrix.mulVec, dotProduct]
  simp only [Fin.addCases_left, Fin.addCases_right, hl, hr]

private lemma smul_mem_zeroBiasC1Set {d : ℕ} {σ : ℝ → ℝ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ ZeroBiasC1Set d σ) :
    c • u ∈ ZeroBiasC1Set d σ := by
  rcases hu with ⟨N, W₁, b₁, w₂, rfl⟩
  refine ⟨N, W₁, b₁, fun k ↦ c * w₂ k, funext fun x ↦ ?_⟩
  change c * (ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).realizeEuclidScalar σ rfl rfl x = _
  rw [ANN.realizeEuclidScalar_singleHiddenLayerZeroBias,
    ANN.realizeEuclidScalar_singleHiddenLayerZeroBias, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma differentiable_of_mem_zeroBiasC1Set {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ ZeroBiasC1Set d Real.tanh) : Differentiable ℝ u := by
  rcases hu with ⟨N, W₁, b₁, w₂, rfl⟩
  exact ((ANN.singleHiddenLayerZeroBias W₁ b₁ w₂).contDiff_realizeEuclidScalar_tanh
    rfl rfl (k := 1)).differentiable (by simp)

private def InC1ClosureOn {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ g ∧
  ∀ δ > 0, ∃ u ∈ ZeroBiasC1Set d Real.tanh, ∀ x ∈ K,
    |u x - g x| < δ ∧ ‖fderiv ℝ u x - fderiv ℝ g x‖ < δ

private lemma zero_mem_inC1ClosureOn {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    InC1ClosureOn K 0 :=
  ⟨differentiable_const 0, fun δ hδ ↦
    ⟨0, zero_mem_zeroBiasC1Set d Real.tanh, fun _ _ ↦ by simp [hδ]⟩⟩

private lemma add_mem_inC1ClosureOn {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : InC1ClosureOn K g₁) (hg₂ : InC1ClosureOn K g₂) :
    InC1ClosureOn K (g₁ + g₂) := by
  refine ⟨hg₁.1.add hg₂.1, fun δ hδ ↦ ?_⟩
  obtain ⟨u₁, hu₁, h₁⟩ := hg₁.2 (δ / 2) (half_pos hδ)
  obtain ⟨u₂, hu₂, h₂⟩ := hg₂.2 (δ / 2) (half_pos hδ)
  refine ⟨u₁ + u₂, add_mem_zeroBiasC1Set hu₁ hu₂, fun x hx ↦ ?_⟩
  have hdu₁ := differentiable_of_mem_zeroBiasC1Set hu₁ x
  have hdu₂ := differentiable_of_mem_zeroBiasC1Set hu₂ x
  refine ⟨?_, ?_⟩
  · simp only [Pi.add_apply]
    calc
      |(u₁ x + u₂ x) - (g₁ x + g₂ x)| ≤ |u₁ x - g₁ x| + |u₂ x - g₂ x| := by
        simpa [add_sub_add_comm] using abs_add_le (u₁ x - g₁ x) (u₂ x - g₂ x)
      _ < δ / 2 + δ / 2 := add_lt_add (h₁ x hx).1 (h₂ x hx).1
      _ = δ := add_halves δ
  · rw [fderiv_add hdu₁ hdu₂, fderiv_add (hg₁.1 x) (hg₂.1 x)]
    calc
      ‖(fderiv ℝ u₁ x + fderiv ℝ u₂ x) - (fderiv ℝ g₁ x + fderiv ℝ g₂ x)‖
        = ‖(fderiv ℝ u₁ x - fderiv ℝ g₁ x) + (fderiv ℝ u₂ x - fderiv ℝ g₂ x)‖ := by abel_nf
      _ ≤ ‖fderiv ℝ u₁ x - fderiv ℝ g₁ x‖ + ‖fderiv ℝ u₂ x - fderiv ℝ g₂ x‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add (h₁ x hx).2 (h₂ x hx).2
      _ = δ := add_halves δ

private lemma smul_mem_inC1ClosureOn {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : InC1ClosureOn K g) :
    InC1ClosureOn K (c • g) := by
  refine ⟨hg.1.const_smul c, fun δ hδ ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using (zero_mem_inC1ClosureOn K).2 δ hδ
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨u, hu, h⟩ := hg.2 (δ / |c|) (div_pos hδ hc_pos)
    refine ⟨c • u, smul_mem_zeroBiasC1Set c hu, fun x hx ↦ ?_⟩
    have hdu := differentiable_of_mem_zeroBiasC1Set hu x
    refine ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
      exact (mul_lt_mul_of_pos_left (h x hx).1 hc_pos).trans_eq (mul_div_cancel₀ δ hc_pos.ne')
    · rw [fderiv_const_smul hdu c, fderiv_const_smul (hg.1 x) c, ← smul_sub, norm_smul,
        Real.norm_eq_abs]
      exact (mul_lt_mul_of_pos_left (h x hx).2 hc_pos).trans_eq (mul_div_cancel₀ δ hc_pos.ne')

private lemma finset_sum_mem_inC1ClosureOn {ι : Type*} {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d) → ℝ) (hg : ∀ i ∈ s, InC1ClosureOn K (g i)) :
    InC1ClosureOn K (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_inC1ClosureOn K
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact add_mem_inC1ClosureOn (hg a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma pow_linear_mem_inC1ClosureOn {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (k : ℕ) :
    InC1ClosureOn K (fun x ↦ (L x) ^ k) := by
  refine ⟨L.differentiable.pow k, fun δ hδ ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, zero_mem_zeroBiasC1Set d Real.tanh, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨B, hB⟩ := (hK.image L.continuous.norm).isBounded.subset_closedBall (0 : ℝ)
    let R : ℝ := max B 0
    have hmem_R : ∀ x ∈ K, L x ∈ Set.Icc (-R) R := fun x hx ↦ by
      have hxB : |L x| ≤ B := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hB ⟨x, hx, rfl⟩
      exact abs_le.mp (hxB.trans (le_max_left _ _))
    let C := max ‖L‖ 1
    have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨M, a, b, w, hpow⟩ := exists_tanh_c1_approx_pow k (le_max_right B 0) (div_pos hδ hC)
    let W₁ : Matrix (Fin M) (Fin d) ℝ :=
      Matrix.of fun r j ↦ a r * L (EuclideanSpace.single j 1)
    refine ⟨fun x ↦ (ANN.singleHiddenLayerZeroBias W₁ b w).realizeEuclidScalar
        Real.tanh rfl rfl x, ⟨M, W₁, b, w, rfl⟩, fun x hx ↦ ?_⟩
    have hL_eq : ∀ z : EuclideanSpace ℝ (Fin d), ∀ r : Fin M,
        (W₁.mulVec z.ofLp) r + b r = a r * L z + b r := fun z r ↦ by
      have hdecomp : z = ∑ j : Fin d, z.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      have hLz : L z = ∑ j : Fin d, z.ofLp j * L (EuclideanSpace.single j (1 : ℝ)) := by
        conv_lhs => rw [hdecomp]
        simp [map_sum, map_smul, smul_eq_mul]
      rw [hLz]
      simp only [W₁, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    let Φ_1d : ℝ → ℝ := fun s ↦ ∑ r : Fin M, w r * Real.tanh (a r * s + b r)
    have hΦ_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (ANN.singleHiddenLayerZeroBias W₁ b w).realizeEuclidScalar Real.tanh rfl rfl x) =
        Φ_1d ∘ L := by
      ext z; rw [ANN.realizeEuclidScalar_singleHiddenLayerZeroBias]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hL_eq z r]
    have hΦ_diff : Differentiable ℝ Φ_1d := Differentiable.fun_sum fun r _ ↦
      (((contDiff_tanh (k := 1)).differentiable (by simp)).comp
        ((differentiable_id.const_mul (a r)).add_const (b r))).const_mul (w r)
    have hfderiv_Φ : fderiv ℝ (Φ_1d ∘ L) x = deriv Φ_1d (L x) • L := by
      simpa [smul_eq_mul] using ((hΦ_diff (L x)).hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt).fderiv
    have hfderiv_pow : fderiv ℝ ((fun s : ℝ ↦ s ^ k) ∘ L) x =
        deriv (fun s : ℝ ↦ s ^ k) (L x) • L := by
      simpa [smul_eq_mul] using
        (((differentiable_pow k (L x))).hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt).fderiv
    rw [hΦ_eq]
    refine ⟨(hpow (L x) (hmem_R x hx)).1.trans_le (div_le_self hδ.le (le_max_right _ _)), ?_⟩
    have hfn_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ L z ^ k) = (fun s : ℝ ↦ s ^ k) ∘ L := rfl
    rw [hfn_eq, hfderiv_Φ, hfderiv_pow, ← sub_smul, norm_smul, Real.norm_eq_abs]
    calc
      |deriv Φ_1d (L x) - deriv (fun s : ℝ ↦ s ^ k) (L x)| * ‖L‖
        ≤ |deriv Φ_1d (L x) - deriv (fun s : ℝ ↦ s ^ k) (L x)| * C :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
      _ < (δ / C) * C := mul_lt_mul_of_pos_right (hpow (L x) (hmem_R x hx)).2 hC
      _ = δ := div_mul_cancel₀ δ hC.ne'

private lemma monomial_mem_inC1ClosureOn {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (α : Fin d → ℕ) :
    InC1ClosureOn K (fun x ↦ ∏ j : Fin d, (x.ofLp j) ^ (α j)) := by
  let k := ∑ j : Fin d, α j
  let idx : Fin k → Fin d := fun r ↦ (finSigmaFinEquiv.symm r).1
  have hprod_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, (x.ofLp j) ^ (α j)) =
      fun x ↦ ((k ! : ℝ)⁻¹) * ∑ S : Finset (Fin k),
        (-1 : ℝ) ^ (k - S.card) * (∑ r ∈ S, x.ofLp (idx r)) ^ k := by
    ext x
    rw [← prod_eq_polarization_sum k (fun r ↦ x.ofLp (idx r))]
    dsimp [idx]
    rw [← finSigmaFinEquiv.prod_comp, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  rw [hprod_eq]
  refine smul_mem_inC1ClosureOn ((k ! : ℝ)⁻¹) ?_
  have hsum_fn : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) * (∑ r ∈ S, x.ofLp (idx r)) ^ k) =
      ∑ S : Finset (Fin k), ((-1 : ℝ) ^ (k - S.card)) • fun x : EuclideanSpace ℝ (Fin d) ↦
        (∑ r ∈ S, x.ofLp (idx r)) ^ k := by
    ext x; simp
  rw [hsum_fn]
  refine finset_sum_mem_inC1ClosureOn Finset.univ _ fun S _ ↦ smul_mem_inC1ClosureOn _ ?_
  let L_S : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    ∑ r ∈ S, (EuclideanSpace.proj (idx r) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hL_S : (fun x : EuclideanSpace ℝ (Fin d) ↦ (∑ r ∈ S, x.ofLp (idx r)) ^ k) =
      fun x ↦ (L_S x) ^ k := by ext x; simp [L_S]
  rw [hL_S]
  exact pow_linear_mem_inC1ClosureOn hK L_S k

/-- **Zero-Outer-Bias $C^1$ Multivariate Polynomial Approximation by `Real.tanh` ANNs**:
for every `d : ℕ`, compact `K ⊆ EuclideanSpace ℝ (Fin d)`, multivariate polynomial
`P : MvPolynomial (Fin d) ℝ`, and `ε > 0`, there exists a zero-outer-bias single-hidden-layer
`Real.tanh` network `Φ := ANN.singleHiddenLayerZeroBias W₁ b₁ w₂` approximating `P` within `ε`
uniformly on `K` in both value and Fréchet derivative norm. -/
theorem exists_singleHiddenLayerZeroBias_c1_poly_approx_compact
    {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (P : MvPolynomial (Fin d) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ),
      let Φ := ANN.singleHiddenLayerZeroBias W₁ b₁ w₂
      ∀ x ∈ K,
        |Φ.realizeEuclidScalar Real.tanh rfl rfl x - MvPolynomial.eval x.ofLp P| < ε ∧
        ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ Φ.realizeEuclidScalar Real.tanh rfl rfl z) x -
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval z.ofLp P) x‖ < ε := by
  have hP_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval z.ofLp P) =
      ∑ α ∈ P.support, P.coeff α • fun z : EuclideanSpace ℝ (Fin d) ↦
        ∏ j : Fin d, (z.ofLp j) ^ (α j) := by
    ext z; rw [MvPolynomial.eval_eq']; simp
  have hin : InC1ClosureOn K (fun z : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval z.ofLp P) := by
    rw [hP_eq]
    exact finset_sum_mem_inC1ClosureOn P.support _ fun α _ ↦
      smul_mem_inC1ClosureOn (P.coeff α) (monomial_mem_inC1ClosureOn hK α)
  obtain ⟨_, ⟨N, W₁, b₁, w₂, rfl⟩, happrox⟩ := hin.2 ε hε
  exact ⟨N, W₁, b₁, w₂, happrox⟩

/-- **$C^1$ Multivariate Polynomial Approximation by Single-Hidden-Layer `Real.tanh` ANNs**
(Deng, Shin, Lu, Zhang & Karniadakis 2022): for every `d : ℕ`, compact
`K ⊆ EuclideanSpace ℝ (Fin d)`, multivariate polynomial `P : MvPolynomial (Fin d) ℝ`, and `ε > 0`,
there exists a single-hidden-layer `Real.tanh` network
`Φ := ANN.singleHiddenLayer W₁ b₁ w₂ b₂` approximating `P` within `ε` uniformly on `K`
both in function value and in Fréchet derivative norm. -/
theorem exists_singleHiddenLayer_c1_poly_approx_compact
    {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (P : MvPolynomial (Fin d) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      let Φ := ANN.singleHiddenLayer W₁ b₁ w₂ b₂
      ∀ x ∈ K,
        |Φ.realizeEuclidScalar Real.tanh rfl rfl x - MvPolynomial.eval x.ofLp P| < ε ∧
        ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ Φ.realizeEuclidScalar Real.tanh rfl rfl z) x -
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval z.ofLp P) x‖ < ε := by
  obtain ⟨N, W₁, b₁, w₂, happrox⟩ :=
    exists_singleHiddenLayerZeroBias_c1_poly_approx_compact hK P hε
  exact ⟨N, W₁, b₁, w₂, 0, happrox⟩

end MultivariateC1Poly

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness for `exists_singleHiddenLayer_c1_poly_approx_compact`:
for any `ε > 0`, `x ↦ (x 0) ^ 2` on `[0, 1] ⊆ EuclideanSpace ℝ (Fin 1)` is approximated within `ε`
simultaneously in value and Fréchet derivative norm by a single-hidden-layer `Real.tanh` ANN. -/
theorem exists_tanh_c1_approx_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 1) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      let Φ := ANN.singleHiddenLayer W₁ b₁ w₂ b₂
      ∀ x : EuclideanSpace ℝ (Fin 1), x 0 ∈ Set.Icc (0 : ℝ) 1 →
        |Φ.realizeEuclidScalar Real.tanh rfl rfl x - (x 0) ^ 2| < ε ∧
        ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ Φ.realizeEuclidScalar Real.tanh rfl rfl z) x -
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ 2) x‖ < ε := by
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  have hemb : Continuous emb :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  let K : Set (EuclideanSpace ℝ (Fin 1)) := emb '' Set.Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image hemb
  let P : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 ^ 2
  have hP_eval : (fun z : EuclideanSpace ℝ (Fin 1) ↦ MvPolynomial.eval z.ofLp P) =
      fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ 2 := by
    ext z; simp [P]
  obtain ⟨N, W₁, b₁, w₂, b₂, happrox⟩ := exists_singleHiddenLayer_c1_poly_approx_compact hK P hε
  refine ⟨N, W₁, b₁, w₂, b₂, fun x hx ↦ ?_⟩
  have hxK : x ∈ K := ⟨x 0, hx, by ext i; fin_cases i; rfl⟩
  have h := happrox x hxK
  have hP_pt : MvPolynomial.eval x.ofLp P = (x 0) ^ 2 := congrFun hP_eval x
  rw [hP_eval, hP_pt] at h
  exact h

end Witness

end NeuralNetwork
