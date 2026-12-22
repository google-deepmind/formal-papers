module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Jacobi Product Argument, Laplace–Legendre Formula, and Koornwinder Weight

Foundational definitions and `(0, 0)` / `(0, -1/2)` product formulas for
`PaperLib.Analysis.OrthogonalPolynomials.JacobiProduct`:
1. `Polynomial.jacobiProductArg` and its enclosure on `[-1, 1]`.
2. Laplace–Legendre (`Polynomial.jacobiPoly_zero_zero_mul_eq_integral`) and `(0, -1/2)`
   (`Polynomial.jacobiPoly_zero_neg_half_comp_two_sq_sub_one`,
   `Polynomial.jacobiPoly_zero_neg_half_mul_eq_integral`) product formulas.
3. Koornwinder's two-dimensional Jacobi product weight (`Polynomial.jacobiProductWeight`,
   `Polynomial.jacobiProductNormConst`, `Polynomial.integral_jacobiProductWeight`).
4. Internal analytic differentiation and weight-integrability helpers in `Polynomial.JacobiProduct`.

## References

* K. Castillo, P.-C. Hang, *Equal-Phase Monotonicity for Weighted Jacobi-Radau Functions and
  Jacobi Lebesgue Constants*, arXiv:2609.13030 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Topology

namespace Polynomial

section ProductArg

/-- Argument of Koornwinder's positive Jacobi product formula:
`(1 + x)(1 + y)/2 + r^2 (1 - x)(1 - y)/2 + r √(1 - x^2) √(1 - y^2) cos ψ - 1`. -/
def jacobiProductArg (x y r ψ : ℝ) : ℝ :=
  (1 + x) * (1 + y) / 2 + r ^ 2 * ((1 - x) * (1 - y) / 2) +
    r * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos ψ - 1

/-- Definitional formula for `Polynomial.jacobiProductArg`. -/
theorem jacobiProductArg_def (x y r ψ : ℝ) :
    jacobiProductArg x y r ψ = (1 + x) * (1 + y) / 2 + r ^ 2 * ((1 - x) * (1 - y) / 2) +
      r * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos ψ - 1 := by rfl

@[simp, grind =]
theorem jacobiProductArg_one_left (y r ψ : ℝ) : jacobiProductArg 1 y r ψ = y := by
  rw [jacobiProductArg_def]; norm_num

@[simp, grind =]
theorem jacobiProductArg_one_right (x r ψ : ℝ) : jacobiProductArg x 1 r ψ = x := by
  rw [jacobiProductArg_def]; norm_num

@[simp, grind =]
theorem jacobiProductArg_r_one (x y ψ : ℝ) : jacobiProductArg x y 1 ψ =
    x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos ψ := by
  rw [jacobiProductArg_def]; ring

@[simp, grind =]
theorem jacobiProductArg_r_zero (x y ψ : ℝ) :
    jacobiProductArg x y 0 ψ = (1 + x) * (1 + y) / 2 - 1 := by rw [jacobiProductArg_def]; ring

/-- Symmetry of `jacobiProductArg` in `x` and `y`. -/
theorem jacobiProductArg_comm (x y r ψ : ℝ) :
    jacobiProductArg x y r ψ = jacobiProductArg y x r ψ := by
  rw [jacobiProductArg_def, jacobiProductArg_def]; ring

/-- Range enclosure: for `x, y ∈ [-1, 1]`, `r ∈ [0, 1]`, and `ψ : ℝ`,
`jacobiProductArg x y r ψ ∈ [-1, 1]`. -/
theorem jacobiProductArg_mem_Icc {x y r : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (ψ : ℝ) :
    jacobiProductArg x y r ψ ∈ Icc (-1 : ℝ) 1 := by
  rw [jacobiProductArg_def, Set.mem_Icc]
  have hxsq : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hysq : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hcos : Real.cos ψ ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos ψ, Real.cos_le_one ψ⟩
  set a : ℝ := Real.sqrt ((1 + x) * (1 + y) / 2); set b : ℝ := r * Real.sqrt ((1 - x) * (1 - y) / 2)
  have ha2 : a ^ 2 = (1 + x) * (1 + y) / 2 := Real.sq_sqrt (by nlinarith [hx.1, hy.1])
  have hb2 : b ^ 2 = r ^ 2 * ((1 - x) * (1 - y) / 2) := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith [hx.2, hy.2])]
  have h2ab : 2 * a * b = r * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
    have h4 : Real.sqrt (((1 - x ^ 2) * (1 - y ^ 2)) / 4) =
        Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) / 2 := by
      rw [Real.sqrt_div (mul_nonneg hxsq hysq), Real.sqrt_mul hxsq,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    dsimp only [a, b]
    rw [show 2 * Real.sqrt ((1 + x) * (1 + y) / 2) * (r * Real.sqrt ((1 - x) * (1 - y) / 2)) =
        2 * r * (Real.sqrt ((1 + x) * (1 + y) / 2) * Real.sqrt ((1 - x) * (1 - y) / 2)) by ring,
      ← Real.sqrt_mul (by nlinarith [hx.1, hy.1]), show ((1 + x) * (1 + y) / 2) *
        ((1 - x) * (1 - y) / 2) = ((1 - x ^ 2) * (1 - y ^ 2)) / 4 by ring, h4]; ring
  have hlow : 0 ≤ a ^ 2 + b ^ 2 + 2 * a * b * Real.cos ψ := by
    have hterm : 0 ≤ 2 * a * b * (1 + Real.cos ψ) := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (Real.sqrt_nonneg _)) (mul_nonneg hr.1 (Real.sqrt_nonneg _))) (by linarith [hcos.1])
    nlinarith [sq_nonneg (a - b)]
  rw [ha2, hb2, h2ab] at hlow
  have hup : r * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos ψ ≤ 1 - x * y := by
    have h1xy : 0 ≤ 1 - x * y := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have hsqrt_le : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) ≤ 1 - x * y := by
      rw [← Real.sqrt_mul hxsq]; exact Real.sqrt_le_iff.mpr ⟨h1xy, by nlinarith [sq_nonneg (x - y)]⟩
    have hs0 : 0 ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rcases le_or_gt 0 (Real.cos ψ) with hcp | hcn
    · rw [mul_assoc r, mul_assoc r]
      exact ((mul_le_mul hr.2 (mul_le_of_le_one_right hs0 hcos.2) (by positivity)
        zero_le_one).trans_eq (one_mul _)).trans hsqrt_le
    · rw [mul_assoc r]
      exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr.1 hs0) hcn.le).trans h1xy
  have hr2 : 0 ≤ (1 - r ^ 2) * ((1 - x) * (1 - y) / 2) :=
    mul_nonneg (by nlinarith [hr.1, hr.2]) (by nlinarith [hx.2, hy.2])
  constructor <;> linarith

end ProductArg

section AnalyticHelpers

/-- A real polynomial vanishing on `(-1, 1)` is identically zero. -/
theorem JacobiProduct.eq_zero_of_eq_zero_on_Ioo {P : ℝ[X]}
    (hP : ∀ x ∈ Ioo (-1 : ℝ) 1, P.eval x = 0) : P = 0 := by
  by_contra hne
  exact (Ioo_infinite (by norm_num : (-1 : ℝ) < 1)) (P.roots.toFinset.finite_toSet.subset
    fun x hx ↦ Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hP x hx))))

/-- Odd cosine moments against `(sin ψ)^p` vanish on `(0, π)`. -/
theorem JacobiProduct.integral_Ioo_sin_rpow_mul_cos_pow_odd (p : ℝ) (m : ℕ) :
    ∫ ψ in Ioo (0 : ℝ) Real.pi, (Real.sin ψ) ^ p * (Real.cos ψ) ^ (2 * m + 1) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  let f : ℝ → ℝ := fun ψ ↦ (Real.sin ψ) ^ p * (Real.cos ψ) ^ (2 * m + 1)
  have hsym := intervalIntegral.integral_comp_sub_left f Real.pi (a := (0 : ℝ)) (b := Real.pi)
  rw [sub_self, sub_zero] at hsym
  have hneg : ∫ ψ in (0 : ℝ)..Real.pi, f (Real.pi - ψ) = -(∫ ψ in (0 : ℝ)..Real.pi, f ψ) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
    dsimp only [f]; rw [Real.sin_pi_sub, Real.cos_pi_sub, pow_succ, pow_mul, neg_sq, ← pow_mul,
      show Real.sin ψ ^ p * (Real.cos ψ ^ (2 * m) * -Real.cos ψ) =
        -(Real.sin ψ ^ p * (Real.cos ψ ^ (2 * m) * Real.cos ψ)) by ring, ← pow_succ]
  change ∫ ψ in (0 : ℝ)..Real.pi, f ψ = 0; linarith

private lemma intervalIntegral_cos_pow_odd (m : ℕ) :
    ∫ ψ in (0 : ℝ)..Real.pi, (Real.cos ψ) ^ (2 * m + 1) = 0 := by
  have h := JacobiProduct.integral_Ioo_sin_rpow_mul_cos_pow_odd 0 m
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le] at h
  simpa using h

/-- Binomial expansion of `P.eval (a + b)`. -/
theorem JacobiProduct.poly_eval_add_eq_sum (P : ℝ[X]) (a b : ℝ) :
    P.eval (a + b) = ∑ k ∈ range (P.natDegree + 1), ∑ j ∈ range (k + 1),
      P.coeff k * (k.choose j : ℝ) * a ^ (k - j) * b ^ j := by
  rw [eval_eq_sum_range]; refine sum_congr rfl fun k _ ↦ ?_
  rw [add_comm a b, add_pow, mul_sum]; exact sum_congr rfl fun j _ ↦ by ring

private lemma hasDerivAt_sum_finset {ι : Type*} (s : Finset ι) (c : ι → ℝ → ℝ)
    (hc : ∀ i ∈ s, Differentiable ℝ (c i)) (m : ι → ℝ) (θ : ℝ) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, c i t * m i) (∑ i ∈ s, deriv (c i) θ * m i) θ := by
  convert HasDerivAt.sum fun i hi ↦ ((hc i hi θ).hasDerivAt).mul_const (m i) using 1
  ext t; simp only [Finset.sum_apply]

/-- Fundamental theorem of calculus helper on `(a, b)` for derivatives vanishing at endpoints. -/
theorem JacobiProduct.integral_Ioo_eq_zero_of_hasDerivAt {a b : ℝ} (hab : a ≤ b) (F G : ℝ → ℝ)
    (hF_cont : ContinuousOn F (Icc a b)) (hFa : F a = 0) (hFb : F b = 0)
    (hFd : ∀ x ∈ Ioo a b, HasDerivAt F (G x) x) (hG : IntervalIntegrable G volume a b) :
    ∫ x in Ioo a b, G x = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hFd hG, hFa, hFb, sub_zero]

/-- Differentiates a finite separable integral `s ↦ ∫ p, (∑ t ∈ S, c t s * m t p) ∂μ` once and
twice at `θ`, matching local derivatives `F1` and `F2` of any locally agreeing function `F`. -/
theorem JacobiProduct.integral_first_second_deriv_of_sep_eq {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (S : Finset ι) (c : ι → ℝ → ℝ) (m : ι → Ω → ℝ) (u du ddu : ℝ → Ω → ℝ)
    (hc : ∀ t ∈ S, ContDiff ℝ 2 (c t)) (hm : ∀ t ∈ S, Integrable (m t) μ)
    (hu : ∀ s p, u s p = ∑ t ∈ S, c t s * m t p)
    (hdu : ∀ s p, HasDerivAt (fun r ↦ u r p) (du s p) s)
    (hddu : ∀ s p, HasDerivAt (fun r ↦ du r p) (ddu s p) s)
    {F : ℝ → ℝ} {θ : ℝ} (hF_nhds : F =ᶠ[𝓝 θ] fun s ↦ ∫ p, u s p ∂μ)
    {F1 F2 : ℝ} (hF1 : HasDerivAt F F1 θ) (hF2 : HasDerivAt (fun s ↦ deriv F s) F2 θ) :
    F1 = (∫ p, du θ p ∂μ) ∧ F2 = (∫ p, ddu θ p ∂μ) := by
  have hc_d : ∀ t ∈ S, Differentiable ℝ (c t) := fun t ht ↦ (hc t ht).differentiable (by norm_num)
  have hc'_d : ∀ t ∈ S, Differentiable ℝ (deriv (c t)) := fun t ht ↦
    (hc t ht).differentiable_deriv_two
  let M : ι → ℝ := fun t ↦ ∫ p, m t p ∂μ
  have hint_u : ∀ s, ∫ p, u s p ∂μ = ∑ t ∈ S, c t s * M t := fun s ↦ by
    simp_rw [hu s]; rw [MeasureTheory.integral_finsetSum S fun t ht ↦ (hm t ht).const_mul _]
    exact sum_congr rfl fun t _ ↦ integral_const_mul _ _
  have hdu_eq : ∀ s p, du s p = ∑ t ∈ S, deriv (c t) s * m t p := fun s p ↦
    (hdu s p).unique ((hasDerivAt_sum_finset S c hc_d (fun t ↦ m t p) s).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ hu r p))
  have hddu_eq : ∀ p, ddu θ p = ∑ t ∈ S, deriv (deriv (c t)) θ * m t p := fun p ↦
    (hddu θ p).unique ((hasDerivAt_sum_finset S (fun t ↦ deriv (c t)) hc'_d
      (fun t ↦ m t p) θ).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ hdu_eq r p))
  have hint_du : ∀ s, ∫ p, du s p ∂μ = ∑ t ∈ S, deriv (c t) s * M t := fun s ↦ by
    simp_rw [hdu_eq s]; rw [MeasureTheory.integral_finsetSum S fun t ht ↦ (hm t ht).const_mul _]
    exact sum_congr rfl fun t _ ↦ integral_const_mul _ _
  have hint_ddu : ∫ p, ddu θ p ∂μ = ∑ t ∈ S, deriv (deriv (c t)) θ * M t := by
    simp_rw [hddu_eq]; rw [MeasureTheory.integral_finsetSum S fun t ht ↦ (hm t ht).const_mul _]
    exact sum_congr rfl fun t _ ↦ integral_const_mul _ _
  have hI1 : ∀ s, HasDerivAt (fun r ↦ ∫ p, u r p ∂μ) (∫ p, du s p ∂μ) s := fun s ↦ by
    rw [hint_du s]; exact (hasDerivAt_sum_finset S c hc_d M s).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ hint_u r)
  have hI2 : HasDerivAt (fun r ↦ ∫ p, du r p ∂μ) (∫ p, ddu θ p ∂μ) θ := by
    rw [hint_ddu]; exact (hasDerivAt_sum_finset S (fun t ↦ deriv (c t)) hc'_d M
      θ).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ hint_du r)
  have hF_d1_nhds : deriv F =ᶠ[𝓝 θ] fun s ↦ ∫ p, du s p ∂μ := by
    filter_upwards [eventually_eventually_nhds.mpr hF_nhds] with s hs
    rw [Filter.EventuallyEq.deriv_eq hs, (hI1 s).deriv]
  exact ⟨hF1.unique ((hI1 θ).congr_of_eventuallyEq hF_nhds),
    hF2.unique (hI2.congr_of_eventuallyEq hF_d1_nhds)⟩

end AnalyticHelpers

section LaplaceLegendre

private noncomputable def legendreAvgPoly (P : ℝ[X]) (y : ℝ) : ℝ[X] :=
  ∑ k ∈ range (P.natDegree + 1), ∑ j ∈ range (k + 1), if Even j then
    C (P.coeff k * (k.choose j : ℝ) * y ^ (k - j) * (1 - y ^ 2) ^ (j / 2) *
      ((1 / Real.pi) * ∫ ψ in (0 : ℝ)..Real.pi, (Real.cos ψ) ^ j)) * X ^ (k - j) *
      (1 - X ^ 2) ^ (j / 2)
  else 0

private lemma natDegree_legendreAvgPoly_le (P : ℝ[X]) (y : ℝ) :
    (legendreAvgPoly P y).natDegree ≤ P.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hkP := Nat.lt_succ_iff.mp (mem_range.mp hk); have hjk := Nat.lt_succ_iff.mp (mem_range.mp hj)
  split_ifs with hev
  · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hev; rw [Nat.mul_div_cancel_left m zero_lt_two]
    have h1 := (natDegree_C_mul_le (P.coeff k * (k.choose (2 * m) : ℝ) * y ^ (k - 2 * m) *
      (1 - y ^ 2) ^ m * ((1 / Real.pi) * ∫ ψ in (0 : ℝ)..Real.pi, (Real.cos ψ) ^ (2 * m)))
      (X ^ (k - 2 * m))).trans (natDegree_X_pow_le _)
    have h2 : ((1 - X ^ 2 : ℝ[X]) ^ m).natDegree ≤ 2 * m := natDegree_pow_le.trans (by
      have hsq : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      nlinarith)
    exact natDegree_mul_le.trans ((add_le_add h1 h2).trans (by omega))
  · simp

private lemma legendreAvgPoly_eval {P : ℝ[X]} {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    (legendreAvgPoly P y).eval x = (1 / Real.pi) * ∫ ψ in (0 : ℝ)..Real.pi,
      P.eval (x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos ψ) := by
  have hxsq : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hysq : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hpt : ∀ ψ : ℝ, P.eval (x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos ψ) =
      ∑ k ∈ range (P.natDegree + 1), ∑ j ∈ range (k + 1), (P.coeff k * (k.choose j : ℝ) *
        (x * y) ^ (k - j) * Real.sqrt (1 - x ^ 2) ^ j * Real.sqrt (1 - y ^ 2) ^ j) *
        (Real.cos ψ) ^ j := fun ψ ↦ by
    rw [JacobiProduct.poly_eval_add_eq_sum]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, mul_pow]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum (f := fun k ψ ↦ ∑ j ∈ range (k + 1),
      (P.coeff k * (k.choose j : ℝ) * (x * y) ^ (k - j) * Real.sqrt (1 - x ^ 2) ^ j *
        Real.sqrt (1 - y ^ 2) ^ j) * (Real.cos ψ) ^ j)
      (fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 Real.pi),
    mul_sum, legendreAvgPoly, eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (f := fun j ψ ↦ (P.coeff k * (k.choose j : ℝ) *
      (x * y) ^ (k - j) * Real.sqrt (1 - x ^ 2) ^ j * Real.sqrt (1 - y ^ 2) ^ j) * (Real.cos ψ) ^ j)
      (fun j _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 Real.pi), mul_sum, eval_finsetSum]
  refine sum_congr rfl fun j _ ↦ ?_; rw [intervalIntegral.integral_const_mul]
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    simp only [hev, ↓reduceIte, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
    rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by omega,
      pow_mul (Real.sqrt (1 - x ^ 2)), Real.sq_sqrt hxsq,
      pow_mul (Real.sqrt (1 - y ^ 2)), Real.sq_sqrt hysq, mul_pow]; ring
  · simp only [Nat.not_even_iff_odd.mpr ⟨m, rfl⟩, ↓reduceIte, eval_zero,
      intervalIntegral_cos_pow_odd m, mul_zero]

/-- **Laplace–Legendre product formula**: for all `n : ℕ` and `x, y ∈ [-1, 1]`,
`P_n^{(0,0)}(x) P_n^{(0,0)}(y) = (1 / π) ∫_0^π P_n^{(0,0)}(xy + √(1-x^2)√(1-y^2) cos ψ) dψ`. -/
theorem jacobiPoly_zero_zero_mul_eq_integral (n : ℕ) {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    (jacobiPoly ℝ 0 0 n).eval x * (jacobiPoly ℝ 0 0 n).eval y =
      (1 / Real.pi) * ∫ ψ in (0 : ℝ)..Real.pi, (jacobiPoly ℝ 0 0 n).eval
        (x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos ψ) := by
  let P := jacobiPoly ℝ 0 0 n
  suffices hinner : ∀ eta ∈ Ioo (0 : ℝ) Real.pi, ∀ t ∈ Icc (-1 : ℝ) 1,
      P.eval t * P.eval (Real.cos eta) = (1 / Real.pi) * ∫ ψ in (0 : ℝ)..Real.pi,
        P.eval (t * Real.cos eta + Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - Real.cos eta ^ 2) *
          Real.cos ψ) by
    rcases eq_or_lt_of_le hy.1 with rfl | hy1
    · have harg : ∀ ψ : ℝ, x * (-1) + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (-1 : ℝ) ^ 2) *
          Real.cos ψ = -x := fun ψ ↦ by norm_num
      simp_rw [harg, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [show (1 / Real.pi) * (Real.pi * P.eval (-x)) = P.eval (-x) by
          field_simp [Real.pi_pos.ne'],
        show P.eval (-x) = (-1 : ℝ) ^ n * P.eval x by
          simpa [P] using jacobiPoly_eval_neg ℝ 0 0 n x,
        show P.eval (-1) = (-1 : ℝ) ^ n by
          dsimp only [P]; rw [eval_neg_one_jacobiPoly, zero_add, Ring.choose_natCast,
            Nat.choose_self, Nat.cast_one, mul_one]]; ring
    · rcases eq_or_lt_of_le hy.2 with rfl | hy2
      · have harg : ∀ ψ : ℝ, x * 1 + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - (1 : ℝ) ^ 2) *
            Real.cos ψ = x := fun ψ ↦ by norm_num
        simp_rw [harg, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        rw [show (1 / Real.pi) * (Real.pi * P.eval x) = P.eval x by field_simp [Real.pi_pos.ne'],
          show P.eval 1 = 1 by dsimp only [P]; rw [eval_one_jacobiPoly, zero_add,
            Ring.choose_natCast, Nat.choose_self, Nat.cast_one], mul_one]
      · have h := hinner (Real.arccos y) ⟨Real.arccos_pos.mpr hy2, Real.arccos_lt_pi.mpr hy1⟩ x hx
        rwa [Real.cos_arccos hy.1 hy.2] at h
  intro eta heta t ht; rw [← legendreAvgPoly_eval ht ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩]
  let Q := legendreAvgPoly P (Real.cos eta)
  have hQ_ode : (1 - X ^ 2) * Q.derivative.derivative + (C (0 - 0 : ℝ) - C (0 + 0 + 2) * X) *
      Q.derivative + C ((n : ℝ) * ((n : ℝ) + 0 + 0 + 1)) * Q = 0 := by
    refine JacobiProduct.eq_zero_of_eq_zero_on_Ioo fun z hz ↦ ?_
    set θ : ℝ := Real.arccos z
    have hθ : θ ∈ Ioo (0 : ℝ) Real.pi := ⟨Real.arccos_pos.mpr hz.2, Real.arccos_lt_pi.mpr hz.1⟩
    have hsinθ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hsin_eta := Real.sin_pos_of_pos_of_lt_pi heta.1 heta.2
    have hz_eq : Real.cos θ = z := Real.cos_arccos hz.1.le hz.2.le
    let Z : ℝ → ℝ → ℝ := fun s ψ ↦
      Real.cos s * Real.cos eta + Real.sin s * Real.sin eta * Real.cos ψ
    let u : ℝ → ℝ → ℝ := fun s ψ ↦ P.eval (Z s ψ)
    let du : ℝ → ℝ → ℝ := fun s ψ ↦ P.derivative.eval (Z s ψ) *
      (-Real.sin s * Real.cos eta + Real.cos s * Real.sin eta * Real.cos ψ)
    let ddu : ℝ → ℝ → ℝ := fun s ψ ↦ P.derivative.derivative.eval (Z s ψ) *
      (-Real.sin s * Real.cos eta + Real.cos s * Real.sin eta * Real.cos ψ) ^ 2 +
      P.derivative.eval (Z s ψ) * (-Z s ψ)
    let S := (range (P.natDegree + 1)).sigma fun k ↦ range (k + 1)
    let c : (Σ _ : ℕ, ℕ) → ℝ → ℝ := fun p s ↦ P.coeff p.1 * (p.1.choose p.2 : ℝ) *
      (Real.cos s * Real.cos eta) ^ (p.1 - p.2) * (Real.sin s * Real.sin eta) ^ p.2
    let m : (Σ _ : ℕ, ℕ) → ℝ → ℝ := fun p ψ ↦ (Real.cos ψ) ^ p.2
    have hZ_d : ∀ s ψ : ℝ, HasDerivAt (fun r ↦ Z r ψ)
        (-Real.sin s * Real.cos eta + Real.cos s * Real.sin eta * Real.cos ψ) s := fun s ψ ↦ by
      dsimp only [Z]; refine (((Real.hasDerivAt_cos s).mul_const _).add
        (((Real.hasDerivAt_sin s).mul_const _).mul_const _)).congr_deriv ?_; ring
    have hF_eq : ∀ s ∈ Ioo (0 : ℝ) Real.pi,
        Real.pi * Q.eval (Real.cos s) = ∫ ψ in Ioo (0 : ℝ) Real.pi, u s ψ := fun s hs ↦ by
      have hsins := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
      rw [legendreAvgPoly_eval ⟨Real.neg_one_le_cos s, Real.cos_le_one s⟩
          ⟨Real.neg_one_le_cos eta, Real.cos_le_one eta⟩, ← mul_assoc,
        mul_one_div_cancel Real.pi_pos.ne', one_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun ψ _ ↦ ?_
      rw [show Real.sqrt (1 - Real.cos s ^ 2) = Real.sin s by rw [show 1 - Real.cos s ^ 2 =
          Real.sin s ^ 2 by linarith [Real.sin_sq_add_cos_sq s], Real.sqrt_sq hsins.le],
        show Real.sqrt (1 - Real.cos eta ^ 2) = Real.sin eta by rw [show 1 - Real.cos eta ^ 2 =
          Real.sin eta ^ 2 by linarith [Real.sin_sq_add_cos_sq eta], Real.sqrt_sq hsin_eta.le]]
    have hQ1 : ∀ s, HasDerivAt (fun r ↦ Real.pi * Q.eval (Real.cos r))
        (Real.pi * (Q.derivative.eval (Real.cos s) * (-Real.sin s))) s := fun s ↦ by
      refine (((Q.hasDerivAt (Real.cos s)).comp s (Real.hasDerivAt_cos s)).const_mul
        Real.pi).congr_deriv ?_; ring
    have hQ2 : HasDerivAt (fun r ↦ deriv (fun s ↦ Real.pi * Q.eval (Real.cos s)) r)
        (Real.pi * (Q.derivative.derivative.eval (Real.cos θ) * (Real.sin θ) ^ 2 +
          Q.derivative.eval (Real.cos θ) * (-Real.cos θ))) θ := by
      have h_eq : (fun r ↦ deriv (fun s ↦ Real.pi * Q.eval (Real.cos s)) r) =
          fun r ↦ Real.pi * (Q.derivative.eval (Real.cos r) * (-Real.sin r)) := by
        ext r; exact (hQ1 r).deriv
      rw [h_eq]; refine ((((Q.derivative.hasDerivAt (Real.cos θ)).comp θ
        (Real.hasDerivAt_cos θ)).mul (Real.hasDerivAt_sin θ).neg).const_mul Real.pi).congr_deriv ?_
      dsimp only [Function.comp_apply, Pi.neg_apply]; ring
    obtain ⟨hQd1, hQd2⟩ := JacobiProduct.integral_first_second_deriv_of_sep_eq
      (μ := volume.restrict (Ioo 0 Real.pi)) S c m u du ddu (fun p _ ↦ by dsimp only [c]; fun_prop)
      (fun p _ ↦ ((Real.continuous_cos.pow p.2).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self)
      (fun s ψ ↦ by
        dsimp only [u, c, m]; rw [JacobiProduct.poly_eval_add_eq_sum, Finset.sum_sigma']
        refine sum_congr rfl fun p _ ↦ ?_; rw [mul_pow]; ring)
      (fun s ψ ↦ by
        refine ((P.hasDerivAt (Z s ψ)).comp s (hZ_d s ψ)).congr_deriv ?_; dsimp only [du])
      (fun s ψ ↦ by
        have hdZ' : HasDerivAt (fun r ↦ -Real.sin r * Real.cos eta +
            Real.cos r * Real.sin eta * Real.cos ψ) (-Z s ψ) s := by
          dsimp only [Z]; refine (((Real.hasDerivAt_sin s).neg.mul_const _).add
            (((Real.hasDerivAt_cos s).mul_const _).mul_const _)).congr_deriv ?_; ring
        refine (((P.derivative.hasDerivAt (Z s ψ)).comp s (hZ_d s ψ)).mul hdZ').congr_deriv ?_
        dsimp only [ddu, Function.comp_apply]; ring)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hθ) hF_eq) (hQ1 θ) hQ2
    have hψ_zero : ∫ ψ in Ioo (0 : ℝ) Real.pi,
        (P.derivative.derivative.eval (Z θ ψ) * (-Real.sin θ * Real.sin eta * Real.sin ψ) ^ 2 +
          P.derivative.eval (Z θ ψ) * (-Real.sin θ * Real.sin eta * Real.cos ψ)) = 0 := by
      refine JacobiProduct.integral_Ioo_eq_zero_of_hasDerivAt Real.pi_pos.le
        (fun ψ ↦ P.derivative.eval (Z θ ψ) * (-Real.sin θ * Real.sin eta * Real.sin ψ)) _
        (Continuous.continuousOn (by dsimp only [Z]; fun_prop)) (by simp [Real.sin_zero])
        (by simp [Real.sin_pi]) (fun ψ _ ↦ ?_)
        (Continuous.intervalIntegrable (by dsimp only [Z]; fun_prop) 0 Real.pi)
      have hdZψ : HasDerivAt (fun s ↦ Z θ s) (-Real.sin θ * Real.sin eta * Real.sin ψ) ψ := by
        dsimp only [Z]; refine ((hasDerivAt_const _ _).add
          ((hasDerivAt_const _ _).mul (Real.hasDerivAt_cos ψ))).congr_deriv ?_; ring
      refine (((P.derivative.hasDerivAt (Z θ ψ)).comp ψ hdZψ).mul
        ((Real.hasDerivAt_sin ψ).const_mul _)).congr_deriv ?_
      dsimp only [Function.comp_apply]; ring
    have hpt_ode : ∀ ψ : ℝ, ddu θ ψ + (Real.cos θ / Real.sin θ) * du θ ψ +
        ((Real.sin θ) ^ 2)⁻¹ * (P.derivative.derivative.eval (Z θ ψ) *
          (-Real.sin θ * Real.sin eta * Real.sin ψ) ^ 2 + P.derivative.eval (Z θ ψ) *
          (-Real.sin θ * Real.sin eta * Real.cos ψ)) = -((n : ℝ) * ((n : ℝ) + 1)) * u θ ψ := by
      intro ψ; have hev := congrArg (eval (Z θ ψ)) (jacobiPoly_ode ℝ 0 0 n)
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one,
        sub_self, zero_add, add_zero, zero_sub, neg_mul, eval_zero] at hev
      have hsθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1 = 0 := by linarith [Real.sin_sq_add_cos_sq θ]
      have hsη : Real.sin eta ^ 2 + Real.cos eta ^ 2 - 1 = 0 := by
        linarith [Real.sin_sq_add_cos_sq eta]
      have hsψ : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 - 1 = 0 := by linarith [Real.sin_sq_add_cos_sq ψ]
      have h1Z : 1 - Z θ ψ ^ 2 = (-Real.sin θ * Real.cos eta + Real.cos θ * Real.sin eta *
          Real.cos ψ) ^ 2 + (Real.sin eta * Real.sin ψ) ^ 2 := by
        dsimp only [Z]; linear_combination -(Real.cos eta ^ 2 + Real.sin eta ^ 2 * Real.cos ψ ^ 2) *
          hsθ - hsη - Real.sin eta ^ 2 * hsψ
      rw [h1Z] at hev; apply mul_left_cancel₀ (pow_ne_zero 2 hsinθ.ne')
      have hc1 : Real.sin θ ^ 2 * ((Real.cos θ / Real.sin θ) * du θ ψ) =
          Real.cos θ * Real.sin θ * du θ ψ := by field_simp [hsinθ.ne']
      have hc2 : Real.sin θ ^ 2 * (((Real.sin θ) ^ 2)⁻¹ * (P.derivative.derivative.eval (Z θ ψ) *
          (-Real.sin θ * Real.sin eta * Real.sin ψ) ^ 2 + P.derivative.eval (Z θ ψ) *
          (-Real.sin θ * Real.sin eta * Real.cos ψ))) =
          P.derivative.derivative.eval (Z θ ψ) * (-Real.sin θ * Real.sin eta * Real.sin ψ) ^ 2 +
          P.derivative.eval (Z θ ψ) * (-Real.sin θ * Real.sin eta * Real.cos ψ) := by
        rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hsinθ.ne')]
      rw [mul_add, mul_add, hc1, hc2]; dsimp only [ddu, du, u, Z] at hev ⊢
      linear_combination Real.sin θ ^ 2 * hev +
        Real.sin θ * P.derivative.eval (Z θ ψ) * Real.sin eta * Real.cos ψ * hsθ
    have hint_c : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (Ioo 0 Real.pi) volume := fun f hf ↦
      (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_du := hint_c (du θ) (by dsimp only [du, Z]; fun_prop)
    have hint_ddu := hint_c (ddu θ) (by dsimp only [ddu, Z]; fun_prop)
    have hint_ψ := hint_c (fun ψ ↦ ((Real.sin θ) ^ 2)⁻¹ * (P.derivative.derivative.eval (Z θ ψ) *
      (-Real.sin θ * Real.sin eta * Real.sin ψ) ^ 2 + P.derivative.eval (Z θ ψ) *
      (-Real.sin θ * Real.sin eta * Real.cos ψ))) (by dsimp only [Z]; fun_prop)
    have hsum_i : (∫ ψ in Ioo (0 : ℝ) Real.pi, ddu θ ψ) +
          (Real.cos θ / Real.sin θ) * (∫ ψ in Ioo (0 : ℝ) Real.pi, du θ ψ) =
        -((n : ℝ) * ((n : ℝ) + 1)) * ∫ ψ in Ioo (0 : ℝ) Real.pi, u θ ψ := by
      have h0 : (∫ ψ in Ioo (0 : ℝ) Real.pi, ddu θ ψ + (Real.cos θ / Real.sin θ) * du θ ψ) =
          (∫ ψ in Ioo (0 : ℝ) Real.pi, ddu θ ψ + (Real.cos θ / Real.sin θ) * du θ ψ) +
            ∫ ψ in Ioo (0 : ℝ) Real.pi, ((Real.sin θ) ^ 2)⁻¹ *
              (P.derivative.derivative.eval (Z θ ψ) *
                (-Real.sin θ * Real.sin eta * Real.sin ψ) ^ 2 +
                P.derivative.eval (Z θ ψ) * (-Real.sin θ * Real.sin eta * Real.cos ψ)) := by
        rw [integral_const_mul, hψ_zero, mul_zero, add_zero]
      rw [← integral_const_mul (Real.cos θ / Real.sin θ),
        ← integral_add hint_ddu (hint_du.const_mul _), h0]
      exact (integral_add (hint_ddu.add (hint_du.const_mul _)) hint_ψ).symm.trans
        ((setIntegral_congr_fun measurableSet_Ioo fun ψ _ ↦ hpt_ode ψ).trans
          (integral_const_mul _ _))
    rw [← hQd2, ← hQd1, ← hF_eq θ hθ] at hsum_i
    have hpi_cancel := mul_left_cancel₀ Real.pi_pos.ne' (by linear_combination hsum_i :
      Real.pi * (Q.derivative.derivative.eval (Real.cos θ) * (Real.sin θ) ^ 2 +
        Q.derivative.eval (Real.cos θ) * (-Real.cos θ) +
        (Real.cos θ / Real.sin θ) * (Q.derivative.eval (Real.cos θ) * (-Real.sin θ))) =
      Real.pi * (-((n : ℝ) * ((n : ℝ) + 1)) * Q.eval (Real.cos θ)))
    have hsimp : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hcot : (Real.cos θ / Real.sin θ) * (Q.derivative.eval (Real.cos θ) * (-Real.sin θ)) =
        -(Real.cos θ) * Q.derivative.eval (Real.cos θ) := by field_simp [hsinθ.ne']
    rw [hsimp, hcot] at hpi_cancel
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, sub_self,
      zero_add, add_zero, zero_sub, neg_mul, ← hz_eq]; linear_combination hpi_cancel
  have huniq := eq_C_mul_jacobiPoly_of_ode 0 0 n (fun k _ ↦ by positivity)
    ((natDegree_legendreAvgPoly_le P (Real.cos eta)).trans (natDegree_jacobiPoly_le ℝ 0 0 n)) hQ_ode
  have hQ1 : Q.eval 1 = P.eval (Real.cos eta) := by
    rw [legendreAvgPoly_eval ⟨by norm_num, le_rfl⟩ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩]
    simp only [one_mul, one_pow, sub_self, Real.sqrt_zero, zero_mul, add_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [Real.pi_pos.ne']
  have hev1 := congrArg (eval (1 : ℝ)) huniq
  rw [eval_mul, eval_C, hQ1, show P.eval 1 = 1 by
    dsimp only [P]; rw [eval_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self,
      Nat.cast_one], mul_one] at hev1
  have hQ_eq := congrArg (eval t) huniq; rw [← hev1, eval_mul, eval_C] at hQ_eq; rw [hQ_eq]; ring

end LaplaceLegendre

section QuadraticTransform

/-- Quadratic transformation relating `(0, -1/2)` Jacobi polynomials to Legendre polynomials of
twice the degree: `P_n^{(0, -1/2)}(2 X^2 - 1) = P_{2n}^{(0, 0)}(X)`. -/
theorem jacobiPoly_zero_neg_half_comp_two_sq_sub_one (n : ℕ) :
    (jacobiPoly ℝ 0 (-(1 / 2)) n).comp (2 * X ^ 2 - 1) = jacobiPoly ℝ 0 0 (2 * n) := by
  let R : ℝ[X] := (jacobiPoly ℝ 0 (-(1 / 2)) n).comp (2 * X ^ 2 - 1)
  have hR_ode := jacobiPoly_comp_two_mul_sq_sub_one_ode (K := ℝ) 0 (-(1 / 2)) n
  dsimp only at hR_ode
  have hC2 : (C (2 : ℝ) * X ^ 2 - 1 : ℝ[X]) = 2 * X ^ 2 - 1 := by simp [C_ofNat]
  rw [hC2] at hR_ode
  have hX_fac : X * ((1 - X ^ 2) * R.derivative.derivative +
      (C (0 - 0 : ℝ) - C (0 + 0 + 2) * X) * R.derivative +
      C (((2 * n : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) + 0 + 0 + 1)) * R) = 0 := by
    rw [show (2 : ℝ) * -(1 / 2) + 1 = 0 by norm_num, show (2 : ℝ) * 0 + 2 * -(1 / 2) + 3 = 2 by
        norm_num,
      show 4 * (n : ℝ) * ((n : ℝ) + 0 + -(1 / 2) + 1) = ((2 * n : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) + 1)
        by push_cast; ring] at hR_ode
    simp only [sub_self, map_zero, zero_sub, zero_add, add_zero, C_ofNat] at hR_ode ⊢
    rw [← hR_ode]; dsimp only [R]
    simp only [mul_add, ← mul_assoc, mul_neg, mul_comm X (C _), mul_comm X (2 : ℝ[X]),
      show (2 : ℝ[X]) * X * X = 2 * X ^ 2 by rw [mul_assoc, sq]]
  have hdeg : R.natDegree ≤ 2 * n := natDegree_comp_le.trans (by
    have h1 := natDegree_jacobiPoly_le ℝ 0 (-(1 / 2 : ℝ)) n
    have h2 : (2 * X ^ 2 - 1 : ℝ[X]).natDegree ≤ 2 := by
      rw [← hC2]; exact (natDegree_sub_le _ _).trans
        (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    nlinarith)
  have huniq := eq_C_mul_jacobiPoly_of_ode 0 0 (2 * n) (fun k _ ↦ by positivity) hdeg
    ((mul_eq_zero.mp hX_fac).resolve_left X_ne_zero)
  have hR1 : R.eval 1 = 1 := by
    simp only [R, eval_comp, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one, one_pow,
      mul_one]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, eval_one_jacobiPoly, zero_add, Ring.choose_natCast,
      Nat.choose_self, Nat.cast_one]
  have hJ1 : (jacobiPoly ℝ 0 0 (2 * n)).eval 1 = 1 := by
    rw [eval_one_jacobiPoly, zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]
  have hev1 := congrArg (eval (1 : ℝ)) huniq; rw [eval_mul, eval_C, hR1, hJ1, mul_one] at hev1
  rw [← hev1, map_one, one_mul] at huniq; exact huniq

/-- Product formula for `(0, -1/2)` Jacobi polynomials on `[-1, 1]`:
`P_n^{(0, -1/2)}(x) P_n^{(0, -1/2)}(y)` equals the uniform cosine integral of
`P_n^{(0, -1/2)}(2 (√((1+x)/2)√((1+y)/2) + √((1-x)/2)√((1-y)/2) cos ψ)^2 - 1)` on `[0, π]`. -/
theorem jacobiPoly_zero_neg_half_mul_eq_integral (n : ℕ) {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    (jacobiPoly ℝ 0 (-(1 / 2)) n).eval x * (jacobiPoly ℝ 0 (-(1 / 2)) n).eval y =
      (1 / Real.pi) * ∫ ψ in (0 : ℝ)..Real.pi, (jacobiPoly ℝ 0 (-(1 / 2)) n).eval
        (2 * (Real.sqrt ((1 + x) / 2) * Real.sqrt ((1 + y) / 2) +
          Real.sqrt ((1 - x) / 2) * Real.sqrt ((1 - y) / 2) * Real.cos ψ) ^ 2 - 1) := by
  set u : ℝ := Real.sqrt ((1 + x) / 2); set v : ℝ := Real.sqrt ((1 + y) / 2)
  have hu : u ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [Real.sqrt_nonneg ((1 + x) / 2)], Real.sqrt_le_one.mpr (by linarith [hx.2])⟩
  have hv : v ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [Real.sqrt_nonneg ((1 + y) / 2)], Real.sqrt_le_one.mpr (by linarith [hy.2])⟩
  have hus : Real.sqrt (1 - u ^ 2) = Real.sqrt ((1 - x) / 2) := by
    rw [Real.sq_sqrt (by linarith [hx.1])]; congr 1; ring
  have hvs : Real.sqrt (1 - v ^ 2) = Real.sqrt ((1 - y) / 2) := by
    rw [Real.sq_sqrt (by linarith [hy.1])]; congr 1; ring
  have hleg := jacobiPoly_zero_zero_mul_eq_integral (2 * n) hu hv
  have htr : ∀ z : ℝ, (jacobiPoly ℝ 0 0 (2 * n)).eval z =
      (jacobiPoly ℝ 0 (-(1 / 2)) n).eval (2 * z ^ 2 - 1) := fun z ↦ by
    rw [← jacobiPoly_zero_neg_half_comp_two_sq_sub_one n, eval_comp]
    simp [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
  rw [htr u, htr v, show 2 * u ^ 2 - 1 = x by rw [Real.sq_sqrt (by linarith [hx.1])]; ring,
    show 2 * v ^ 2 - 1 = y by rw [Real.sq_sqrt (by linarith [hy.1])]; ring] at hleg
  rw [hleg]; congr 1; exact intervalIntegral.integral_congr fun ψ _ ↦ by rw [htr _, hus, hvs]

end QuadraticTransform

section KoornwinderWeight

/-- Koornwinder's two-dimensional Jacobi product weight on `(0, 1) × (0, π)`:
`(1 - r^2)^(α - β - 1) * r^(2β + 1) * (sin ψ)^(2β)`. -/
def jacobiProductWeight (α β : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ (2 * β + 1) * (Real.sin p.2) ^ (2 * β)

/-- Definitional expansion of `Polynomial.jacobiProductWeight`. -/
theorem jacobiProductWeight_def (α β : ℝ) (p : ℝ × ℝ) :
    jacobiProductWeight α β p =
      (1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ (2 * β + 1) * (Real.sin p.2) ^ (2 * β) := by rfl

@[simp, grind =]
theorem jacobiProductWeight_apply (α β r ψ : ℝ) :
    jacobiProductWeight α β (r, ψ) =
      (1 - r ^ 2) ^ (α - β - 1) * r ^ (2 * β + 1) * (Real.sin ψ) ^ (2 * β) := by rfl

/-- Nonnegativity of `jacobiProductWeight α β` on `[0, 1] × [0, π]`. -/
theorem jacobiProductWeight_nonneg (α β : ℝ) {p : ℝ × ℝ} (hp1 : p.1 ∈ Icc (0 : ℝ) 1)
    (hp2 : p.2 ∈ Icc (0 : ℝ) Real.pi) : 0 ≤ jacobiProductWeight α β p := by
  rw [jacobiProductWeight_def]
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (by nlinarith [hp1.1, hp1.2]) _) (Real.rpow_nonneg hp1.1 _))
    (Real.rpow_nonneg (Real.sin_nonneg_of_mem_Icc hp2) _)

/-- Strict positivity of `jacobiProductWeight α β` on `(0, 1) × (0, π)`. -/
theorem jacobiProductWeight_pos (α β : ℝ) {p : ℝ × ℝ} (hp1 : p.1 ∈ Ioo (0 : ℝ) 1)
    (hp2 : p.2 ∈ Ioo (0 : ℝ) Real.pi) : 0 < jacobiProductWeight α β p := by
  rw [jacobiProductWeight_def]
  exact mul_pos
    (mul_pos (Real.rpow_pos_of_pos (by nlinarith [hp1.1, hp1.2]) _) (Real.rpow_pos_of_pos hp1.1 _))
    (Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hp2.1 hp2.2) _)

/-- Normalization constant in Koornwinder's positive Jacobi product formula:
`2 Γ(α + 1) / (√π Γ(α - β) Γ(β + 1/2))`. -/
def jacobiProductNormConst (α β : ℝ) : ℝ :=
  2 * Real.Gamma (α + 1) / (Real.sqrt Real.pi * Real.Gamma (α - β) * Real.Gamma (β + 1 / 2))

/-- Definitional formula for `Polynomial.jacobiProductNormConst`. -/
theorem jacobiProductNormConst_def (α β : ℝ) :
    jacobiProductNormConst α β =
      2 * Real.Gamma (α + 1) /
        (Real.sqrt Real.pi * Real.Gamma (α - β) * Real.Gamma (β + 1 / 2)) := by rfl

/-- Strict positivity of `jacobiProductNormConst α β` for `-1 / 2 < β` and `β < α`. -/
theorem jacobiProductNormConst_pos {α β : ℝ} (hβ : -1 / 2 < β) (hβα : β < α) :
    0 < jacobiProductNormConst α β := by
  rw [jacobiProductNormConst_def]
  have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)
  have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < α - β)
  have h3 := Real.Gamma_pos_of_pos (by linarith : 0 < β + 1 / 2)
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- Integrability of `(1 - r^2)^a * r^b` on `(0, 1)` for `a, b > -1`. -/
theorem JacobiProduct.integrableOn_rpow_one_sub_sq_mul_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ a * r ^ b) (Ioo (0 : ℝ) 1) volume := by
  have hb_int := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := (b + 1) / 2) (b := a + 1)
    (by linarith) (by linarith) (u := 0) (v := 1)
  simp only [add_sub_cancel_right] at hb_int
  have hIoo_u := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hb_int).mono_set
    Ioo_subset_Ioc_self
  have him : (fun r : ℝ ↦ r ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
    · intro hu
      exact ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu.1, (Real.sqrt_lt' zero_lt_one).mpr
        (by simpa using hu.2)⟩, Real.sq_sqrt hu.1.le⟩
  have hdr : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * r) (Ioo 0 1) r :=
    fun r _ ↦ ((hasDerivAt_pow 2 r).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioo (0 : ℝ) 1) :=
    fun x hx y hy hxy ↦ by nlinarith [hx.1, hy.1]
  have hpback := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hdr hinj
    (fun u : ℝ ↦ u ^ ((b + 1) / 2 - 1) * (1 - u) ^ a)).mp (by rwa [him])
  refine IntegrableOn.congr_fun (hpback.const_mul (2 : ℝ)⁻¹) (fun r hr ↦ ?_) measurableSet_Ioo
  rw [smul_eq_mul, abs_of_pos (by linarith [hr.1])]
  have hpow : (r ^ 2) ^ ((b + 1) / 2 - 1) * r = r ^ b := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1.le]
    conv_lhs => rhs; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr.1]; congr 1; push_cast; ring
  calc (2 : ℝ)⁻¹ * (2 * r * ((r ^ 2) ^ ((b + 1) / 2 - 1) * (1 - r ^ 2) ^ a))
      = (1 - r ^ 2) ^ a * ((r ^ 2) ^ ((b + 1) / 2 - 1) * r) := by ring
    _ = (1 - r ^ 2) ^ a * r ^ b := by rw [hpow]

private lemma integral_Ioo_one_sub_sq_rpow_mul_rpow {α β : ℝ} (hβ : -1 / 2 < β) (hβα : β < α) :
    ∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ (α - β - 1) * r ^ (2 * β + 1) =
      Real.Gamma (β + 1) * Real.Gamma (α - β) / (2 * Real.Gamma (α + 1)) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := fun r : ℝ ↦ r ^ 2) (f' := fun r : ℝ ↦ 2 * r)
    (g := fun u ↦ u ^ β * (1 - u) ^ (α - β - 1)) (continuous_pow 2).continuousOn
    (fun r _ ↦ (hasDerivAt_pow 2 r).congr_deriv (by ring))
    (fun r hr ↦ by rw [min_eq_left zero_le_one] at hr; linarith [hr.1])
  rw [zero_pow two_ne_zero, one_pow] at hsub
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (a := β + 1) (b := α - β)
    (by linarith) (by linarith)
  simp only [add_sub_cancel_right] at hbeta
  rw [hbeta, ProbabilityTheory.beta, show β + 1 + (α - β) = α + 1 by ring] at hsub
  have hcongr : ∫ r in (0 : ℝ)..1, ((r ^ 2) ^ β * (1 - r ^ 2) ^ (α - β - 1)) * (2 * r) =
      2 * ∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ (α - β - 1) * r ^ (2 * β + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ r ∂volume, r ≠ (0 : ℝ) by rw [ae_iff]; simp] with r _ hr
    rw [Set.uIoc_of_le zero_le_one] at hr
    have hrpow : (r ^ 2) ^ β * r = r ^ (2 * β + 1) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1.le]
      conv_lhs => rhs; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr.1]; congr 1
    linear_combination 2 * (1 - r ^ 2) ^ (α - β - 1) * hrpow
  dsimp only [Function.comp_apply] at hsub; rw [hcongr] at hsub
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← mul_div_cancel_left₀ (∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ (α - β - 1) * r ^ (2 * β + 1))
      two_ne_zero, hsub, div_div, mul_comm _ 2]

private lemma integral_Ioo_sin_rpow {β : ℝ} (hβ : -1 / 2 < β) :
    ∫ ψ in Ioo (0 : ℝ) Real.pi, (Real.sin ψ) ^ (2 * β) =
      Real.Gamma (β + 1 / 2) * Real.sqrt Real.pi / Real.Gamma (β + 1) := by
  have h := integral_gegenbauerPoly_cos_mul_sin_rpow_even (α := 1) (μ := β + 1 / 2)
    (by linarith) 0
  simp only [mul_zero, gegenbauerPoly_zero, eval_one, one_mul, ascPochhammer_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, Real.Gamma_one_half_eq, mul_one] at h
  rw [show 2 * (β + 1 / 2) - 1 = 2 * β by ring, show β + 1 / 2 + 1 / 2 = β + 1 by ring] at h
  rwa [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]

/-- Integrability of `(sin ψ)^(2β)` on `(0, π)` for `-1 / 2 < β`. -/
theorem JacobiProduct.integrableOn_Ioo_sin_rpow {β : ℝ} (hβ : -1 / 2 < β) :
    IntegrableOn (fun ψ : ℝ ↦ (Real.sin ψ) ^ (2 * β)) (Ioo (0 : ℝ) Real.pi) volume := by
  have hint_pos : ∫ ψ in Ioc (0 : ℝ) Real.pi, (Real.sin ψ) ^ (2 * β) ≠ 0 := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioo_sin_rpow hβ]
    have h1 := (Real.Gamma_pos_of_pos (by linarith : 0 < β + 1 / 2)).ne'
    have h2 := (Real.Gamma_pos_of_pos (by linarith : 0 < β + 1)).ne'
    have h3 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    positivity
  exact IntegrableOn.mono_set (Integrable.of_integral_ne_zero hint_pos) Ioo_subset_Ioc_self

private lemma integrableOn_jacobiProductWeight_aux {α β : ℝ} (hβ : -1 / 2 < β) (hβα : β < α)
    (b : ℝ) (hb : -1 < b) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ b * (Real.sin p.2) ^ (2 * β))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) volume := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (JacobiProduct.integrableOn_rpow_one_sub_sq_mul_rpow (by linarith : -1 < α - β - 1)
    hb).mul_prod (JacobiProduct.integrableOn_Ioo_sin_rpow hβ)

/-- Integrability of `jacobiProductWeight α β` on `(0, 1) × (0, π)` for `-1 / 2 < β < α`. -/
theorem integrableOn_jacobiProductWeight {α β : ℝ} (hβ : -1 / 2 < β) (hβα : β < α) :
    IntegrableOn (jacobiProductWeight α β) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) volume := by
  refine (integrableOn_jacobiProductWeight_aux hβ hβα (2 * β + 1) (by linarith)).congr_fun
    (fun p _ ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [jacobiProductWeight_def]

/-- Integrability of a continuous function against the generalized Koornwinder weight on
`(0, 1) × (0, π)`. -/
theorem JacobiProduct.integrableOn_cont_mul_weight {α β : ℝ} (hβ : -1 / 2 < β) (hβα : β < α)
    (b : ℝ) (hb : -1 < b) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun p : ℝ × ℝ ↦
        g p * ((1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ b * (Real.sin p.2) ^ (2 * β)))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) volume := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg.continuousOn
  refine (integrableOn_jacobiProductWeight_aux hβ hβα b hb).bdd_mul (c := C)
    hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  exact hC p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩

/-- Total mass of Koornwinder's Jacobi product weight on `(0, 1) × (0, π)`. -/
theorem integral_jacobiProductWeight {α β : ℝ} (hβ : -1 / 2 < β) (hβα : β < α) :
    ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, jacobiProductWeight α β p =
      (jacobiProductNormConst α β)⁻¹ := by
  have hsep : (fun p : ℝ × ℝ ↦ jacobiProductWeight α β p) =
      fun p ↦ ((1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ (2 * β + 1)) * (Real.sin p.2) ^ (2 * β) := by
    ext p; rw [jacobiProductWeight_def]
  rw [hsep, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r ↦ (1 - r ^ 2) ^ (α - β - 1) * r ^ (2 * β + 1))
      (fun ψ ↦ (Real.sin ψ) ^ (2 * β)) (Ioo 0 1) (Ioo 0 Real.pi),
    integral_Ioo_one_sub_sq_rpow_mul_rpow hβ hβα, integral_Ioo_sin_rpow hβ,
    jacobiProductNormConst_def]
  have h1 := (Real.Gamma_pos_of_pos (by linarith : 0 < β + 1)).ne'
  have h2 := (Real.Gamma_pos_of_pos (by linarith : 0 < α - β)).ne'
  have h3 := (Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne'
  have h4 := (Real.Gamma_pos_of_pos (by linarith : 0 < β + 1 / 2)).ne'
  have h5 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [h1, h2, h3, h4, h5]

end KoornwinderWeight

end Polynomial
