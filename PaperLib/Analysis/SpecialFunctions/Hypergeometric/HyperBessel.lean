module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import PaperLib.Analysis.SpecialFunctions.Racah

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Hyper-Bessel Functions and Generalized Hypergeometric Series `₀F_m`

This module develops the real and complex normalized hyper-Bessel functions, the unnormalized
hyper-Bessel function `J_σ^{(m)}`, the parameter-product coefficients `μ_k(σ)`, the auxiliary
power series `u ↦ ₀F_m(; σ + 1; -u)`, and the order-`0` and order-`1` reductions to the
exponential function and the classical Bessel function of the first kind:

1. **Normalized hyper-Bessel functions** (`Hypergeometric.normHyperBessel`,
   `Hypergeometric.complexNormHyperBessel`): defined on top of `Hypergeometric.generalized`, with
   real-complex compatibility, regularized `Complex.regularizedHGFun` representation under
   non-resonance, global `HasSum` expansions, entire complex and real analyticity on `Set.univ`,
   and global `C^∞` smoothness and continuity.
2. **Hyper-Bessel function** (`Hypergeometric.hyperBessel`): defined via the prefactor
   `(x / (m + 1)) ^ (∑ j, σ j) / ∏ j, Real.Gamma (σ j + 1)` times `normHyperBessel σ x`.
3. **Hyper-Bessel step coefficients** (`Hypergeometric.hyperBesselMu`): positivity and strict
   antitonicity for `m > 0` when `∀ j, -1 < σ j`, together with the exact factorial/product formula
   for `generalizedCoeff ![] (fun j ↦ σ j + 1) (-u) k`.
4. **Hyper-Bessel power series and derivatives** (`Hypergeometric.hyperBesselSeries`): series
   representation, global real analyticity, smoothness, and the order-raising derivative formula
   `(d/du) ₀F_m(; σ + 1; -u) = -hyperBesselMu σ 1 * ₀F_m(; σ + 2; -u)`.
5. **Low-order specializations**: `m = 0` reduction to `Real.exp (-x)` and `m = 1` reduction to
   `Real.besselJ ν x`.

## Main declarations

* `Hypergeometric.normHyperBessel`, `Hypergeometric.normHyperBessel_def`,
  `Hypergeometric.normHyperBessel_apply`, `Hypergeometric.normHyperBessel_zero`,
  `Hypergeometric.normHyperBessel_eq_tsum`, `Hypergeometric.hasSum_normHyperBessel`.
* `Hypergeometric.complexNormHyperBessel`, `Hypergeometric.complexNormHyperBessel_def`,
  `Hypergeometric.complexNormHyperBessel_apply`, `Hypergeometric.complexNormHyperBessel_ofReal`,
  `Hypergeometric.complexNormHyperBessel_eq_regularizedHGFun`,
  `Hypergeometric.hasSum_complexNormHyperBessel`,
  `Hypergeometric.analyticOnNhd_complexNormHyperBessel`,
  `Hypergeometric.analyticOnNhd_normHyperBessel`, `Hypergeometric.contDiff_normHyperBessel`,
  `Hypergeometric.continuous_normHyperBessel`.
* `Hypergeometric.hyperBessel`, `Hypergeometric.hyperBessel_def`,
  `Hypergeometric.hyperBessel_apply`, `Hypergeometric.hyperBessel_eq_mul_normHyperBessel`,
  `Hypergeometric.prod_gamma_mul_hyperBessel`.
* `Hypergeometric.hyperBesselMu`, `Hypergeometric.hyperBesselMu_def`,
  `Hypergeometric.hyperBesselMu_apply`, `Hypergeometric.hyperBesselMu_add_one`,
  `Hypergeometric.hyperBesselMu_pos`, `Hypergeometric.hyperBesselMu_antitoneOn`,
  `Hypergeometric.hyperBesselMu_strictAnti`, `Hypergeometric.prod_Icc_hyperBesselMu`,
  `Hypergeometric.generalizedCoeff_hyperBessel_eq`.
* `Hypergeometric.hyperBesselSeries`, `Hypergeometric.hyperBesselSeries_def`,
  `Hypergeometric.hyperBesselSeries_apply`, `Hypergeometric.hyperBesselSeries_zero`,
  `Hypergeometric.normHyperBessel_eq_hyperBesselSeries`,
  `Hypergeometric.analyticOnNhd_hyperBesselSeries`, `Hypergeometric.contDiff_hyperBesselSeries`,
  `Hypergeometric.continuous_hyperBesselSeries`, `Hypergeometric.hasSum_hyperBesselSeries`,
  `Hypergeometric.hasDerivAt_hyperBesselSeries`, `Hypergeometric.hasDerivAt_normHyperBessel`.
* `Hypergeometric.normHyperBessel_finZero`, `Hypergeometric.hyperBessel_finZero`,
  `Hypergeometric.rpow_mul_normHyperBessel_finOne`, `Hypergeometric.normHyperBessel_finOne`,
  `Hypergeometric.hyperBessel_finOne`.

## References

* R B Paris, *Asymptotics of some integrals involving modified Bessel and hyper-Bessel
  functions*, arXiv:2102.02663 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ContDiff Nat Topology

namespace Hypergeometric

/-! ### 1. Private Resonant and Hypergeometric Series Helpers -/

private lemma generalizedCoeff_empty_left_eq_zero_of_lt {K : Type*} [Field K] {m : ℕ}
    (b : Fin m → K) (z : K) {j₀ : Fin m} {N k : ℕ} (hb : b j₀ + (N : K) = 0)
    (hk : N < k) : generalizedCoeff ![] b z k = 0 := by
  have hzero : ∏ j : Fin m, (ascPochhammer K k).eval (b j) = 0 := by
    refine prod_eq_zero (mem_univ j₀) ?_
    rw [ascPochhammer_eval_eq_zero_iff]
    refine ⟨N, hk, ?_⟩
    linear_combination hb
  simp [generalizedCoeff_def, hzero]

private lemma complex_generalized_empty_left_of_not_nonResonant {m : ℕ} {b : Fin m → ℂ}
    (hb : ¬ NonResonantLower b) :
    ∃ N : ℕ, ∀ (z : ℂ) {k : ℕ}, N < k → generalizedCoeff ![] b z k = 0 := by
  rw [nonResonantLower_iff] at hb
  push Not at hb
  obtain ⟨j₀, N, hN⟩ := hb
  exact ⟨N, fun z {k} hk ↦ generalizedCoeff_empty_left_eq_zero_of_lt b z hN hk⟩

private lemma hasSum_complex_generalized_empty_left {m : ℕ} (b : Fin m → ℂ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ generalizedCoeff ![] b 1 k * z ^ k) (generalized ![] b z) := by
  by_cases hb : NonResonantLower b
  · rw [generalized_eq_gamma_prod_mul_regularizedHGFun ![] hb z]
    refine ((Complex.hasSum_regularizedHGFun (a := 0)
      (b := Multiset.ofList (List.ofFn b)) (by simp) z).mul_left
      (∏ j : Fin m, Complex.Gamma (b j))).congr_fun fun k ↦ ?_
    rw [← generalizedCoeff_eq_mul_pow ![] b z k,
      ← gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff ![] b z k hb]
    have hempty : Multiset.ofList (List.ofFn (![] : Fin 0 → ℂ)) = 0 := by simp
    rw [hempty]
    ring
  · obtain ⟨N, hN⟩ := complex_generalized_empty_left_of_not_nonResonant hb
    have hsum : (∑ k ∈ range (N + 1), generalizedCoeff ![] b 1 k * z ^ k) =
        generalized ![] b z := by
      rw [generalized_def, eq_comm]
      simp_rw [← generalizedCoeff_eq_mul_pow]
      exact tsum_eq_sum fun k hk ↦
        hN z (Nat.lt_of_not_ge fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle)))
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [← generalizedCoeff_eq_mul_pow,
      hN z (Nat.lt_of_not_ge fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle)))]

private lemma summable_complex_generalized_empty_left {m : ℕ} (b : Fin m → ℂ) (z : ℂ) :
    Summable (fun k : ℕ ↦ generalizedCoeff ![] b 1 k * z ^ k) :=
  (hasSum_complex_generalized_empty_left b z).summable

private lemma real_generalized_empty_left_ofReal {m : ℕ} (b : Fin m → ℝ) (u : ℝ) :
    ((generalized ![] b u : ℝ) : ℂ) = generalized ![] (fun j ↦ (b j : ℂ)) (u : ℂ) := by
  have hsum := hasSum_complex_generalized_empty_left (fun j : Fin m ↦ (b j : ℂ)) (u : ℂ)
  have hterm : (fun k : ℕ ↦ generalizedCoeff ![] (fun j : Fin m ↦ (b j : ℂ)) 1 k * (u : ℂ) ^ k) =
      fun k : ℕ ↦ ((generalizedCoeff ![] b u k : ℝ) : ℂ) := by
    ext k
    rw [← generalizedCoeff_eq_mul_pow]
    have hmap := map_generalizedCoeff Complex.ofRealHom ![] b u k
    simpa [Function.comp_def, Matrix.empty_eq] using hmap.symm
  rw [hterm] at hsum
  have him : (generalized ![] (fun j : Fin m ↦ (b j : ℂ)) (u : ℂ)).im = 0 := by
    refine (Complex.hasSum_im hsum).unique ?_
    simpa only [Complex.ofReal_im] using hasSum_zero
  have hre : HasSum (fun k : ℕ ↦ generalizedCoeff ![] b u k)
      (generalized ![] (fun j : Fin m ↦ (b j : ℂ)) (u : ℂ)).re := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hsum
  have hre_eq : generalized ![] b u =
      (generalized ![] (fun j : Fin m ↦ (b j : ℂ)) (u : ℂ)).re := by
    rw [generalized_def]
    exact hre.tsum_eq
  exact Complex.ext (by simp [hre_eq]) (by simp [him])

private lemma hasSum_real_generalized_empty_left {m : ℕ} (b : Fin m → ℝ) (u : ℝ) :
    HasSum (fun k : ℕ ↦ generalizedCoeff ![] b 1 k * u ^ k) (generalized ![] b u) := by
  have hsum := hasSum_complex_generalized_empty_left (fun j : Fin m ↦ (b j : ℂ)) (u : ℂ)
  have hterm : (fun k : ℕ ↦ generalizedCoeff ![] (fun j : Fin m ↦ (b j : ℂ)) 1 k * (u : ℂ) ^ k) =
      fun k : ℕ ↦ ((generalizedCoeff ![] b 1 k * u ^ k : ℝ) : ℂ) := by
    ext k
    have hmap := map_generalizedCoeff Complex.ofRealHom ![] b 1 k
    have hmap' : ((generalizedCoeff ![] b 1 k : ℝ) : ℂ) =
        generalizedCoeff ![] (fun j : Fin m ↦ (b j : ℂ)) 1 k := by
      simpa [Function.comp_def, Matrix.empty_eq] using hmap
    rw [← hmap']
    push_cast
    rfl
  rw [hterm, ← real_generalized_empty_left_ofReal b u] at hsum
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hsum

private lemma analyticOnNhd_complex_generalized_empty_left {m : ℕ} (b : Fin m → ℂ) :
    AnalyticOnNhd ℂ (generalized ![] b) univ := by
  by_cases hb : NonResonantLower b
  · have hfun : generalized ![] b = fun w : ℂ ↦
        (∏ j : Fin m, Complex.Gamma (b j)) *
          Complex.regularizedHGFun 0 (Multiset.ofList (List.ofFn b)) w := by
      ext w
      rw [generalized_eq_gamma_prod_mul_regularizedHGFun ![] hb w]
      have hempty : Multiset.ofList (List.ofFn (![] : Fin 0 → ℂ)) = 0 := by simp
      rw [hempty]
    rw [hfun]
    exact analyticOnNhd_const.mul Complex.analyticOnNhd_regularizedHGFun_zero
  · obtain ⟨N, hN⟩ := complex_generalized_empty_left_of_not_nonResonant hb
    have hfun : generalized ![] b = fun w : ℂ ↦
        ∑ k ∈ range (N + 1), generalizedCoeff ![] b 1 k * w ^ k := by
      ext w
      rw [generalized_def]
      simp_rw [← generalizedCoeff_eq_mul_pow]
      exact tsum_eq_sum fun k hk ↦
        hN w (Nat.lt_of_not_ge fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle)))
    rw [hfun]
    exact Finset.analyticOnNhd_fun_sum (range (N + 1)) fun k _ ↦
      analyticOnNhd_const.mul (analyticOnNhd_id.pow k)

private lemma complex_generalized_empty_left_hasDerivAt {m : ℕ} (b : Fin m → ℂ) (w : ℂ) :
    HasDerivAt (generalized ![] b)
      ((∏ j : Fin m, (b j)⁻¹) * generalized ![] (fun j ↦ b j + 1) w) w := by
  by_cases hb : NonResonantLower b
  · have hb_ne : ∀ j : Fin m, b j ≠ 0 := fun j h0 ↦
      (nonResonantLower_iff b).mp hb j 0 (by simp [h0])
    have hb1 : NonResonantLower (fun j : Fin m ↦ b j + 1) := by
      rw [nonResonantLower_iff]
      intro j k
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using
        (nonResonantLower_iff b).mp hb j (k + 1)
    let B : Multiset ℂ := Multiset.ofList (List.ofFn b)
    let B1 : Multiset ℂ := Multiset.ofList (List.ofFn fun j : Fin m ↦ b j + 1)
    have hB1 : B1 = B.map (· + 1) := by
      simp [B, B1, Multiset.map_coe, List.map_ofFn, Function.comp_def]
    have hderiv_reg :
        HasDerivAt (Complex.regularizedHGFun 0 B) (Complex.regularizedHGFun 0 B1 w) w := by
      have hd :=
        (Complex.analyticAt_regularizedHGFun_zero (b := B) w).differentiableAt.hasDerivAt
      have hsum_d := Complex.hasSum_deriv_regularizedHGFun (a := 0) (b := B) (by simp) w
      have hsum_B1 := Complex.hasSum_regularizedHGFun (a := 0) (b := B1) (by simp) w
      have hterm : (fun n : ℕ ↦
            ((n : ℂ) + 1) * Complex.regularizedHGFunCoeff 0 B (n + 1) * w ^ n) =
          fun n : ℕ ↦ Complex.regularizedHGFunCoeff 0 B1 n * w ^ n := by
        ext n
        rw [hB1, Complex.regularizedHGFunCoeff, Complex.regularizedHGFunCoeff]
        simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_map, Function.comp_def]
        have hfac : (((n + 1).factorial : ℕ) : ℂ) = ((n : ℂ) + 1) * (n.factorial : ℂ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
        have hcongr : B.map (fun x ↦ Complex.Gamma (x + ((n + 1 : ℕ) : ℂ))) =
            B.map (fun x ↦ Complex.Gamma (x + 1 + (n : ℂ))) := by
          refine Multiset.map_congr rfl fun x _ ↦ ?_
          congr 1; push_cast; ring
        rw [hfac, hcongr]
        have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        field_simp [hn1]
      rw [hterm] at hsum_d
      rw [hsum_d.unique hsum_B1] at hd
      exact hd
    have hfun : generalized ![] b = fun z : ℂ ↦
        (∏ j : Fin m, Complex.Gamma (b j)) * Complex.regularizedHGFun 0 B z := by
      ext z
      rw [generalized_eq_gamma_prod_mul_regularizedHGFun ![] hb z]
      have hempty : Multiset.ofList (List.ofFn (![] : Fin 0 → ℂ)) = 0 := by simp
      rw [hempty]
    have hgamma_prod : (∏ j : Fin m, Complex.Gamma (b j)) =
        (∏ j : Fin m, (b j)⁻¹) * (∏ j : Fin m, Complex.Gamma (b j + 1)) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [Complex.Gamma_add_one (b j) (hb_ne j)]
      field_simp [hb_ne j]
    have hrhs : (∏ j : Fin m, Complex.Gamma (b j)) * Complex.regularizedHGFun 0 B1 w =
        (∏ j : Fin m, (b j)⁻¹) * generalized ![] (fun j ↦ b j + 1) w := by
      rw [generalized_eq_gamma_prod_mul_regularizedHGFun ![] hb1 w]
      have hempty : Multiset.ofList (List.ofFn (![] : Fin 0 → ℂ)) = 0 := by simp
      rw [hempty, hgamma_prod]
      ring
    rw [hfun, ← hrhs]
    exact hderiv_reg.const_mul _
  · obtain ⟨j₀, N, hN⟩ := by
      rw [nonResonantLower_iff] at hb; push Not at hb; exact hb
    have hfun : generalized ![] b = fun z : ℂ ↦
        ∑ k ∈ range (N + 1), generalizedCoeff ![] b 1 k * z ^ k := by
      ext z
      rw [generalized_def]
      simp_rw [← generalizedCoeff_eq_mul_pow]
      exact tsum_eq_sum fun k hk ↦
        generalizedCoeff_empty_left_eq_zero_of_lt b z hN
          (Nat.lt_of_not_ge fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle)))
    rw [hfun]
    have hd : HasDerivAt (fun z : ℂ ↦ ∑ k ∈ range (N + 1), generalizedCoeff ![] b 1 k * z ^ k)
        (∑ k ∈ range (N + 1), generalizedCoeff ![] b 1 k * ((k : ℂ) * w ^ (k - 1))) w := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      exact (hasDerivAt_pow k w).const_mul _
    refine hd.congr_deriv ?_
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · have hj0 : b j₀ = 0 := by simpa using hN
      have hprod0 : (∏ j : Fin m, (b j)⁻¹) = 0 :=
        prod_eq_zero (mem_univ j₀) (by simp [hj0])
      simp [hprod0]
    · have hN1 : b j₀ + 1 + ((N - 1 : ℕ) : ℂ) = 0 := by
        rw [Nat.cast_sub hN_pos]; linear_combination hN
      have hsum_rhs : generalized ![] (fun j ↦ b j + 1) w =
          ∑ k ∈ range N, generalizedCoeff ![] (fun j ↦ b j + 1) 1 k * w ^ k := by
        rw [generalized_def]
        simp_rw [← generalizedCoeff_eq_mul_pow]
        exact tsum_eq_sum fun k hk ↦
          generalizedCoeff_empty_left_eq_zero_of_lt (fun j ↦ b j + 1) w hN1
            (by have : N ≤ k := Nat.le_of_not_lt (fun h ↦ hk (mem_range.mpr h)); omega)
      rw [hsum_rhs, mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.add_sub_cancel]
      have hcoeff : ((k : ℂ) + 1) * generalizedCoeff ![] b 1 (k + 1) =
          (∏ j : Fin m, (b j)⁻¹) * generalizedCoeff ![] (fun j ↦ b j + 1) 1 k := by
        rw [generalizedCoeff_def, generalizedCoeff_def]
        simp only [Matrix.empty_eq, Fin.prod_univ_zero, one_pow, one_mul]
        have hfac : (((k + 1).factorial : ℕ) : ℂ) = ((k : ℂ) + 1) * (k.factorial : ℂ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
        have hpoch : ∀ j : Fin m, (ascPochhammer ℂ (k + 1)).eval (b j) =
            b j * (ascPochhammer ℂ k).eval (b j + 1) := fun j ↦ by
          have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
          rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp
        simp_rw [hpoch, prod_mul_distrib, hfac]
        have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        rw [one_div, one_div, mul_inv, mul_inv, mul_inv,
          show ((k : ℂ) + 1) * (((k : ℂ) + 1)⁻¹ * (k.factorial : ℂ)⁻¹ *
            ((∏ x : Fin m, b x)⁻¹ * (∏ x : Fin m, (ascPochhammer ℂ k).eval (b x + 1))⁻¹)) =
            (((k : ℂ) + 1) * ((k : ℂ) + 1)⁻¹) * ((k.factorial : ℂ)⁻¹ *
              ((∏ x : Fin m, b x)⁻¹ * (∏ x : Fin m, (ascPochhammer ℂ k).eval (b x + 1))⁻¹)) by ring,
          mul_inv_cancel₀ hk1, one_mul, ← prod_inv_distrib]
        ring
      have hcast : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
      rw [hcast]
      calc generalizedCoeff ![] b 1 (k + 1) * (((k : ℂ) + 1) * w ^ k)
          = (((k : ℂ) + 1) * generalizedCoeff ![] b 1 (k + 1)) * w ^ k := by ring
        _ = (∏ j : Fin m, (b j)⁻¹) * (generalizedCoeff ![] (fun j ↦ b j + 1) 1 k * w ^ k) := by
            rw [hcoeff]; ring

/-! ### 2. Normalized and Unnormalized Hyper-Bessel Functions -/

/-- Non-resonance criterion for shifted real parameters `σ : Fin m → ℝ`. -/
theorem nonResonantLower_ofReal_of_forall {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, ∀ k : ℕ, σ j + 1 + (k : ℝ) ≠ 0) :
    NonResonantLower (fun j : Fin m ↦ (σ j : ℂ) + 1) := by
  rw [nonResonantLower_iff]
  intro j k h0
  apply hσ j k
  exact_mod_cast congrArg Complex.re h0

/-- Positivity beyond `-1` implies `NonResonantLower` for the shifted parameters `σ + 1`. -/
theorem nonResonantLower_ofReal_of_neg_one_lt {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) :
    NonResonantLower (fun j : Fin m ↦ (σ j : ℂ) + 1) :=
  nonResonantLower_ofReal_of_forall fun j k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith [hσ j]

/-- The real normalized hyper-Bessel function
`₀F_m(; σ + 1; -(x / (m + 1))^(m + 1))`. -/
def normHyperBessel {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) : ℝ :=
  generalized ![] (fun j : Fin m ↦ σ j + 1) (-((x / ((m : ℝ) + 1)) ^ (m + 1)))

/-- Definitional expansion of `Hypergeometric.normHyperBessel` as a function. -/
theorem normHyperBessel_def {m : ℕ} (σ : Fin m → ℝ) :
    normHyperBessel σ = fun x : ℝ ↦
      generalized ![] (fun j : Fin m ↦ σ j + 1) (-((x / ((m : ℝ) + 1)) ^ (m + 1))) := by rfl

/-- Pointwise evaluation of `Hypergeometric.normHyperBessel`. -/
@[simp] theorem normHyperBessel_apply {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) :
    normHyperBessel σ x =
      generalized ![] (fun j : Fin m ↦ σ j + 1) (-((x / ((m : ℝ) + 1)) ^ (m + 1))) := by rfl

/-- Origin value `normHyperBessel σ 0 = 1`. -/
theorem normHyperBessel_zero {m : ℕ} (σ : Fin m → ℝ) : normHyperBessel σ 0 = 1 := by
  rw [normHyperBessel_apply, zero_div, zero_pow (Nat.succ_ne_zero m), neg_zero, generalized_zero]

/-- Series expansion of `Hypergeometric.normHyperBessel` via `tsum`. -/
theorem normHyperBessel_eq_tsum {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) :
    normHyperBessel σ x =
      ∑' k : ℕ, generalizedCoeff ![] (fun j : Fin m ↦ σ j + 1)
        (-((x / ((m : ℝ) + 1)) ^ (m + 1))) k := by
  rw [normHyperBessel_apply, generalized_def]

/-- `HasSum` expansion of `Hypergeometric.normHyperBessel`. -/
theorem hasSum_normHyperBessel {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ generalizedCoeff ![] (fun j : Fin m ↦ σ j + 1)
      (-((x / ((m : ℝ) + 1)) ^ (m + 1))) k) (normHyperBessel σ x) := by
  rw [normHyperBessel_apply]
  refine (hasSum_real_generalized_empty_left (fun j : Fin m ↦ σ j + 1)
    (-((x / ((m : ℝ) + 1)) ^ (m + 1)))).congr_fun fun k ↦ ?_
  exact generalizedCoeff_eq_mul_pow ![] (fun j : Fin m ↦ σ j + 1) _ k

/-- The complex normalized hyper-Bessel function
`₀F_m(; σ + 1; -(z / (m + 1))^(m + 1))`. -/
def complexNormHyperBessel {m : ℕ} (σ : Fin m → ℂ) (z : ℂ) : ℂ :=
  generalized ![] (fun j : Fin m ↦ σ j + 1) (-((z / ((m : ℂ) + 1)) ^ (m + 1)))

/-- Definitional expansion of `Hypergeometric.complexNormHyperBessel` as a function. -/
theorem complexNormHyperBessel_def {m : ℕ} (σ : Fin m → ℂ) :
    complexNormHyperBessel σ = fun z : ℂ ↦
      generalized ![] (fun j : Fin m ↦ σ j + 1) (-((z / ((m : ℂ) + 1)) ^ (m + 1))) := by rfl

/-- Pointwise evaluation of `Hypergeometric.complexNormHyperBessel`. -/
@[simp] theorem complexNormHyperBessel_apply {m : ℕ} (σ : Fin m → ℂ) (z : ℂ) :
    complexNormHyperBessel σ z =
      generalized ![] (fun j : Fin m ↦ σ j + 1) (-((z / ((m : ℂ) + 1)) ^ (m + 1))) := by rfl

/-- Origin value `complexNormHyperBessel σ 0 = 1`. -/
theorem complexNormHyperBessel_zero {m : ℕ} (σ : Fin m → ℂ) :
    complexNormHyperBessel σ 0 = 1 := by
  rw [complexNormHyperBessel_apply, zero_div, zero_pow (Nat.succ_ne_zero m), neg_zero,
    generalized_zero]

/-- Real-complex compatibility for `Hypergeometric.complexNormHyperBessel`. -/
theorem complexNormHyperBessel_ofReal {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) :
    complexNormHyperBessel (fun j : Fin m ↦ (σ j : ℂ)) (x : ℂ) =
      (normHyperBessel σ x : ℂ) := by
  rw [complexNormHyperBessel_apply, normHyperBessel_apply,
    real_generalized_empty_left_ofReal (fun j : Fin m ↦ σ j + 1)
      (-((x / ((m : ℝ) + 1)) ^ (m + 1)))]
  congr 1
  · ext j; simp
  · push_cast; rfl

/-- Regularized hypergeometric representation of `complexNormHyperBessel` under
`NonResonantLower`. -/
theorem complexNormHyperBessel_eq_regularizedHGFun {m : ℕ} {σ : Fin m → ℂ}
    (hσ : NonResonantLower (fun j : Fin m ↦ σ j + 1)) (z : ℂ) :
    complexNormHyperBessel σ z =
      (∏ j : Fin m, Complex.Gamma (σ j + 1)) *
        Complex.regularizedHGFun 0
          (Multiset.ofList (List.ofFn fun j : Fin m ↦ σ j + 1))
          (-((z / ((m : ℂ) + 1)) ^ (m + 1))) := by
  rw [complexNormHyperBessel_apply,
    generalized_eq_gamma_prod_mul_regularizedHGFun ![] hσ _]
  have hempty : Multiset.ofList (List.ofFn (![] : Fin 0 → ℂ)) = 0 := by simp
  rw [hempty]

/-- `HasSum` expansion of `Hypergeometric.complexNormHyperBessel`. -/
theorem hasSum_complexNormHyperBessel {m : ℕ} (σ : Fin m → ℂ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ generalizedCoeff ![] (fun j : Fin m ↦ σ j + 1) 1 k *
      (-((z / ((m : ℂ) + 1)) ^ (m + 1))) ^ k) (complexNormHyperBessel σ z) :=
  hasSum_complex_generalized_empty_left (fun j : Fin m ↦ σ j + 1)
    (-((z / ((m : ℂ) + 1)) ^ (m + 1)))

/-- Global complex analyticity of `Hypergeometric.complexNormHyperBessel` on `ℂ`. -/
theorem analyticOnNhd_complexNormHyperBessel {m : ℕ} (σ : Fin m → ℂ) :
    AnalyticOnNhd ℂ (complexNormHyperBessel σ) univ := by
  rw [complexNormHyperBessel_def]
  have hq : AnalyticOnNhd ℂ (fun z : ℂ ↦ -((z / ((m : ℂ) + 1)) ^ (m + 1))) univ :=
    ((analyticOnNhd_id.div_const (c := ((m : ℂ) + 1))).fun_pow (m + 1)).fun_neg
  exact (analyticOnNhd_complex_generalized_empty_left (fun j : Fin m ↦ σ j + 1)).comp hq
    (mapsTo_univ _ _)

/-- Global real analyticity of `Hypergeometric.normHyperBessel` on `ℝ`. -/
theorem analyticOnNhd_normHyperBessel {m : ℕ} (σ : Fin m → ℝ) :
    AnalyticOnNhd ℝ (normHyperBessel σ) univ := by
  have heq : normHyperBessel σ = fun x : ℝ ↦
      (complexNormHyperBessel (fun j : Fin m ↦ (σ j : ℂ)) (x : ℂ)).re := by
    ext x
    rw [complexNormHyperBessel_ofReal, Complex.ofReal_re]
  rw [heq]
  intro x _
  have hC : AnalyticAt ℝ (complexNormHyperBessel (fun j : Fin m ↦ (σ j : ℂ))) (x : ℂ) :=
    (analyticOnNhd_complexNormHyperBessel _ (x : ℂ) trivial).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (hC.comp (Complex.ofRealCLM.analyticAt x))

/-- Global `C^∞` smoothness of `Hypergeometric.normHyperBessel` on `ℝ`. -/
@[fun_prop]
theorem contDiff_normHyperBessel {m : ℕ} (σ : Fin m → ℝ) : ContDiff ℝ ∞ (normHyperBessel σ) :=
  (analyticOnNhd_normHyperBessel σ).contDiff

/-- Global continuity of `Hypergeometric.normHyperBessel` on `ℝ`. -/
@[fun_prop]
theorem continuous_normHyperBessel {m : ℕ} (σ : Fin m → ℝ) : Continuous (normHyperBessel σ) :=
  (contDiff_normHyperBessel σ).continuous

/-- The unnormalized real hyper-Bessel function
`J_σ^{(m)}(x) = ((x / (m + 1))^(∑ j, σ j) / ∏ j, Γ(σ j + 1)) * normHyperBessel σ x`. -/
def hyperBessel {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) : ℝ :=
  ((x / ((m : ℝ) + 1)) ^ (∑ j : Fin m, σ j) / ∏ j : Fin m, Real.Gamma (σ j + 1)) *
    normHyperBessel σ x

/-- Definitional expansion of `Hypergeometric.hyperBessel` as a function. -/
theorem hyperBessel_def {m : ℕ} (σ : Fin m → ℝ) :
    hyperBessel σ = fun x : ℝ ↦
      ((x / ((m : ℝ) + 1)) ^ (∑ j : Fin m, σ j) / ∏ j : Fin m, Real.Gamma (σ j + 1)) *
        normHyperBessel σ x := by rfl

/-- Pointwise evaluation of `Hypergeometric.hyperBessel`. -/
@[simp] theorem hyperBessel_apply {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) :
    hyperBessel σ x =
      ((x / ((m : ℝ) + 1)) ^ (∑ j : Fin m, σ j) / ∏ j : Fin m, Real.Gamma (σ j + 1)) *
        normHyperBessel σ x := by rfl

/-- Factored form of `Hypergeometric.hyperBessel` in terms of `Hypergeometric.normHyperBessel`. -/
theorem hyperBessel_eq_mul_normHyperBessel {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) :
    hyperBessel σ x =
      (x / ((m : ℝ) + 1)) ^ (∑ j : Fin m, σ j) * normHyperBessel σ x /
        ∏ j : Fin m, Real.Gamma (σ j + 1) := by
  rw [hyperBessel_apply, div_mul_eq_mul_div]

/-- Clearing the Gamma product denominator in `Hypergeometric.hyperBessel` under
non-resonance. -/
theorem prod_gamma_mul_hyperBessel {m : ℕ} {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, ∀ k : ℕ, σ j + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    (∏ j : Fin m, Real.Gamma (σ j + 1)) * hyperBessel σ x =
      (x / ((m : ℝ) + 1)) ^ (∑ j : Fin m, σ j) * normHyperBessel σ x := by
  have hne : (∏ j : Fin m, Real.Gamma (σ j + 1)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j _ ↦ Real.Gamma_ne_zero fun k hk ↦ ?_
    exact hσ j k (by rw [hk]; ring)
  rw [hyperBessel_eq_mul_normHyperBessel, mul_div_cancel₀ _ hne]

/-! ### 3. Step Parameters `hyperBesselMu` and Series Coefficients -/

/-- The `k`-th inverse parameter product `μ_k(σ) = ∏ j, (σ j + k)⁻¹` governing the series
coefficients and derivatives of hyper-Bessel functions. -/
def hyperBesselMu {m : ℕ} (σ : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∏ j : Fin m, (σ j + (k : ℝ))⁻¹

/-- Definitional expansion of `Hypergeometric.hyperBesselMu` as a sequence. -/
theorem hyperBesselMu_def {m : ℕ} (σ : Fin m → ℝ) :
    hyperBesselMu σ = fun k : ℕ ↦ ∏ j : Fin m, (σ j + (k : ℝ))⁻¹ := by rfl

/-- Pointwise evaluation of `Hypergeometric.hyperBesselMu`. -/
@[simp] theorem hyperBesselMu_apply {m : ℕ} (σ : Fin m → ℝ) (k : ℕ) :
    hyperBesselMu σ k = ∏ j : Fin m, (σ j + (k : ℝ))⁻¹ := by rfl

/-- Shifting the parameter vector `σ` by `1` advances the index of `hyperBesselMu` by `1`. -/
theorem hyperBesselMu_add_one {m : ℕ} (σ : Fin m → ℝ) (k : ℕ) :
    hyperBesselMu (fun j : Fin m ↦ σ j + 1) k = hyperBesselMu σ (k + 1) := by
  simp only [hyperBesselMu_apply]
  refine prod_congr rfl fun j _ ↦ ?_
  congr 1
  push_cast
  ring

/-- Positivity of `hyperBesselMu σ k` for `1 ≤ k` when `∀ j, -1 < σ j`. -/
theorem hyperBesselMu_pos {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) {k : ℕ}
    (hk : 1 ≤ k) : 0 < hyperBesselMu σ k := by
  rw [hyperBesselMu_apply]
  refine prod_pos fun j _ ↦ inv_pos.mpr ?_
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith [hσ j]

/-- Antitonicity of `k ↦ hyperBesselMu σ k` on `{k : ℕ | 1 ≤ k}` when `∀ j, -1 < σ j`. -/
theorem hyperBesselMu_antitoneOn {m : ℕ} {σ : Fin m → ℝ} (hσ : ∀ j : Fin m, -1 < σ j) :
    AntitoneOn (hyperBesselMu σ) (Ici 1) := by
  intro a ha b hb hab
  rw [hyperBesselMu_apply, hyperBesselMu_apply]
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · have hb' : (1 : ℝ) ≤ b := by exact_mod_cast mem_Ici.mp hb
    exact (inv_pos.mpr (by linarith [hσ j])).le
  · have ha' : (1 : ℝ) ≤ a := by exact_mod_cast mem_Ici.mp ha
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact inv_anti₀ (by linarith [hσ j]) (by linarith)

/-- Strict antitonicity of `k ↦ hyperBesselMu σ k` on `{k : ℕ | 1 ≤ k}` for `0 < m` and
`∀ j, -1 < σ j`. -/
theorem hyperBesselMu_strictAnti {m : ℕ} (hm : 0 < m) {σ : Fin m → ℝ}
    (hσ : ∀ j : Fin m, -1 < σ j) : StrictAntiOn (hyperBesselMu σ) (Ici 1) := by
  intro a ha b hb hab
  rw [hyperBesselMu_apply, hyperBesselMu_apply]
  refine Finset.prod_lt_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_) ⟨⟨0, hm⟩, mem_univ _, ?_⟩
  · have hb' : (1 : ℝ) ≤ b := by exact_mod_cast mem_Ici.mp hb
    exact inv_pos.mpr (by linarith [hσ j])
  · have ha' : (1 : ℝ) ≤ a := by exact_mod_cast mem_Ici.mp ha
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    exact (inv_strictAnti₀ (by linarith [hσ j]) (by linarith)).le
  · have ha' : (1 : ℝ) ≤ a := by exact_mod_cast mem_Ici.mp ha
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    exact inv_strictAnti₀ (by linarith [hσ ⟨0, hm⟩]) (by linarith)

/-- Finite product `∏ i ∈ Icc 1 k, hyperBesselMu σ i` as the inverse rising Pochhammer product. -/
theorem prod_Icc_hyperBesselMu {m : ℕ} (σ : Fin m → ℝ) (k : ℕ) :
    (∏ i ∈ Icc 1 k, hyperBesselMu σ i) =
      (∏ j : Fin m, (ascPochhammer ℝ k).eval (σ j + 1))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 k), ih, hyperBesselMu_apply]
    have hsucc : (∏ j : Fin m, (ascPochhammer ℝ (k + 1)).eval (σ j + 1)) =
        (∏ j : Fin m, (ascPochhammer ℝ k).eval (σ j + 1)) *
          ∏ j : Fin m, (σ j + ((k + 1 : ℕ) : ℝ)) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [ascPochhammer_succ_eval]
      congr 1
      push_cast
      ring
    rw [hsucc, mul_inv, prod_inv_distrib]

/-- Exact formula for `generalizedCoeff ![] (fun j ↦ σ j + 1) (-u) k` in terms of
`hyperBesselMu`. -/
theorem generalizedCoeff_hyperBessel_eq {m : ℕ} (σ : Fin m → ℝ) (u : ℝ) (k : ℕ) :
    generalizedCoeff ![] (fun j : Fin m ↦ σ j + 1) (-u) k =
      (-1 : ℝ) ^ k * (∏ i ∈ Icc 1 k, hyperBesselMu σ i) * u ^ k / (k ! : ℝ) := by
  rw [generalizedCoeff_def, prod_Icc_hyperBesselMu]
  simp only [Matrix.empty_eq, Fin.prod_univ_zero, one_mul]
  rw [neg_eq_neg_one_mul u, mul_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

/-! ### 4. The Power Series `hyperBesselSeries` and Its Derivative -/

/-- The auxiliary power series `u ↦ ₀F_m(; σ + 1; -u)` underlying normalized hyper-Bessel
functions. -/
def hyperBesselSeries {m : ℕ} (σ : Fin m → ℝ) (u : ℝ) : ℝ :=
  generalized ![] (fun j : Fin m ↦ σ j + 1) (-u)

/-- Definitional expansion of `Hypergeometric.hyperBesselSeries` as a function. -/
theorem hyperBesselSeries_def {m : ℕ} (σ : Fin m → ℝ) :
    hyperBesselSeries σ = fun u : ℝ ↦ generalized ![] (fun j : Fin m ↦ σ j + 1) (-u) := by rfl

/-- Pointwise evaluation of `Hypergeometric.hyperBesselSeries`. -/
@[simp] theorem hyperBesselSeries_apply {m : ℕ} (σ : Fin m → ℝ) (u : ℝ) :
    hyperBesselSeries σ u = generalized ![] (fun j : Fin m ↦ σ j + 1) (-u) := by rfl

/-- Origin value `hyperBesselSeries σ 0 = 1`. -/
theorem hyperBesselSeries_zero {m : ℕ} (σ : Fin m → ℝ) : hyperBesselSeries σ 0 = 1 := by
  rw [hyperBesselSeries_apply, neg_zero, generalized_zero]

/-- Expression of `normHyperBessel` in terms of `hyperBesselSeries`. -/
theorem normHyperBessel_eq_hyperBesselSeries {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) :
    normHyperBessel σ x = hyperBesselSeries σ ((x / ((m : ℝ) + 1)) ^ (m + 1)) := by
  rw [normHyperBessel_apply, hyperBesselSeries_apply]

/-- Global real analyticity of `Hypergeometric.hyperBesselSeries` on `ℝ`. -/
theorem analyticOnNhd_hyperBesselSeries {m : ℕ} (σ : Fin m → ℝ) :
    AnalyticOnNhd ℝ (hyperBesselSeries σ) univ := by
  have heq : hyperBesselSeries σ = fun u : ℝ ↦
      (generalized ![] (fun j : Fin m ↦ (σ j : ℂ) + 1) (-(u : ℂ))).re := by
    ext u
    have hreal := real_generalized_empty_left_ofReal (fun j : Fin m ↦ σ j + 1) (-u)
    have hre := congrArg Complex.re hreal
    simpa [hyperBesselSeries_apply] using hre
  rw [heq]
  intro u _
  have hC : AnalyticAt ℝ
      (fun z : ℂ ↦ generalized ![] (fun j : Fin m ↦ (σ j : ℂ) + 1) (-z)) (u : ℂ) :=
    (((analyticOnNhd_complex_generalized_empty_left _).comp
      (analyticOnNhd_id (s := univ)).fun_neg (mapsTo_univ _ univ))
        (u : ℂ) trivial).restrictScalars
  exact (Complex.reCLM.analyticAt _).fun_comp (hC.fun_comp (Complex.ofRealCLM.analyticAt u))

/-- Global `C^∞` smoothness of `Hypergeometric.hyperBesselSeries` on `ℝ`. -/
@[fun_prop]
theorem contDiff_hyperBesselSeries {m : ℕ} (σ : Fin m → ℝ) :
    ContDiff ℝ ∞ (hyperBesselSeries σ) :=
  (analyticOnNhd_hyperBesselSeries σ).contDiff

/-- Global continuity of `Hypergeometric.hyperBesselSeries` on `ℝ`. -/
@[fun_prop]
theorem continuous_hyperBesselSeries {m : ℕ} (σ : Fin m → ℝ) :
    Continuous (hyperBesselSeries σ) :=
  (contDiff_hyperBesselSeries σ).continuous

/-- `HasSum` expansion of `Hypergeometric.hyperBesselSeries` in terms of `hyperBesselMu`. -/
theorem hasSum_hyperBesselSeries {m : ℕ} (σ : Fin m → ℝ) (u : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (∏ i ∈ Icc 1 k, hyperBesselMu σ i) * u ^ k / (k ! : ℝ))
      (hyperBesselSeries σ u) := by
  rw [hyperBesselSeries_apply]
  refine (hasSum_real_generalized_empty_left (fun j : Fin m ↦ σ j + 1) (-u)).congr_fun
    fun k ↦ ?_
  rw [← generalizedCoeff_eq_mul_pow, generalizedCoeff_hyperBessel_eq]

/-- Differentiation identity `(d/du) ₀F_m(; σ + 1; -u) = -μ_1(σ) · ₀F_m(; σ + 2; -u)`. -/
theorem hasDerivAt_hyperBesselSeries {m : ℕ} (σ : Fin m → ℝ) (u : ℝ) :
    HasDerivAt (hyperBesselSeries σ)
      (-hyperBesselMu σ 1 * hyperBesselSeries (fun j : Fin m ↦ σ j + 1) u) u := by
  let fC : ℂ → ℂ := generalized ![] (fun j : Fin m ↦ (σ j : ℂ) + 1)
  have heq : hyperBesselSeries σ = fun t : ℝ ↦ (fC (-(t : ℂ))).re := by
    ext t
    have hreal := real_generalized_empty_left_ofReal (fun j : Fin m ↦ σ j + 1) (-t)
    have hre := congrArg Complex.re hreal
    simpa [fC, hyperBesselSeries_apply] using hre
  have hC : HasDerivAt fC
      ((∏ j : Fin m, ((σ j : ℂ) + 1)⁻¹) *
        generalized ![] (fun j : Fin m ↦ ((σ j : ℂ) + 1) + 1) (-(u : ℂ)))
      (-(u : ℂ)) :=
    complex_generalized_empty_left_hasDerivAt (fun j : Fin m ↦ (σ j : ℂ) + 1) (-(u : ℂ))
  have hC_neg : HasDerivAt (fun w : ℂ ↦ fC (-w))
      (-((∏ j : Fin m, ((σ j : ℂ) + 1)⁻¹) *
        generalized ![] (fun j : Fin m ↦ ((σ j : ℂ) + 1) + 1) (-(u : ℂ))))
      (u : ℂ) := by
    have hcomp := hC.comp (u : ℂ) (hasDerivAt_neg (u : ℂ))
    refine hcomp.congr_deriv ?_
    ring
  have hre_deriv := hC_neg.real_of_complex
  rw [← heq] at hre_deriv
  refine hre_deriv.congr_deriv ?_
  have hreal2 := real_generalized_empty_left_ofReal (fun j : Fin m ↦ σ j + 1 + 1) (-u)
  have hcast_b : (fun j : Fin m ↦ ((σ j : ℂ) + 1) + 1) =
      fun j : Fin m ↦ ((σ j + 1 + 1 : ℝ) : ℂ) := by
    ext j; push_cast; ring
  have hmu_cast : (∏ j : Fin m, ((σ j : ℂ) + 1)⁻¹) = ((hyperBesselMu σ 1 : ℝ) : ℂ) := by
    rw [hyperBesselMu_apply]; push_cast; rfl
  rw [hcast_b, show (-(u : ℂ)) = ((-u : ℝ) : ℂ) by push_cast; rfl, ← hreal2, hmu_cast]
  have hprod : -(((hyperBesselMu σ 1 : ℝ) : ℂ) *
      ((generalized ![] (fun j : Fin m ↦ σ j + 1 + 1) (-u) : ℝ) : ℂ)) =
      ((-hyperBesselMu σ 1 * generalized ![] (fun j : Fin m ↦ σ j + 1 + 1) (-u) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hprod, Complex.ofReal_re, hyperBesselSeries_apply]

/-- Derivative of `Hypergeometric.normHyperBessel` on `ℝ`. -/
theorem hasDerivAt_normHyperBessel {m : ℕ} (σ : Fin m → ℝ) (x : ℝ) :
    HasDerivAt (normHyperBessel σ)
      (-((x / ((m : ℝ) + 1)) ^ m) * hyperBesselMu σ 1 *
        normHyperBessel (fun j : Fin m ↦ σ j + 1) x) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ (t / ((m : ℝ) + 1)) ^ (m + 1))
      ((x / ((m : ℝ) + 1)) ^ m) x := by
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hpow := (((hasDerivAt_id' x).div_const ((m : ℝ) + 1)).pow (m + 1))
    refine hpow.congr_deriv ?_
    push_cast
    field_simp [hm1]
  have hcomp := (hasDerivAt_hyperBesselSeries σ ((x / ((m : ℝ) + 1)) ^ (m + 1))).comp x harg
  refine hcomp.congr_deriv ?_
  rw [← normHyperBessel_eq_hyperBesselSeries]
  ring

/-! ### 5. Order-`0` Exponential and Order-`1` Classical Bessel Reductions -/

/-- Order-`0` normalized hyper-Bessel function reduces to `Real.exp (-x)`. -/
theorem normHyperBessel_finZero (σ : Fin 0 → ℝ) (x : ℝ) :
    normHyperBessel σ x = Real.exp (-x) := by
  have hsum := hasSum_normHyperBessel σ x
  simp only [Nat.cast_zero, zero_add, div_one, pow_one] at hsum
  have hterm : (fun k : ℕ ↦ generalizedCoeff ![] (fun j : Fin 0 ↦ σ j + 1) (-x) k) =
      fun k : ℕ ↦ (-x) ^ k / (k ! : ℝ) := by
    ext k
    simp [generalizedCoeff_def]
  rw [hterm] at hsum
  rw [Real.exp_eq_exp_ℝ]
  exact hsum.unique (NormedSpace.expSeries_div_hasSum_exp (-x))

/-- Order-`0` unnormalized hyper-Bessel function reduces to `Real.exp (-x)`. -/
theorem hyperBessel_finZero (σ : Fin 0 → ℝ) (x : ℝ) : hyperBessel σ x = Real.exp (-x) := by
  rw [hyperBessel_apply, Fin.sum_univ_zero, Fin.prod_univ_zero, Real.rpow_zero, div_one,
    one_mul, normHyperBessel_finZero]

/-- Order-`1` normalized hyper-Bessel identity `(x / 2) ^ ν * normHyperBessel ![ν] x =
Γ(1 + ν) * J_ν(x)` under non-resonance `∀ k : ℕ, ν + 1 + k ≠ 0`. -/
theorem rpow_mul_normHyperBessel_finOne {ν : ℝ} (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    (x / 2) ^ ν * normHyperBessel ![ν] x = Real.Gamma (1 + ν) * Real.besselJ ν x := by
  have hnr : NonResonantLower (fun j : Fin 1 ↦ (![(ν : ℂ)] j + 1)) := by
    rw [nonResonantLower_iff]
    intro j k h0
    fin_cases j
    exact hν k (by exact_mod_cast congrArg Complex.re h0)
  have hC := complexNormHyperBessel_eq_regularizedHGFun hnr (x : ℂ)
  have hmult : Multiset.ofList (List.ofFn fun j : Fin 1 ↦ ![(ν : ℂ)] j + 1) =
      {((ν + 1 : ℝ) : ℂ)} := by
    simp
  have hgam : (∏ j : Fin 1, Complex.Gamma (![(ν : ℂ)] j + 1)) =
      ((Real.Gamma (ν + 1) : ℝ) : ℂ) := by
    rw [Fin.prod_univ_one]
    simp [← Complex.Gamma_ofReal]
  have harg : -(((x : ℂ) / ((1 : ℕ) + 1 : ℂ)) ^ (1 + 1)) = ((-((x / 2) ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  have hre : normHyperBessel ![ν] x =
      Real.Gamma (ν + 1) *
        (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-((x / 2) ^ 2) : ℝ)).re := by
    have hof : (fun j : Fin 1 ↦ (![ν] j : ℂ)) = ![(ν : ℂ)] := by
      ext j; fin_cases j; rfl
    have hreal := complexNormHyperBessel_ofReal ![ν] x
    rw [hof, hC, hmult, hgam, harg] at hreal
    have hcongr := congrArg Complex.re hreal
    have him := Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 1) (-((x / 2) ^ 2))
    rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hcongr
    exact hcongr.symm
  rw [hre, Real.besselJ_eq_rpow_mul, add_comm 1 ν]
  ring

/-- Order-`1` normalized hyper-Bessel reduction to `Real.besselJ ν x` for `0 < x` and
`∀ k : ℕ, ν + 1 + k ≠ 0`. -/
theorem normHyperBessel_finOne {ν : ℝ} (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0) {x : ℝ}
    (hx : 0 < x) :
    normHyperBessel ![ν] x = (Real.Gamma (1 + ν) / (x / 2) ^ ν) * Real.besselJ ν x := by
  have hpos : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (by positivity) ν
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', mul_comm, rpow_mul_normHyperBessel_finOne hν x]

/-- Order-`1` unnormalized hyper-Bessel function reduces to `Real.besselJ ν x` under
non-resonance `∀ k : ℕ, ν + 1 + k ≠ 0`. -/
theorem hyperBessel_finOne {ν : ℝ} (hν : ∀ k : ℕ, ν + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    hyperBessel ![ν] x = Real.besselJ ν x := by
  have hgam_ne : Real.Gamma (ν + 1) ≠ 0 :=
    Real.Gamma_ne_zero fun k hk ↦ hν k (by rw [hk]; ring)
  rw [hyperBessel_eq_mul_normHyperBessel, Fin.sum_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Nat.cast_one, one_add_one_eq_two]
  rw [rpow_mul_normHyperBessel_finOne hν x, add_comm 1 ν, mul_div_cancel_left₀ _ hgam_ne]

end Hypergeometric
