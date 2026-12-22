/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.Bohr.SchwarzPick
public import Mathlib.MeasureTheory.Integral.CircleAverage

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Radial Parseval, Carlson–PVW Refined Bohr Inequalities, and Derivative Domination

Reusable coefficient, Parseval, Bohr-radius, quasi-subordination, and derivative-domination
inequalities for holomorphic functions on `Metric.ball (0 : ℂ) 1`:
1. Taylor-coefficient algebra (concentric summability, derivatives, monomials, Cauchy products).
2. Radial $L^2$ Parseval (`Real.circleAverage` and `[0, 2π]` forms) and Hardy $H^2$ bound.
3. Carlson / Ponnusamy–Vijayakumar–Wirths / Liu–Liu–Ponnusamy refined Bohr inequalities with
   exact sharpness on `Complex.blaschkeInvol a`, plus the classical Bohr $1/3$ inequality.
4. Kayumov–Ponnusamy–Shakirov weighted Parseval derivative domination and Cauchy–Schwarz bounds.
5. `Complex.IsQuasiSubordinate`, removable-singularity factorization `F = ψ * G`, `ρ ≤ 1 / 3`
   majorization, and the Liu–Ponnusamy–Wang derivative Bohr bound with its integrated form.

## Main declarations

- **Taylor algebra**: `Complex.summable_norm_taylorCoeffZero_mul_pow_of_nonneg`,
  `Complex.taylorCoeffZero_deriv`, `Complex.taylorCoeffZero_pow`, `Complex.taylorCoeffZero_mul`.
- **Radial Parseval & Hardy $H^2$**: `Complex.hasSum_norm_taylorCoeffZero_sq_mul_pow_circleAverage`,
  `Complex.hasSum_norm_taylorCoeffZero_sq_mul_pow`,
  `Complex.tsum_norm_taylorCoeffZero_sq_mul_pow_le_of_norm_le`,
  `Complex.tsum_norm_taylorCoeffZero_sq_le_one`.
- **Carlson / PVW / LLP & Bohr $1/3$**:
  `Complex.norm_taylorCoeffZero_two_mul_add_one_add_sum_sq_le_one`,
  `Complex.norm_taylorCoeffZero_two_mul_add_sum_sq_le_one`, `Complex.refined_bohr_tail_le`,
  `Complex.refined_bohr_tail_one_blaschkeInvol_eq`, `Complex.refined_bohr_inequality_le_one`,
  `Complex.bohr_inequality_one_third`, `Complex.IsBoundedHolomorphicOn.bohr_inequality_one_third`.
- **Derivative domination & quasi-subordination**:
  `Complex.tsum_nat_mul_norm_taylorCoeffZero_sq_mul_pow_le_of_norm_deriv_le`,
  `Complex.tsum_norm_taylorCoeffZero_sq_mul_pow_le_of_norm_deriv_le`,
  `Complex.tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le`, `Complex.IsQuasiSubordinate`,
  `Complex.exists_holomorphic_mul_eqOn_of_norm_le`,
  `Complex.tsum_nat_mul_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le_mul_norm`,
  `Complex.tsum_norm_taylorCoeffZero_succ_succ_mul_pow_le_of_norm_deriv_le_mul_norm`.

## References

* Raju Biswas, Rajib Mandal, *The Bohr's Phenomenon for the class of K-quasiconformal harmonic
  mappings*, arXiv:2411.03352 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Nat NNReal

/-! ### 1. Taylor-coefficient product, polynomial, and derivative algebra -/

section TaylorAlgebra

/-- Absolute summability of the Taylor series of a holomorphic function on `Metric.ball (0 : ℂ) 1`
at any radius `0 ≤ r < 1`. -/
theorem summable_norm_taylorCoeffZero_mul_pow_of_nonneg {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * r ^ n) := by
  let r' : ℝ≥0 := ⟨r, hr0⟩
  have hr'_lt : (r' : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero f)).radius :=
    lt_of_lt_of_le (by exact_mod_cast hr1) (hasFPowerSeriesOnBall_taylorCoeffZero hf).r_le
  exact ((FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero f)).summable_norm_mul_pow
    hr'_lt).congr fun _ ↦ by rw [FormalMultilinearSeries.ofScalars_norm]; rfl

/-- The `n`-th Taylor coefficient of `deriv f` at `0` equals `(n + 1) * taylorCoeffZero f (n + 1)`.
-/
theorem taylorCoeffZero_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (deriv f) n = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ]
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hfact : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp [hn1, hfact]

/-- Taylor coefficients of a monomial `z ↦ z ^ k` at the origin. -/
theorem taylorCoeffZero_pow (k n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ z ^ k) n = if n = k then 1 else 0 :=
  taylorCoeffZero_eq_of_hasSum_on_ball (a := fun m ↦ if m = k then (1 : ℂ) else 0)
    (fun z _ ↦ (hasSum_ite_eq k (z ^ k)).congr_fun fun m ↦ by by_cases h : m = k <;> simp [h]) n

/-- Finite-sum additivity of `Complex.taylorCoeffZero` on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffZero_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ s, DifferentiableOn ℂ (F i) (ball (0 : ℂ) 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ ∑ i ∈ s, F i z) n = ∑ i ∈ s, taylorCoeffZero (F i) n :=
  taylorCoeffZero_eq_of_hasSum_on_ball (a := fun m ↦ ∑ i ∈ s, taylorCoeffZero (F i) m)
    (fun _ hz ↦ (hasSum_sum fun i hi ↦ hasSum_taylorCoeffZero_mul_pow (hF i hi) hz).congr_fun
      fun _ ↦ Finset.sum_mul _ _ _) n

/-- Cauchy-product formula for the Taylor coefficients of `f * g` on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffZero_mul {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (n : ℕ) :
    taylorCoeffZero (f * g) n =
      ∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k * taylorCoeffZero g (n - k) := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball
    (a := fun m ↦ ∑ k ∈ Finset.range (m + 1), taylorCoeffZero f k * taylorCoeffZero g (m - k))
    (fun z hz ↦ ?_) n
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hf_abs : Summable (fun m : ℕ ↦ ‖taylorCoeffZero f m * z ^ m‖) := by
    simpa [norm_mul, norm_pow] using
      summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf (norm_nonneg z) hz_lt
  have hg_abs : Summable (fun m : ℕ ↦ ‖taylorCoeffZero g m * z ^ m‖) := by
    simpa [norm_mul, norm_pow] using
      summable_norm_taylorCoeffZero_mul_pow_of_nonneg hg (norm_nonneg z) hz_lt
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_abs hg_abs
  rw [(hasSum_taylorCoeffZero_mul_pow hf hz).tsum_eq,
    (hasSum_taylorCoeffZero_mul_pow hg hz).tsum_eq] at hprod
  refine hprod.congr_fun fun m ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpow : z ^ k * z ^ (m - k) = z ^ m := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    linear_combination -taylorCoeffZero f k * taylorCoeffZero g (m - k) * hpow

/-- Multiplication by `z` kills the constant Taylor coefficient at `0`. -/
theorem taylorCoeffZero_id_mul_zero (f : ℂ → ℂ) : taylorCoeffZero (fun z : ℂ ↦ z * f z) 0 = 0 := by
  simp

/-- Shifting Taylor coefficients under multiplication by `z` on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffZero_id_mul_succ {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ z * f z) (n + 1) = taylorCoeffZero f n := by
  rw [show (fun z : ℂ ↦ z * f z) = (fun z : ℂ ↦ z ^ 1) * f from funext fun _ ↦ by simp,
    taylorCoeffZero_mul (show DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 1) (ball (0 : ℂ) 1) from
      differentiableOn_id.fun_pow 1) hf, Finset.sum_eq_single 1]
  · rw [taylorCoeffZero_pow, ite_eq_left rfl, one_mul, Nat.add_sub_cancel]
  · intro k _ hk1; rw [taylorCoeffZero_pow, ite_eq_right hk1, zero_mul]
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

end TaylorAlgebra

/-! ### 2. Radial $L^2$ Parseval identity and Hardy $H^2$ coefficient bound -/

section RadialParseval

private lemma intervalIntegral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (((k : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp [Complex.real_smul]
  · set c : ℂ := ((k : ℤ) : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (((k : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))) θ := fun θ _ ↦
      ((((by simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c :
        HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ).cexp).div_const c).congr_deriv
        (by rw [mul_div_cancel_right₀ _ hc]; congr 1; dsimp only [c]; ring))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (((k : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))).intervalIntegrable 0 _),
      show c * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        dsimp only [c]; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]; simp

private lemma circleAverage_norm_sq_partialSum (a : ℕ → ℂ) (r : ℝ) (N : ℕ) :
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ n ∈ Finset.range N, a n * circleMap 0 r θ ^ n‖ ^ 2 =
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * r ^ (2 * n) := by
  let S : ℝ → ℂ := fun θ ↦ ∑ n ∈ Finset.range N, a n * circleMap 0 r θ ^ n
  have hS_cont : Continuous S := by dsimp only [S]; fun_prop
  have hint_re : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S θ‖ ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), S θ * conj (S θ)).re := by
    simp_rw [show ∀ θ : ℝ, ‖S θ‖ ^ 2 = (S θ * conj (S θ)).re from fun θ ↦ by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]]
    exact Complex.reCLM.intervalIntegral_comp_comm
      ((hS_cont.mul (continuous_conj.comp hS_cont)).intervalIntegrable _ _)
  have hexpand : ∀ θ : ℝ, S θ * conj (S θ) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (a n * conj (a m) * (r : ℂ) ^ (n + m)) *
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := fun θ ↦ by
    dsimp only [S]; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcm : circleMap 0 r θ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      have hconj_cm : conj (circleMap 0 r θ) = (r : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
        rw [hcm, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          Complex.conj_I, mul_neg]
      rw [map_mul, map_pow, hconj_cm, hcm, mul_pow, mul_pow, ← Complex.exp_natCast_mul,
        ← Complex.exp_natCast_mul]
      have hexp : Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) *
          Complex.exp ((m : ℂ) * -((θ : ℂ) * Complex.I)) =
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp, pow_add]; ring
  have hint_expand :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), S θ * conj (S θ) =
        ∑ n ∈ Finset.range N, (a n * conj (a n) * (r : ℂ) ^ (2 * n)) * ((2 * Real.pi : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _, Finset.sum_eq_single n]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_I]; simp [two_mul]
    · intro m _ hmn
      rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_I,
        ite_eq_right (sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hmn.symm)), mul_zero]
    · intro hmem; exact absurd hn hmem
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S θ‖ ^ 2 = _
  rw [hint_re, hint_expand, Complex.re_sum,
    Finset.sum_congr rfl (g := fun n ↦ (2 * Real.pi) * (‖a n‖ ^ 2 * r ^ (2 * n))) fun n _ ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, Complex.ofReal_re]; ring,
    ← Finset.mul_sum, inv_mul_cancel_left₀ h2pi_ne]

/-- **Radial $L^2$ Parseval identity** in `Real.circleAverage` form on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_norm_taylorCoeffZero_sq_mul_pow_circleAverage {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n))
      (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r) := by
  let a : ℕ → ℂ := taylorCoeffZero f
  let F : ℕ → ℝ → ℝ := fun N θ ↦ ‖∑ n ∈ Finset.range N, a n * circleMap 0 r θ ^ n‖ ^ 2
  have hsum_abs := summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf hr0 hr1
  set M : ℝ := ∑' n : ℕ, ‖a n‖ * r ^ n
  have hcm_norm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
    rw [norm_circleMap_zero, abs_of_nonneg hr0]
  have hcm_mem : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, hcm_norm]; exact hr1
  have htend : Tendsto (fun N : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F N θ) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 r θ)‖ ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ 2)
      (Eventually.of_forall fun N ↦
        (by dsimp only [F]; fun_prop : Continuous (F N)).aestronglyMeasurable)
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun θ _ ↦ ?_) intervalIntegrable_const
      (Eventually.of_forall fun θ _ ↦
        ((hasSum_taylorCoeffZero_mul_pow hf (hcm_mem θ)).tendsto_sum_nat.norm).pow 2)
    dsimp only [F]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans <|
      (Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, norm_pow, hcm_norm]).trans_le <|
        hsum_abs.sum_le_tsum (Finset.range N) fun _ _ ↦
          mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)) 2
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _),
    Real.circleAverage_def, smul_eq_mul]
  exact (htend.const_mul (2 * Real.pi)⁻¹).congr (circleAverage_norm_sq_partialSum a r)

/-- **Radial $L^2$ Parseval identity** in explicit `[0, 2π]` integral form. -/
theorem hasSum_norm_taylorCoeffZero_sq_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n))
      ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) := by
  have h := hasSum_norm_taylorCoeffZero_sq_mul_pow_circleAverage hf hr0 hr1
  rw [Real.circleAverage_def, smul_eq_mul] at h
  convert h using 2
  exact intervalIntegral.integral_congr fun θ _ ↦ by simp [circleMap, mul_comm Complex.I (θ : ℂ)]

/-- `tsum` form of the radial $L^2$ Parseval identity. -/
theorem tsum_norm_taylorCoeffZero_sq_mul_pow_eq_circleAverage {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n) =
      Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r :=
  (hasSum_norm_taylorCoeffZero_sq_mul_pow_circleAverage hf hr0 hr1).tsum_eq

/-- Summability of the radial $L^2$ Parseval series on `0 ≤ r < 1`. -/
theorem summable_norm_taylorCoeffZero_sq_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)) :=
  (hasSum_norm_taylorCoeffZero_sq_mul_pow_circleAverage hf hr0 hr1).summable

/-- Radial $L^2$ Parseval comparison under `‖f z‖ ≤ k * ‖g z‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem tsum_norm_taylorCoeffZero_sq_mul_pow_le_of_norm_le {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {k : ℝ} (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ k * ‖g z‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n) ≤
      k ^ 2 * ∑' n : ℕ, ‖taylorCoeffZero g n‖ ^ 2 * r ^ (2 * n) := by
  rw [tsum_norm_taylorCoeffZero_sq_mul_pow_eq_circleAverage hf hr0 hr1,
    tsum_norm_taylorCoeffZero_sq_mul_pow_eq_circleAverage hg hr0 hr1,
    Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
  have hcm_mem : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr1
  have hcf : Continuous (fun θ : ℝ ↦ ‖f (circleMap 0 r θ)‖ ^ 2) :=
    ((hf.continuousOn.comp_continuous (continuous_circleMap 0 r) hcm_mem).norm).pow 2
  have hcg : Continuous (fun θ : ℝ ↦ k ^ 2 * ‖g (circleMap 0 r θ)‖ ^ 2) := continuous_const.mul
    (((hg.continuousOn.comp_continuous (continuous_circleMap 0 r) hcm_mem).norm).pow 2)
  have hmono : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 r θ)‖ ^ 2 ≤
      k ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap 0 r θ)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _) fun θ _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (hdom _ (hcm_mem θ)) 2).trans_eq (mul_pow k _ 2)
  have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)
  linarith

private lemma sum_norm_taylorCoeffZero_mul_poly_sq_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (N : ℕ) (c : ℕ → ℂ) (s : Finset ℕ) :
    ∑ k ∈ s, ‖∑ j ∈ Finset.range (k + 1),
        taylorCoeffZero f j * (if k - j ≤ N then c (k - j) else 0)‖ ^ 2 ≤
      ∑ k ∈ Finset.range (N + 1), ‖c k‖ ^ 2 := by
  let Q : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range (N + 1), c k * z ^ k
  have hQ_diff : DifferentiableOn ℂ Q (ball (0 : ℂ) 1) :=
    DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_id.fun_pow k).const_mul (c k)
  have hQ_coeff : ∀ k : ℕ, taylorCoeffZero Q k = if k ≤ N then c k else 0 := fun k ↦ by
    dsimp only [Q]
    rw [taylorCoeffZero_finset_sum (Finset.range (N + 1)) (F := fun i z ↦ c i * z ^ i)
      (fun i _ ↦ (differentiableOn_id.fun_pow i).const_mul (c i))]
    simp_rw [taylorCoeffZero_const_mul, taylorCoeffZero_pow]
    by_cases hk : k ≤ N
    · rw [ite_eq_left hk, Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik.symm]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem
    · rw [ite_eq_right hk]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); rw [ite_eq_right (by omega), mul_zero]
  have hfQ_coeff : ∀ k : ℕ, taylorCoeffZero (f * Q) k =
      ∑ j ∈ Finset.range (k + 1), taylorCoeffZero f j * (if k - j ≤ N then c (k - j) else 0) :=
    fun k ↦ by rw [taylorCoeffZero_mul hf hQ_diff]; simp_rw [hQ_coeff]
  have hc_cont :
      Continuous (fun r : ℝ ↦ ∑ k ∈ s, ‖taylorCoeffZero (f * Q) k‖ ^ 2 * r ^ (2 * k)) := by
    fun_prop
  have hlim : Tendsto (fun r : ℝ ↦ ∑ k ∈ s, ‖taylorCoeffZero (f * Q) k‖ ^ 2 * r ^ (2 * k))
      (𝓝[<] 1) (𝓝 (∑ k ∈ s, ‖taylorCoeffZero (f * Q) k‖ ^ 2)) := by
    simpa using ((hc_cont.continuousAt (x := (1 : ℝ))).continuousWithinAt (s := Iio 1)).tendsto
  simp_rw [← hfQ_coeff]
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hparseval := tsum_norm_taylorCoeffZero_sq_mul_pow_le_of_norm_le (hf.mul hQ_diff) hQ_diff
    (k := 1) (fun z hz ↦ by
      rw [Pi.mul_apply, norm_mul, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp (hmaps hz)))
    hr.1.le hr.2
  rw [one_pow, one_mul] at hparseval
  have hQ_le : ∑' k : ℕ, ‖taylorCoeffZero Q k‖ ^ 2 * r ^ (2 * k) ≤
      ∑ k ∈ Finset.range (N + 1), ‖c k‖ ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range (N + 1)) fun k hk ↦ by
      rw [hQ_coeff k, ite_eq_right (by have := Finset.mem_range.not.mp hk; omega), norm_zero,
        zero_pow two_ne_zero, zero_mul]]
    exact Finset.sum_le_sum fun k hk ↦ by
      rw [hQ_coeff k, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
  exact ((summable_norm_taylorCoeffZero_sq_mul_pow (hf.mul hQ_diff) hr.1.le hr.2).sum_le_tsum s
    fun _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _)).trans (hparseval.trans hQ_le)

private lemma sum_norm_taylorCoeffZero_sq_le_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) (s : Finset ℕ) :
    ∑ n ∈ s, ‖taylorCoeffZero f n‖ ^ 2 ≤ 1 := by
  have h := sum_norm_taylorCoeffZero_mul_poly_sq_le hf hmaps 0 (fun _ ↦ 1) s
  have heq : ∑ k ∈ s, ‖∑ j ∈ Finset.range (k + 1),
      taylorCoeffZero f j * (if k - j ≤ 0 then (1 : ℂ) else 0)‖ ^ 2 =
      ∑ k ∈ s, ‖taylorCoeffZero f k‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      congr 2; rw [Finset.sum_eq_single k]
      · simp
      · intro j hj hjk
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); rw [ite_eq_right (by omega), mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hmem
  rw [heq] at h; simpa using h

/-- Hardy $H^2$ coefficient summability for bounded holomorphic maps `B(0, 1) → closedBall 0 1`. -/
theorem summable_norm_taylorCoeffZero_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ ^ 2) :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (sum_norm_taylorCoeffZero_sq_le_one hf hmaps)

/-- Hardy $H^2$ Parseval bound: every holomorphic map `f : B(0, 1) → closedBall 0 1` satisfies
`∑' n, ‖taylorCoeffZero f n‖ ^ 2 ≤ 1`. -/
theorem tsum_norm_taylorCoeffZero_sq_le_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) :
    ∑' n : ℕ, ‖taylorCoeffZero f n‖ ^ 2 ≤ 1 :=
  (summable_norm_taylorCoeffZero_sq hf hmaps).tsum_le_of_sum_le
    (sum_norm_taylorCoeffZero_sq_le_one hf hmaps)

end RadialParseval

/-! ### 3. Carlson / Ponnusamy–Vijayakumar–Wirths / Liu–Liu–Ponnusamy refined Bohr inequalities -/

section RefinedBohr

private lemma exists_unit_mul_norm_add_eq (z : ℂ) {S : ℝ} (hS : 0 ≤ S) :
    ∃ lam : ℂ, ‖lam‖ = 1 ∧ ‖z + lam * (S : ℂ)‖ = ‖z‖ + S := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by
      rw [hz, zero_add, one_mul, norm_zero, zero_add, Complex.norm_of_nonneg hS]⟩
  · refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]
    · have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hrew : z + z / (‖z‖ : ℂ) * (S : ℂ) = (z / (‖z‖ : ℂ)) * (((‖z‖ + S : ℝ) : ℂ)) := by
        push_cast; field_simp [hne]
      rw [hrew, norm_mul, norm_div, Complex.norm_of_nonneg (norm_nonneg z),
        div_self (norm_ne_zero_iff.mpr hz), one_mul,
        Complex.norm_of_nonneg (add_nonneg (norm_nonneg z) hS)]

private lemma mul_mul_conj_eq (lam z : ℂ) : z * (lam * conj z) = lam * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  calc z * (lam * conj z) = lam * (z * conj z) := by ring
    _ = lam * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma sum_Icc_sub_eq_range (n m : ℕ) (hmn : m ≤ n) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc (n - m) n, g (n - k) = ∑ j ∈ Finset.range (m + 1), g j :=
  Finset.sum_nbij' (fun k ↦ n - k) (fun j ↦ n - j)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
    (fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega)
    (fun j hj ↦ by have := Finset.mem_range.mp hj; omega) fun _ _ ↦ rfl

/-- **Carlson's odd-order refined coefficient inequality** for `f : B(0, 1) → closedBall 0 1`:
`‖a_{2m+1}(f)‖ + ∑ k ∈ Finset.range (m + 1), ‖a_k(f)‖ ^ 2 ≤ 1`. -/
theorem norm_taylorCoeffZero_two_mul_add_one_add_sum_sq_le_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) (m : ℕ) :
    ‖taylorCoeffZero f (2 * m + 1)‖ +
      ∑ k ∈ Finset.range (m + 1), ‖taylorCoeffZero f k‖ ^ 2 ≤ 1 := by
  let a : ℕ → ℂ := taylorCoeffZero f
  set S : ℝ := ∑ k ∈ Finset.range (m + 1), ‖a k‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨lam, hlam_norm, hlam_add⟩ := exists_unit_mul_norm_add_eq (a (2 * m + 1)) hS_nn
  let c : ℕ → ℂ := fun k ↦
    if k = 0 then 1 else if m + 1 ≤ k then lam * conj (a (2 * m + 1 - k)) else 0
  have hmain := sum_norm_taylorCoeffZero_mul_poly_sq_le hf hmaps (2 * m + 1) c
    (insert (2 * m + 1) (Finset.range (m + 1)))
  rw [Finset.sum_insert (by simp [Finset.mem_range]; omega)] at hmain
  have hlow : ∑ k ∈ Finset.range (m + 1),
      ‖∑ j ∈ Finset.range (k + 1), a j * (if k - j ≤ 2 * m + 1 then c (k - j) else 0)‖ ^ 2 = S :=
    Finset.sum_congr rfl fun k hk ↦ by
      have := Finset.mem_range.mp hk; congr 2; rw [Finset.sum_eq_single k]
      · simp [c]
      · intro j hj hjk
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [ite_eq_left (by omega)]
        simp only [c, ite_eq_right (by omega : k - j ≠ 0),
          ite_eq_right (by omega : ¬ m + 1 ≤ k - j), mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hmem
  have htop : ∑ j ∈ Finset.range (2 * m + 1 + 1),
      a j * (if 2 * m + 1 - j ≤ 2 * m + 1 then c (2 * m + 1 - j) else 0) =
      a (2 * m + 1) + lam * (S : ℂ) := by
    rw [Finset.sum_range_succ, Nat.sub_self, ite_eq_left (by omega), show c 0 = 1 by simp [c],
      mul_one, add_comm]
    congr 1; rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ 2 * m + 1))]
    · rw [Finset.sum_congr rfl (g := fun j ↦ lam * ((‖a j‖ ^ 2 : ℝ) : ℂ)) fun j hj ↦ by
        have := Finset.mem_range.mp hj; rw [ite_eq_left (by omega)]
        simp only [c, ite_eq_right (by omega : 2 * m + 1 - j ≠ 0),
          ite_eq_left (by omega : m + 1 ≤ 2 * m + 1 - j),
          show 2 * m + 1 - (2 * m + 1 - j) = j by omega]
        exact mul_mul_conj_eq lam (a j), ← Finset.mul_sum, ← Complex.ofReal_sum]
    · intro j hj hj_not
      have := Finset.mem_range.mp hj; have := not_lt.mp (Finset.mem_range.not.mp hj_not)
      rw [ite_eq_left (by omega)]
      simp only [c, ite_eq_right (by omega : 2 * m + 1 - j ≠ 0),
        ite_eq_right (by omega : ¬ m + 1 ≤ 2 * m + 1 - j), mul_zero]
  have hrhs : ∑ k ∈ Finset.range (2 * m + 1 + 1), ‖c k‖ ^ 2 = 1 + S := by
    rw [Finset.sum_range_succ', show c 0 = 1 by simp [c], norm_one, one_pow, add_comm]
    congr 1
    rw [← Finset.sum_subset (s₁ := Finset.Icc (2 * m - m) (2 * m)) fun k hk ↦
      Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)]
    · rw [Finset.sum_congr rfl (g := fun k ↦ ‖a (2 * m - k)‖ ^ 2) fun k hk ↦ by
        have := Finset.mem_Icc.mp hk
        simp only [c, ite_eq_right (by omega : k + 1 ≠ 0), ite_eq_left (by omega : m + 1 ≤ k + 1),
          show 2 * m + 1 - (k + 1) = 2 * m - k by omega, norm_mul, hlam_norm, one_mul, norm_conj]]
      exact sum_Icc_sub_eq_range (2 * m) m (by omega) fun j ↦ ‖a j‖ ^ 2
    · intro k hk hk_not
      have := Finset.mem_range.mp hk
      have hk2 : k < m := by
        by_contra hge; exact hk_not (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [c, ite_eq_right (by omega : k + 1 ≠ 0),
        ite_eq_right (by omega : ¬ m + 1 ≤ k + 1), norm_zero, zero_pow two_ne_zero]
  rw [hlow, htop, hlam_add, hrhs] at hmain
  nlinarith [norm_nonneg (a (2 * m + 1)), hS_nn]

/-- **Ponnusamy–Vijayakumar–Wirths even-order refined coefficient inequality** (`m ≥ 1`):
`‖a_{2m}(f)‖ + ∑ k ∈ Finset.range m, ‖a_k(f)‖ ^ 2 + ‖a_m(f)‖ ^ 2 / (1 + ‖f 0‖) ≤ 1`. -/
theorem norm_taylorCoeffZero_two_mul_add_sum_sq_le_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) {m : ℕ} (hm : 1 ≤ m) :
    ‖taylorCoeffZero f (2 * m)‖ +
      (∑ k ∈ Finset.range m, ‖taylorCoeffZero f k‖ ^ 2) +
      ‖taylorCoeffZero f m‖ ^ 2 / (1 + ‖f 0‖) ≤ 1 := by
  let a : ℕ → ℂ := taylorCoeffZero f
  set S : ℝ := ∑ k ∈ Finset.range m, ‖a k‖ ^ 2
  set α : ℝ := (1 + ‖f 0‖)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (by positivity)
  have hα_id : 1 - ‖f 0‖ * α = α := by
    dsimp only [α]; field_simp [show (1 + ‖f 0‖ : ℝ) ≠ 0 by positivity]; ring
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set T : ℝ := S + α * ‖a m‖ ^ 2
  have hT_nn : 0 ≤ T := add_nonneg hS_nn (mul_nonneg hα_pos.le (sq_nonneg _))
  obtain ⟨lam, hlam_norm, hlam_add⟩ := exists_unit_mul_norm_add_eq (a (2 * m)) hT_nn
  let c : ℕ → ℂ := fun k ↦
    if k = 0 then 1 else if k = m then lam * (α : ℂ) * conj (a m)
    else if m < k then lam * conj (a (2 * m - k)) else 0
  have hcm_eq : c m = lam * (α : ℂ) * conj (a m) := by
    dsimp only [c]; rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hmain := sum_norm_taylorCoeffZero_mul_poly_sq_le hf hmaps (2 * m) c
    (insert (2 * m) (insert m (Finset.range m)))
  rw [Finset.sum_insert (by simp [Finset.mem_insert, Finset.mem_range]; omega),
    Finset.sum_insert Finset.notMem_range_self] at hmain
  have hlow : ∑ k ∈ Finset.range m,
      ‖∑ j ∈ Finset.range (k + 1), a j * (if k - j ≤ 2 * m then c (k - j) else 0)‖ ^ 2 = S :=
    Finset.sum_congr rfl fun k hk ↦ by
      have := Finset.mem_range.mp hk; congr 2; rw [Finset.sum_eq_single k]
      · simp [c]
      · intro j hj hjk
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); rw [ite_eq_left (by omega)]
        simp only [c, ite_eq_right (by omega : k - j ≠ 0), ite_eq_right (by omega : k - j ≠ m),
          ite_eq_right (by omega : ¬ m < k - j), mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hmem
  have hmid_val : ∑ j ∈ Finset.range (m + 1), a j * (if m - j ≤ 2 * m then c (m - j) else 0) =
      a m + a 0 * (lam * (α : ℂ) * conj (a m)) := by
    rw [Finset.sum_range_succ, Nat.sub_self, ite_eq_left (by omega), show c 0 = 1 by simp [c],
      mul_one, add_comm]
    congr 1; rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, ite_eq_left (by omega), hcm_eq]
    · intro j hj hj0
      have := Finset.mem_range.mp hj; rw [ite_eq_left (by omega)]
      simp only [c, ite_eq_right (by omega : m - j ≠ 0), ite_eq_right (by omega : m - j ≠ m),
        ite_eq_right (by omega : ¬ m < m - j), mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem
  have hmid_sq : α ^ 2 * ‖a m‖ ^ 2 ≤
      ‖∑ j ∈ Finset.range (m + 1), a j * (if m - j ≤ 2 * m then c (m - j) else 0)‖ ^ 2 := by
    rw [hmid_val]
    have ha0 : ‖a 0‖ = ‖f 0‖ := by simp [a]
    have hsub := norm_sub_norm_le (a m) (-(a 0 * (lam * (α : ℂ) * conj (a m))))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, norm_mul, hlam_norm,
      Complex.norm_of_nonneg hα_pos.le, norm_conj, one_mul, ha0] at hsub
    have htri : α * ‖a m‖ ≤ ‖a m + a 0 * (lam * (α : ℂ) * conj (a m))‖ := by
      conv_lhs => rw [← hα_id]
      linarith
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg hα_pos.le (norm_nonneg _)) htri 2
  have htop : ∑ j ∈ Finset.range (2 * m + 1),
      a j * (if 2 * m - j ≤ 2 * m then c (2 * m - j) else 0) = a (2 * m) + lam * (T : ℂ) := by
    rw [Finset.sum_range_succ, Nat.sub_self, ite_eq_left (by omega), show c 0 = 1 by simp [c],
      mul_one, add_comm]
    congr 1; rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ 2 * m))]
    · rw [Finset.sum_range_succ, show 2 * m - m = m by omega, ite_eq_left (by omega), hcm_eq,
        Finset.sum_congr rfl (g := fun j ↦ lam * ((‖a j‖ ^ 2 : ℝ) : ℂ)) fun j hj ↦ by
          have := Finset.mem_range.mp hj; rw [ite_eq_left (by omega)]
          simp only [c, ite_eq_right (by omega : 2 * m - j ≠ 0),
            ite_eq_right (by omega : 2 * m - j ≠ m), ite_eq_left (by omega : m < 2 * m - j),
            show 2 * m - (2 * m - j) = j by omega]
          exact mul_mul_conj_eq lam (a j), ← Finset.mul_sum, ← Complex.ofReal_sum,
        show a m * (lam * (α : ℂ) * conj (a m)) = lam * ((α * ‖a m‖ ^ 2 : ℝ) : ℂ) by
          simpa [mul_assoc, Complex.ofReal_mul] using mul_mul_conj_eq (lam * (α : ℂ)) (a m),
        ← mul_add]
      dsimp only [T, S]; push_cast; rfl
    · intro j hj hj_not
      have := Finset.mem_range.mp hj; have := not_lt.mp (Finset.mem_range.not.mp hj_not)
      rw [ite_eq_left (by omega)]
      simp only [c, ite_eq_right (by omega : 2 * m - j ≠ 0),
        ite_eq_right (by omega : 2 * m - j ≠ m), ite_eq_right (by omega : ¬ m < 2 * m - j),
        mul_zero]
  have hrhs : ∑ k ∈ Finset.range (2 * m + 1), ‖c k‖ ^ 2 = 1 + α ^ 2 * ‖a m‖ ^ 2 + S := by
    let idx : Finset ℕ := insert 0 (insert m (Finset.Icc (2 * m - (m - 1)) (2 * m)))
    rw [← Finset.sum_subset (s₁ := idx) fun k hk ↦ by
      simp only [idx, Finset.mem_insert, Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega)]
    · rw [Finset.sum_insert (by simp [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp [Finset.mem_Icc]; omega), show c 0 = 1 by simp [c], norm_one,
        one_pow, hcm_eq, norm_mul, norm_mul, hlam_norm, one_mul, Complex.norm_of_nonneg hα_pos.le,
        norm_conj, mul_pow, ← add_assoc]
      congr 1
      rw [Finset.sum_congr rfl (g := fun k ↦ ‖a (2 * m - k)‖ ^ 2) fun k hk ↦ by
        have := Finset.mem_Icc.mp hk
        simp only [c, ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : k ≠ m),
          ite_eq_left (by omega : m < k), norm_mul, hlam_norm, one_mul, norm_conj]]
      simpa [show m - 1 + 1 = m by omega] using
        sum_Icc_sub_eq_range (2 * m) (m - 1) (by omega) fun j ↦ ‖a j‖ ^ 2
    · intro k hk hk_not
      have := Finset.mem_range.mp hk
      simp only [idx, Finset.mem_insert, Finset.mem_Icc, not_or] at hk_not
      simp only [c, ite_eq_right hk_not.1, ite_eq_right hk_not.2.1,
        ite_eq_right (by omega : ¬ m < k), norm_zero, zero_pow two_ne_zero]
  rw [hlow, htop, hlam_add, hrhs] at hmain
  have hT_bound : ‖a (2 * m)‖ + T ≤ 1 := by nlinarith [norm_nonneg (a (2 * m)), hT_nn, hmid_sq]
  simpa only [T, α, div_eq_mul_inv, mul_comm _ (1 + ‖f 0‖)⁻¹, add_assoc] using hT_bound

private lemma refined_pointwise_weight_sum_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ +
      ∑' j : ℕ, (if 2 * (j + 1) + 1 ≤ n then (1 : ℝ)
        else if 2 * (j + 1) = n then (1 + ‖f 0‖)⁻¹ else 0) * ‖taylorCoeffZero f (j + 1)‖ ^ 2 ≤
      1 - ‖f 0‖ ^ 2 := by
  let w : ℕ → ℝ := fun j ↦
    if 2 * (j + 1) + 1 ≤ n then (1 : ℝ) else if 2 * (j + 1) = n then (1 + ‖f 0‖)⁻¹ else 0
  change ‖taylorCoeffZero f n‖ + ∑' j : ℕ, w j * ‖taylorCoeffZero f (j + 1)‖ ^ 2 ≤ _
  rcases Nat.even_or_odd n with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
  · have hm : 1 ≤ m := by omega
    have hm_succ : m = (m - 1) + 1 := by omega
    rw [tsum_eq_sum (s := Finset.range m) fun j hj ↦ by
      have := not_lt.mp (Finset.mem_range.not.mp hj)
      simp only [w, ite_eq_right (by omega : ¬ 2 * (j + 1) + 1 ≤ n),
        ite_eq_right (by omega : ¬ 2 * (j + 1) = n), zero_mul]]
    have hsplit : ∑ j ∈ Finset.range m, w j * ‖taylorCoeffZero f (j + 1)‖ ^ 2 =
        (∑ j ∈ Finset.range (m - 1), ‖taylorCoeffZero f (j + 1)‖ ^ 2) +
          ‖taylorCoeffZero f m‖ ^ 2 / (1 + ‖f 0‖) := by
      conv_lhs => rw [hm_succ, Finset.sum_range_succ]
      congr 1
      · exact Finset.sum_congr rfl fun j hj ↦ by
          have := Finset.mem_range.mp hj
          simp only [w, ite_eq_left (by omega : 2 * (j + 1) + 1 ≤ n), one_mul]
      · simp only [w, show m - 1 + 1 = m by omega,
          ite_eq_right (by omega : ¬ 2 * m + 1 ≤ n), ite_eq_left (by omega : 2 * m = n),
          div_eq_inv_mul]
    have hsum_range : ∑ k ∈ Finset.range m, ‖taylorCoeffZero f k‖ ^ 2 =
        ‖f 0‖ ^ 2 + ∑ j ∈ Finset.range (m - 1), ‖taylorCoeffZero f (j + 1)‖ ^ 2 := by
      conv_lhs => rw [hm_succ, Finset.sum_range_succ']; simp [add_comm]
    have heven := norm_taylorCoeffZero_two_mul_add_sum_sq_le_one hf hmaps hm
    rw [show 2 * m = n by omega, hsum_range] at heven; rw [hsplit]; linarith
  · rw [tsum_eq_sum (s := Finset.range m) fun j hj ↦ by
      have := not_lt.mp (Finset.mem_range.not.mp hj)
      simp only [w, ite_eq_right (by omega : ¬ 2 * (j + 1) + 1 ≤ n),
        ite_eq_right (by omega : ¬ 2 * (j + 1) = n), zero_mul],
      Finset.sum_congr rfl (g := fun j ↦ ‖taylorCoeffZero f (j + 1)‖ ^ 2) fun j hj ↦ by
        have := Finset.mem_range.mp hj
        simp only [w, ite_eq_left (by omega : 2 * (j + 1) + 1 ≤ n), one_mul]]
    have hsum_range : ∑ k ∈ Finset.range (m + 1), ‖taylorCoeffZero f k‖ ^ 2 =
        ‖f 0‖ ^ 2 + ∑ j ∈ Finset.range m, ‖taylorCoeffZero f (j + 1)‖ ^ 2 := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    have hodd := norm_taylorCoeffZero_two_mul_add_one_add_sum_sq_le_one hf hmaps m
    rw [← hm_eq, hsum_range] at hodd; linarith

private lemma tsum_geom_shift {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑' n : ℕ, ρ ^ (n + N) = ρ ^ N / (1 - ρ) := by
  have heq : (fun n : ℕ ↦ ρ ^ (n + N)) = fun n : ℕ ↦ ρ ^ n * ρ ^ N := funext fun n ↦ pow_add ρ n N
  rw [heq, ((hasSum_geometric_of_lt_one hρ0 hρ1).mul_right (ρ ^ N)).tsum_eq, inv_mul_eq_div]

private lemma tsum_weight_geom {N : ℕ} (hN : 1 ≤ N) {c ρ : ℝ} (hc : 0 ≤ c)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (j : ℕ) :
    ∑' n : ℕ, (if 2 * (j + 1) + 1 ≤ n + N then (1 : ℝ)
      else if 2 * (j + 1) = n + N then c else 0) * ρ ^ (n + N) =
      if j < (N - 1) / 2 then ρ ^ N / (1 - ρ) else (c + ρ / (1 - ρ)) * ρ ^ (2 * (j + 1)) := by
  split_ifs with hj
  · simp_rw [show ∀ n : ℕ, (if 2 * (j + 1) + 1 ≤ n + N then (1 : ℝ)
      else if 2 * (j + 1) = n + N then c else 0) * ρ ^ (n + N) = ρ ^ (n + N) from fun n ↦ by
        rw [ite_eq_left (by omega), one_mul]]
    exact tsum_geom_shift hρ0 hρ1 N
  · set m₀ : ℕ := 2 * (j + 1) - N
    let g : ℕ → ℝ := fun n ↦ (if 2 * (j + 1) + 1 ≤ n + N then (1 : ℝ)
      else if 2 * (j + 1) = n + N then c else 0) * ρ ^ (n + N)
    have hgeom : Summable (fun n : ℕ ↦ (1 + c) * ρ ^ (n + N)) :=
      (((summable_geometric_of_lt_one hρ0 hρ1).mul_right (ρ ^ N)).mul_left (1 + c)).congr
        fun n ↦ by rw [pow_add]
    have hg_summ : Summable g := hgeom.of_nonneg_of_le
      (fun _ ↦ by dsimp only [g]; split_ifs <;> positivity) fun _ ↦ by
        dsimp only [g]; refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 _)
        split_ifs <;> linarith
    have hfin : ∑ n ∈ Finset.range (m₀ + 1), g n = c * ρ ^ (2 * (j + 1)) := by
      rw [Finset.sum_eq_single m₀]
      · dsimp only [g]
        rw [show m₀ + N = 2 * (j + 1) by omega, ite_eq_right (by omega), ite_eq_left rfl]
      · intro n hn hne; have := Finset.mem_range.mp hn
        simp only [g, ite_eq_right (by omega : ¬ 2 * (j + 1) + 1 ≤ n + N),
          ite_eq_right (by omega : ¬ 2 * (j + 1) = n + N), zero_mul]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m₀)) hmem
    rw [← hg_summ.sum_add_tsum_nat_add (m₀ + 1), hfin,
      show ∑' n : ℕ, g (n + (m₀ + 1)) = (ρ / (1 - ρ)) * ρ ^ (2 * (j + 1)) by
        simp_rw [show ∀ n : ℕ, g (n + (m₀ + 1)) = ρ ^ (n + (2 * (j + 1) + 1)) from fun n ↦ by
          simp only [g, show n + (m₀ + 1) + N = n + (2 * (j + 1) + 1) by omega,
            ite_eq_left (by omega : 2 * (j + 1) + 1 ≤ n + (2 * (j + 1) + 1)), one_mul]]
        rw [tsum_geom_shift hρ0 hρ1 (2 * (j + 1) + 1), pow_succ]; ring]
    ring

/-- **Liu–Liu–Ponnusamy refined Bohr tail inequality** for every order `N ≥ 1` and `0 ≤ ρ < 1`. -/
theorem refined_bohr_tail_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero f (n + N)‖ * ρ ^ (n + N)) +
      (∑ k ∈ Finset.Icc 1 ((N - 1) / 2), ‖taylorCoeffZero f k‖ ^ 2 * (ρ ^ N / (1 - ρ))) +
      (1 / (1 + ‖f 0‖) + ρ / (1 - ρ)) *
        (∑' k : ℕ, ‖taylorCoeffZero f (k + ((N - 1) / 2 + 1))‖ ^ 2 *
          ρ ^ (2 * (k + ((N - 1) / 2 + 1)))) ≤
      (1 - ‖f 0‖ ^ 2) * ρ ^ N / (1 - ρ) := by
  let a : ℕ → ℂ := taylorCoeffZero f
  set c : ℝ := (1 + ‖f 0‖)⁻¹
  let w : ℕ → ℕ → ℝ := fun n j ↦
    if 2 * (j + 1) + 1 ≤ n + N then (1 : ℝ) else if 2 * (j + 1) = n + N then c else 0
  let u : ℕ → ℕ → ℝ := fun n j ↦ w n j * ‖a (j + 1)‖ ^ 2 * ρ ^ (n + N)
  have hu_nn : ∀ n j, 0 ≤ u n j := fun _ _ ↦ by dsimp only [u, w]; split_ifs <;> positivity
  have hu_row : ∀ n : ℕ, Summable (u n) := fun n ↦
    summable_of_ne_finset_zero (s := Finset.range (n + N)) fun j hj ↦ by
      have := not_lt.mp (Finset.mem_range.not.mp hj)
      simp only [u, w, ite_eq_right (by omega : ¬ 2 * (j + 1) + 1 ≤ n + N),
        ite_eq_right (by omega : ¬ 2 * (j + 1) = n + N), zero_mul]
  have hpt : ∀ n : ℕ,
      ‖a (n + N)‖ * ρ ^ (n + N) + ∑' j : ℕ, u n j ≤ (1 - ‖f 0‖ ^ 2) * ρ ^ (n + N) := fun n ↦ by
    have hmul := mul_le_mul_of_nonneg_right
      (refined_pointwise_weight_sum_le hf hmaps (show 1 ≤ n + N by omega)) (pow_nonneg hρ0 (n + N))
    rwa [add_mul, ← tsum_mul_right] at hmul
  have hrhs_summ : Summable (fun n : ℕ ↦ (1 - ‖f 0‖ ^ 2) * ρ ^ (n + N)) :=
    (((summable_geometric_of_lt_one hρ0 hρ1).mul_right (ρ ^ N)).mul_left _).congr
      fun n ↦ by rw [pow_add]
  have hlin_summ : Summable (fun n : ℕ ↦ ‖a (n + N)‖ * ρ ^ (n + N)) :=
    (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf hρ0 hρ1).comp_injective
      (add_left_injective N)
  have hrow_summ : Summable (fun n : ℕ ↦ ∑' j : ℕ, u n j) :=
    hrhs_summ.of_nonneg_of_le (fun n ↦ tsum_nonneg (hu_nn n)) fun n ↦ by
      linarith [hpt n, mul_nonneg (norm_nonneg (a (n + N))) (pow_nonneg hρ0 (n + N))]
  have hprod_summ : Summable (Function.uncurry u) :=
    (summable_prod_of_nonneg (fun p ↦ hu_nn p.1 p.2)).mpr ⟨hu_row, hrow_summ⟩
  have hsum_le : (∑' n : ℕ, ‖a (n + N)‖ * ρ ^ (n + N)) + (∑' n : ℕ, ∑' j : ℕ, u n j) ≤
      (1 - ‖f 0‖ ^ 2) * ρ ^ N / (1 - ρ) := by
    rw [← hlin_summ.tsum_add hrow_summ]
    exact ((hlin_summ.add hrow_summ).tsum_le_tsum hpt hrhs_summ).trans_eq
      (by rw [tsum_mul_left, tsum_geom_shift hρ0 hρ1 N, mul_div_assoc])
  have hcol : ∀ j : ℕ, ∑' n : ℕ, u n j =
      if j < (N - 1) / 2 then ‖a (j + 1)‖ ^ 2 * (ρ ^ N / (1 - ρ))
      else (c + ρ / (1 - ρ)) * (‖a (j + 1)‖ ^ 2 * ρ ^ (2 * (j + 1))) := fun j ↦ by
    rw [show (fun n : ℕ ↦ u n j) = fun n ↦ ‖a (j + 1)‖ ^ 2 * (w n j * ρ ^ (n + N)) from
      funext fun _ ↦ by dsimp only [u]; ring,
      tsum_mul_left, tsum_weight_geom hN (by positivity) hρ0 hρ1 j]
    split_ifs <;> ring
  have hcol_summ : Summable (fun j : ℕ ↦ ∑' n : ℕ, u n j) :=
    ((summable_prod_of_nonneg (fun p : ℕ × ℕ ↦ hu_nn p.2 p.1)).mp hprod_summ.prod_symm).2
  set t : ℕ := (N - 1) / 2
  have hhead : ∑ j ∈ Finset.range t, (∑' n : ℕ, u n j) =
      ∑ k ∈ Finset.Icc 1 t, ‖a k‖ ^ 2 * (ρ ^ N / (1 - ρ)) :=
    Finset.sum_nbij' (fun j ↦ j + 1) (fun k ↦ k - 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun _ _ ↦ by omega) (fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega)
      fun j hj ↦ by rw [hcol j, ite_eq_left (Finset.mem_range.mp hj)]
  rw [hprod_summ.tsum_comm.symm, ← hcol_summ.sum_add_tsum_nat_add t, hhead,
    show ∑' k : ℕ, (∑' n : ℕ, u n (k + t)) = (1 / (1 + ‖f 0‖) + ρ / (1 - ρ)) *
        ∑' k : ℕ, ‖a (k + (t + 1))‖ ^ 2 * ρ ^ (2 * (k + (t + 1))) by
      simp_rw [show ∀ k : ℕ, (∑' n : ℕ, u n (k + t)) = (1 / (1 + ‖f 0‖) + ρ / (1 - ρ)) *
          (‖a (k + (t + 1))‖ ^ 2 * ρ ^ (2 * (k + (t + 1)))) from fun k ↦ by
        rw [hcol (k + t), ite_eq_right (by omega)]
        simp only [c, one_div, show k + t + 1 = k + (t + 1) by omega], tsum_mul_left],
    ← add_assoc] at hsum_le
  exact hsum_le

/-- Specialization of `Complex.refined_bohr_tail_le` at `N = 1`. -/
theorem refined_bohr_tail_one_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * ρ ^ (n + 1)) + (1 / (1 + ‖f 0‖) + ρ / (1 - ρ)) *
      (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) ≤
      (1 - ‖f 0‖ ^ 2) * ρ / (1 - ρ) := by
  simpa using refined_bohr_tail_le hf hmaps (N := 1) le_rfl hρ0 hρ1

/-- Specialization of `Complex.refined_bohr_tail_le` at `N = 2`. -/
theorem refined_bohr_tail_two_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero f (n + 2)‖ * ρ ^ (n + 2)) + (1 / (1 + ‖f 0‖) + ρ / (1 - ρ)) *
      (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) ≤
      (1 - ‖f 0‖ ^ 2) * ρ ^ 2 / (1 - ρ) := by
  simpa using refined_bohr_tail_le hf hmaps (N := 2) (by decide) hρ0 hρ1

private lemma norm_taylorCoeffZero_blaschkeInvol_succ {a : ℝ} (ha : |a| < 1) (n : ℕ) :
    ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ = (1 - a ^ 2) * |a| ^ n := by
  rw [taylorCoeffZero_blaschkeInvol a (Nat.succ_pos n), show n + 1 - 1 = n from rfl, norm_neg,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (by nlinarith [abs_lt.mp ha]), mul_comm]

/-- Exact sharpness of `Complex.refined_bohr_tail_one_le` on `Complex.blaschkeInvol a`. -/
theorem refined_bohr_tail_one_blaschkeInvol_eq {a : ℝ} (ha : |a| < 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ * ρ ^ (n + 1)) +
      (1 / (1 + ‖blaschkeInvol a 0‖) + ρ / (1 - ρ)) *
        (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) =
      (1 - ‖blaschkeInvol a 0‖ ^ 2) * ρ / (1 - ρ) := by
  have haρ1 : |a| * ρ < 1 := by nlinarith [abs_nonneg a]
  have haρ2_1 : (|a| * ρ) ^ 2 < 1 := by nlinarith [mul_nonneg (abs_nonneg a) hρ0]
  have hlin : ∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ * ρ ^ (n + 1) =
      (1 - a ^ 2) * ρ / (1 - |a| * ρ) := by
    rw [show (fun n : ℕ ↦ ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ * ρ ^ (n + 1)) =
      fun n ↦ ((1 - a ^ 2) * ρ) * (|a| * ρ) ^ n from funext fun n ↦ by
        rw [norm_taylorCoeffZero_blaschkeInvol_succ ha n, mul_pow, pow_succ]; ring,
      tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg (abs_nonneg a) hρ0) haρ1,
      ← div_eq_mul_inv]
  have hquad : ∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1)) =
      (1 - a ^ 2) ^ 2 * ρ ^ 2 / (1 - |a| ^ 2 * ρ ^ 2) := by
    rw [show (fun n : ℕ ↦ ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) =
      fun n ↦ ((1 - a ^ 2) ^ 2 * ρ ^ 2) * (|a| ^ 2 * ρ ^ 2) ^ n from funext fun n ↦ by
        rw [norm_taylorCoeffZero_blaschkeInvol_succ ha n, mul_pow, mul_pow,
          show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, pow_mul, ← pow_mul |a| n 2, mul_comm n 2,
          pow_mul]; ring,
      tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by rwa [← mul_pow]),
      ← div_eq_mul_inv]
  have h0 : ‖blaschkeInvol a 0‖ = |a| := by
    rw [blaschkeInvol_zero_right, Complex.norm_real, Real.norm_eq_abs]
  rw [hlin, hquad, h0, show a ^ 2 = |a| ^ 2 from (sq_abs a).symm]
  have h1aρ2_ne : 1 - |a| ^ 2 * ρ ^ 2 ≠ 0 := by rw [← mul_pow]; exact sub_ne_zero.mpr haρ2_1.ne'
  field_simp [show (1 + |a| : ℝ) ≠ 0 by positivity, sub_ne_zero.mpr hρ1.ne',
    sub_ne_zero.mpr haρ1.ne', h1aρ2_ne]; ring

/-- Exact sharpness of `Complex.refined_bohr_tail_two_le` on `Complex.blaschkeInvol a`. -/
theorem refined_bohr_tail_two_blaschkeInvol_eq {a : ℝ} (ha : |a| < 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 2)‖ * ρ ^ (n + 2)) +
      (1 / (1 + ‖blaschkeInvol a 0‖) + ρ / (1 - ρ)) *
        (∑' n : ℕ, ‖taylorCoeffZero (blaschkeInvol a) (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) =
      (1 - ‖blaschkeInvol a 0‖ ^ 2) * ρ ^ 2 / (1 - ρ) := by
  have h1 := refined_bohr_tail_one_blaschkeInvol_eq ha hρ0 hρ1
  have hshift := ((summable_norm_taylorCoeffZero_mul_pow_of_nonneg
    (differentiableOn_blaschkeInvol ha) hρ0 hρ1).comp_injective
    (add_left_injective 1)).tsum_eq_zero_add
  have ha1 : ‖taylorCoeffZero (blaschkeInvol a) 1‖ * ρ = (1 - ‖blaschkeInvol a 0‖ ^ 2) * ρ := by
    rw [norm_taylorCoeffZero_blaschkeInvol_succ ha 0, pow_zero, mul_one, blaschkeInvol_zero_right,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [Function.comp_apply, Nat.zero_add, pow_one, add_assoc] at hshift
  rw [hshift, ha1] at h1
  have hsub : (1 - ‖blaschkeInvol a 0‖ ^ 2) * ρ / (1 - ρ) - (1 - ‖blaschkeInvol a 0‖ ^ 2) * ρ =
      (1 - ‖blaschkeInvol a 0‖ ^ 2) * ρ ^ 2 / (1 - ρ) := by
    field_simp [sub_ne_zero.mpr hρ1.ne']; ring
  linarith

/-- **Ponnusamy–Vijayakumar–Wirths refined Bohr inequality** on `0 ≤ ρ ≤ 1 / (2 + ‖f 0‖)`. -/
theorem refined_bohr_inequality_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / (2 + ‖f 0‖)) :
    (∑' n : ℕ, ‖taylorCoeffZero f n‖ * ρ ^ n) + (1 / (1 + ‖f 0‖) + ρ / (1 - ρ)) *
      (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) ≤ 1 := by
  have h2f_pos : 0 < 2 + ‖f 0‖ := by positivity
  have hρ1 : ρ < 1 := hρ.trans_lt (by rw [div_lt_one h2f_pos]; linarith [norm_nonneg (f 0)])
  have hf0_le : ‖f 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  rw [(summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf hρ0 hρ1).tsum_eq_zero_add,
    pow_zero, mul_one,
    taylorCoeffZero_zero, add_assoc]
  have htail := refined_bohr_tail_one_le hf hmaps hρ0 hρ1
  have hmul : (2 + ‖f 0‖) * ρ ≤ 1 := (le_div_iff₀' h2f_pos).mp hρ
  have hdiv : (1 - ‖f 0‖ ^ 2) * ρ / (1 - ρ) ≤ 1 - ‖f 0‖ :=
    (div_le_iff₀ (sub_pos.mpr hρ1)).mpr (by nlinarith [norm_nonneg (f 0)])
  linarith

end RefinedBohr

/-! ### 4. Classical Bohr $1/3$ inequality -/

section ClassicalBohr

/-- **Classical Bohr inequality**: for every holomorphic map `f : B(0, 1) → closedBall 0 1` and
`0 ≤ ρ ≤ 1 / 3`, `∑' n, ‖taylorCoeffZero f n‖ * ρ ^ n ≤ 1`. -/
theorem bohr_inequality_one_third {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmaps : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 3) : ∑' n : ℕ, ‖taylorCoeffZero f n‖ * ρ ^ n ≤ 1 := by
  have hf0_le : ‖f 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have href := refined_bohr_inequality_le_one hf hmaps hρ0
    (hρ.trans (one_div_le_one_div_of_le (by positivity) (by linarith)))
  have hnn : 0 ≤ (1 / (1 + ‖f 0‖) + ρ / (1 - ρ)) *
      ∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1)) :=
    mul_nonneg (add_nonneg (by positivity) (div_nonneg hρ0 (by linarith)))
      (tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hρ0 _))
  linarith

/-- **$H^\infty(B(0, 1))$ Bohr inequality**: for $f \in H^\infty(B(0, 1))$ and $0 \le \rho \le 1/3$,
`∑' n, ‖taylorCoeffZero f n‖ * ρ ^ n ≤ BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f`. -/
theorem IsBoundedHolomorphicOn.bohr_inequality_one_third {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 3) :
    ∑' n : ℕ, ‖taylorCoeffZero f n‖ * ρ ^ n ≤ BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f := by
  set M : ℝ := BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f
  have hM_nn : 0 ≤ M := BoundedHolomorphicAlg.supNorm_nonneg (ball (0 : ℂ) 1) f
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · simp [fun n ↦ hf.taylorCoeffZero_eq_zero_of_supNorm_ball_eq_zero hM0.symm n, ← hM0]
  · have hunit := Complex.bohr_inequality_one_third
      hf.differentiableOn_div_supNorm hf.mapsTo_closedBall_div_supNorm hρ0 hρ
    rwa [show (fun n : ℕ ↦ ‖taylorCoeffZero
        (fun z ↦ f z / (BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f : ℂ)) n‖ * ρ ^ n) =
        fun n ↦ M⁻¹ * (‖taylorCoeffZero f n‖ * ρ ^ n) from funext fun n ↦ by
          rw [taylorCoeffZero_div_const, norm_div, Complex.norm_of_nonneg hM_nn]; ring,
      tsum_mul_left, ← div_eq_inv_mul, div_le_one hMpos] at hunit

end ClassicalBohr

/-! ### 5. Kayumov–Ponnusamy–Shakirov weighted Parseval derivative-domination inequalities -/

section DerivativeDomination

private lemma hasSum_intervalIntegral_of_le {a : ℕ → ℝ → ℝ} {A : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (ha_cont : ∀ n, Continuous (a n)) (ha_nn : ∀ n t, t ∈ Icc 0 r → 0 ≤ a n t)
    (ha_le : ∀ n t, t ∈ Icc 0 r → a n t ≤ A n) (hA : Summable A) :
    IntervalIntegrable (fun t ↦ ∑' n, a n t) volume 0 r ∧
      ∑' n, (∫ t in (0 : ℝ)..r, a n t) = ∫ t in (0 : ℝ)..r, ∑' n, a n t := by
  have huIoc_sub : uIoc (0 : ℝ) r ⊆ Icc 0 r := by rw [uIoc_of_le hr0]; exact Ioc_subset_Icc_self
  refine ⟨?_, (intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ A n)
    (fun n ↦ (ha_cont n).aestronglyMeasurable)
    (fun n ↦ Eventually.of_forall fun t ht ↦ by
      rw [Real.norm_of_nonneg (ha_nn n t (huIoc_sub ht))]; exact ha_le n t (huIoc_sub ht))
    (Eventually.of_forall fun _ _ ↦ hA) intervalIntegrable_const
    (Eventually.of_forall fun t ht ↦ (hA.of_nonneg_of_le (fun n ↦ ha_nn n t (huIoc_sub ht))
      (fun n ↦ ha_le n t (huIoc_sub ht))).hasSum)).tsum_eq⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0]
  have hmeas : AEStronglyMeasurable (fun t ↦ ∑' n, a n t) (volume.restrict (Ioc 0 r)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (by fun_prop : Continuous fun t ↦ ∑ n ∈ Finset.range N, a n t).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦
        (hA.of_nonneg_of_le (fun n ↦ ha_nn n t (Ioc_subset_Icc_self ht))
          (fun n ↦ ha_le n t (Ioc_subset_Icc_self ht))).hasSum.tendsto_sum_nat))
  refine (integrableOn_const (C := ∑' n, A n) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hmem := Ioc_subset_Icc_self ht
  rw [Real.norm_of_nonneg (tsum_nonneg fun n ↦ ha_nn n t hmem)]
  exact (hA.of_nonneg_of_le (fun n ↦ ha_nn n t hmem) (fun n ↦ ha_le n t hmem)).tsum_le_tsum
    (fun n ↦ ha_le n t hmem) hA

private lemma intervalIntegral_two_mul_succ_pow (n : ℕ) (r : ℝ) :
    ∫ t in (0 : ℝ)..r, (2 * (n + 1 : ℝ)) * t ^ (2 * n + 1) = r ^ (2 * (n + 1)) := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ x ^ (2 * (n + 1))) ((2 * (n + 1 : ℝ)) * t ^ (2 * n + 1)) t :=
    fun t _ ↦ (hasDerivAt_pow (2 * (n + 1)) t).congr_deriv (by
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ (2 * (n + 1 : ℝ)) * t ^ (2 * n + 1)).intervalIntegrable
      0 r), zero_pow (by omega), sub_zero]

private lemma tsum_pow_mul_le_of_weighted_le {u v : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hu_nn : ∀ n, 0 ≤ u n) (hv_nn : ∀ n, 0 ≤ v n)
    (hu_sum : Summable (fun n ↦ u n * ((2 * (n + 1 : ℝ)) * r ^ (2 * n + 1))))
    (hv_sum : Summable (fun n ↦ v n * ((2 * (n + 1 : ℝ)) * r ^ (2 * n + 1))))
    (hle : ∀ t ∈ Icc 0 r,
      ∑' n, u n * ((2 * (n + 1 : ℝ)) * t ^ (2 * n + 1)) ≤
        ∑' n, v n * ((2 * (n + 1 : ℝ)) * t ^ (2 * n + 1))) :
    ∑' n, u n * r ^ (2 * (n + 1)) ≤ ∑' n, v n * r ^ (2 * (n + 1)) := by
  obtain ⟨ha_int, ha_eq⟩ := hasSum_intervalIntegral_of_le
    (a := fun n t ↦ u n * ((2 * (n + 1 : ℝ)) * t ^ (2 * n + 1))) hr0
    (fun _ ↦ by fun_prop) (fun n _ ht ↦ by have := hu_nn n; have := ht.1; positivity)
    (fun n _ ht ↦ by have := hu_nn n; have := ht.1; gcongr; exact ht.2) hu_sum
  obtain ⟨hb_int, hb_eq⟩ := hasSum_intervalIntegral_of_le
    (a := fun n t ↦ v n * ((2 * (n + 1 : ℝ)) * t ^ (2 * n + 1))) hr0
    (fun _ ↦ by fun_prop) (fun n _ ht ↦ by have := hv_nn n; have := ht.1; positivity)
    (fun n _ ht ↦ by have := hv_nn n; have := ht.1; gcongr; exact ht.2) hv_sum
  have hint := intervalIntegral.integral_mono_on hr0 ha_int hb_int hle
  have heval : ∀ (w : ℕ → ℝ) (n : ℕ),
      ∫ t in (0 : ℝ)..r, w n * ((2 * (n + 1 : ℝ)) * t ^ (2 * n + 1)) = w n * r ^ (2 * (n + 1)) :=
    fun w n ↦ by rw [intervalIntegral.integral_const_mul, intervalIntegral_two_mul_succ_pow]
  rw [← ha_eq, ← hb_eq] at hint
  simpa only [heval] using hint

private lemma summable_deriv_sq_pow_two {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {c r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (c * ((n + 1 : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2)) *
      ((2 * (n + 1 : ℝ)) * r ^ (2 * n + 1))) :=
  ((summable_norm_taylorCoeffZero_sq_mul_pow (hf.deriv isOpen_ball) hr0 hr1).mul_left
    (c * (2 * r))).congr fun n ↦ by
      rw [taylorCoeffZero_deriv, norm_mul, Complex.norm_natCast, mul_pow, pow_succ]; push_cast; ring

private lemma summable_deriv_sq_pow_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (c * ‖taylorCoeffZero f (n + 1)‖ ^ 2) *
      ((2 * (n + 1 : ℝ)) * r ^ (2 * n + 1))) :=
  (summable_deriv_sq_pow_two hf (c := c) hr0 hr1).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
    have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hnn : 0 ≤ c * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ((2 * (n + 1 : ℝ)) * r ^ (2 * n + 1)) :=
      by positivity
    have hmul := mul_le_mul_of_nonneg_right h1 hnn; linarith

/-- Summability of the area/Dirichlet-weighted coefficient series on `0 ≤ r < 1`. -/
theorem summable_nat_mul_norm_taylorCoeffZero_sq_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) :=
  ((summable_norm_taylorCoeffZero_sq_mul_pow (hf.deriv isOpen_ball) hr0 hr1).mul_right
    (r ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
    rw [taylorCoeffZero_deriv, norm_mul, Complex.norm_natCast, mul_pow,
      show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    have hle : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hnn : 0 ≤ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * n) * r ^ 2 := by positivity
    push_cast; nlinarith

/-- Summability of `∑' n, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ρ ^ (n + 1)` on `0 ≤ ρ < 1`. -/
theorem summable_norm_taylorCoeffZero_sq_mul_pow_succ {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f (n + 1)‖ ^ 2 * ρ ^ (n + 1)) := by
  have hsqrt_lt : Real.sqrt ρ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hρ1)
  exact ((summable_norm_taylorCoeffZero_sq_mul_pow hf (Real.sqrt_nonneg ρ) hsqrt_lt).comp_injective
    (add_left_injective 1)).congr fun _ ↦ by
      simp only [Function.comp_apply, pow_mul, Real.sq_sqrt hρ0]

/-- **Weighted Dirichlet Parseval inequality under derivative domination**: if `h, g` are
holomorphic on `Metric.ball (0 : ℂ) 1` and `‖deriv g z‖ ≤ k * ‖deriv h z‖` there, then for
`0 ≤ r < 1`, `∑' n, (n + 1) * ‖b_{n+1}‖ ^ 2 * r ^ (2 * (n + 1))` is bounded by `k ^ 2` times
the corresponding sum for `h`. -/
theorem tsum_nat_mul_norm_taylorCoeffZero_sq_mul_pow_le_of_norm_deriv_le {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {k : ℝ} (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, ((n + 1 : ℝ) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) ≤
      k ^ 2 * ∑' n : ℕ, ((n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) := by
  have hrew : ∀ (f : ℂ → ℂ) (t : ℝ),
      ∑' n : ℕ, (n + 1 : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 *
          (2 * (n + 1 : ℝ) * t ^ (2 * n + 1)) =
        (2 * t) * ∑' n, ‖taylorCoeffZero (deriv f) n‖ ^ 2 * t ^ (2 * n) := fun f t ↦ by
    rw [← tsum_mul_left]; congr 1 with n
    rw [taylorCoeffZero_deriv, norm_mul, Complex.norm_natCast, mul_pow, pow_succ]
    push_cast; ring
  have hint := tsum_pow_mul_le_of_weighted_le hr0
    (u := fun n ↦ (n + 1 : ℝ) * ‖taylorCoeffZero g (n + 1)‖ ^ 2)
    (v := fun n ↦ k ^ 2 * ((n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2))
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (by simpa [one_mul] using summable_deriv_sq_pow_two hg (c := 1) hr0 hr1)
    (summable_deriv_sq_pow_two hh hr0 hr1) fun t ht ↦ by
      have hmul := mul_le_mul_of_nonneg_left
        (tsum_norm_taylorCoeffZero_sq_mul_pow_le_of_norm_le
          (hg.deriv isOpen_ball) (hh.deriv isOpen_ball) hdom ht.1 (ht.2.trans_lt hr1))
        (by linarith [ht.1] : 0 ≤ 2 * t)
      rw [hrew g t, show ∑' n : ℕ, k ^ 2 * ((n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2) *
          (2 * (n + 1 : ℝ) * t ^ (2 * n + 1)) = k ^ 2 * ∑' n : ℕ,
          (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 * (2 * (n + 1 : ℝ) * t ^ (2 * n + 1)) by
        rw [← tsum_mul_left]; congr 1 with n; ring, hrew h t]
      linarith
  simpa only [mul_assoc, tsum_mul_left] using hint

/-- **Kayumov–Ponnusamy–Shakirov $L^2$ coefficient domination inequality**: if `h, g` are
holomorphic on `Metric.ball (0 : ℂ) 1` and `‖deriv g z‖ ≤ k * ‖deriv h z‖` there, then for
`0 ≤ ρ < 1`,
`∑' n, ‖b_{n+1}‖ ^ 2 * ρ ^ (n + 1) ≤ k ^ 2 * ∑' n, ‖a_{n+1}‖ ^ 2 * ρ ^ (n + 1)`. -/
theorem tsum_norm_taylorCoeffZero_sq_mul_pow_le_of_norm_deriv_le {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {k : ℝ} (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, (‖taylorCoeffZero g (n + 1)‖ ^ 2 * ρ ^ (n + 1)) ≤
      k ^ 2 * ∑' n : ℕ, (‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (n + 1)) := by
  set r : ℝ := Real.sqrt ρ
  have hr0 : 0 ≤ r := Real.sqrt_nonneg ρ
  have hr1 : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hρ1)
  have hrew : ∀ (f : ℂ → ℂ) {t : ℝ}, 0 < t →
      ∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * (2 * (n + 1 : ℝ) * t ^ (2 * n + 1)) =
        (2 / t) * ∑' n : ℕ, ((n + 1 : ℝ) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * t ^ (2 * (n + 1))) :=
    fun f {t} ht ↦ by
      rw [← tsum_mul_left]; congr 1 with n
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]; field_simp [ht.ne']; ring
  have hint := tsum_pow_mul_le_of_weighted_le hr0
    (u := fun n ↦ ‖taylorCoeffZero g (n + 1)‖ ^ 2)
    (v := fun n ↦ k ^ 2 * ‖taylorCoeffZero h (n + 1)‖ ^ 2)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (by simpa [one_mul] using summable_deriv_sq_pow_one hg zero_le_one hr0 hr1)
    (summable_deriv_sq_pow_one hh (sq_nonneg k) hr0 hr1) fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp
      · have hmul := mul_le_mul_of_nonneg_left
          (tsum_nat_mul_norm_taylorCoeffZero_sq_mul_pow_le_of_norm_deriv_le
            hh hg hdom ht.1 (ht.2.trans_lt hr1)) (by positivity : 0 ≤ 2 / t)
        rw [hrew g ht_pos, show ∑' n : ℕ, k ^ 2 * ‖taylorCoeffZero h (n + 1)‖ ^ 2 *
            (2 * (n + 1 : ℝ) * t ^ (2 * n + 1)) = k ^ 2 * ∑' n : ℕ,
            ‖taylorCoeffZero h (n + 1)‖ ^ 2 * (2 * (n + 1 : ℝ) * t ^ (2 * n + 1)) by
          rw [← tsum_mul_left]; congr 1 with n; ring, hrew h ht_pos]
        linarith
  simpa only [r, pow_mul, Real.sq_sqrt hρ0, mul_assoc, tsum_mul_left] using hint

/-- General Cauchy–Schwarz majorant bound under derivative domination (no boundedness of `h`). -/
theorem tsum_norm_taylorCoeffZero_mul_pow_le_sqrt_of_norm_deriv_le {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {k : ℝ} (hk : 0 ≤ k) (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1) ≤
      k * Real.sqrt (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (n + 1)) *
        Real.sqrt (ρ / (1 - ρ)) := by
  have hgsumm : Summable (fun n : ℕ ↦ ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)) :=
    (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hg hρ0 hρ1).comp_injective
      (add_left_injective 1)
  have hgeom_val : ∑' n : ℕ, ρ ^ (n + 1) = ρ / (1 - ρ) := by
    simpa [pow_one] using tsum_geom_shift hρ0 hρ1 1
  have hlim_le : ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1) ≤
      Real.sqrt (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ ^ 2 * ρ ^ (n + 1)) *
        Real.sqrt (ρ / (1 - ρ)) := by
    refine le_of_tendsto hgsumm.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun n ↦ ‖taylorCoeffZero g (n + 1)‖ * Real.sqrt (ρ ^ (n + 1)))
      (fun n ↦ Real.sqrt (ρ ^ (n + 1)))
    simp_rw [mul_assoc, mul_pow, Real.mul_self_sqrt (pow_nonneg hρ0 _),
      Real.sq_sqrt (pow_nonneg hρ0 _)] at hcs
    have hsq := Real.sqrt_le_sqrt <| hcs.trans (mul_le_mul
      ((summable_norm_taylorCoeffZero_sq_mul_pow_succ hg hρ0 hρ1).sum_le_tsum (Finset.range N)
        fun _ _ ↦ by positivity)
      (hgeom_val ▸ ((summable_geometric_of_lt_one hρ0 hρ1).comp_injective
        (add_left_injective 1)).sum_le_tsum (Finset.range N) fun _ _ ↦ pow_nonneg hρ0 _)
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ0 _) (tsum_nonneg fun _ ↦ by positivity))
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 _)),
      Real.sqrt_mul (tsum_nonneg fun _ ↦ by positivity)] at hsq
  have hsqrt_l2 : Real.sqrt (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ ^ 2 * ρ ^ (n + 1)) ≤
      k * Real.sqrt (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (n + 1)) :=
    (Real.sqrt_le_sqrt
      (tsum_norm_taylorCoeffZero_sq_mul_pow_le_of_norm_deriv_le hh hg hdom hρ0 hρ1)).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk])
  exact hlim_le.trans (mul_le_mul_of_nonneg_right hsqrt_l2 (Real.sqrt_nonneg _))

/-- Majorant bound under derivative domination given a uniform coefficient bound `C` on `h`. -/
theorem tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le_of_coeff_le {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {k C : ℝ} (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    (hcoeff : ∀ n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ≤ C)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1) ≤ k * C * (ρ / (1 - ρ)) := by
  have hh2_le : ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (n + 1) ≤
      C ^ 2 * (ρ / (1 - ρ)) :=
    ((summable_norm_taylorCoeffZero_sq_mul_pow_succ hh hρ0 hρ1).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hcoeff n) 2) (pow_nonneg hρ0 _))
      (((summable_geometric_of_lt_one hρ0 hρ1).comp_injective
        (add_left_injective 1)).mul_left (C ^ 2))).trans_eq
      (by rw [tsum_mul_left, tsum_geom_shift hρ0 hρ1 1, pow_one])
  calc ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1)
      ≤ k * Real.sqrt (∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ρ ^ (n + 1)) *
          Real.sqrt (ρ / (1 - ρ)) :=
        tsum_norm_taylorCoeffZero_mul_pow_le_sqrt_of_norm_deriv_le hh hg hk hdom hρ0 hρ1
    _ ≤ k * Real.sqrt (C ^ 2 * (ρ / (1 - ρ))) * Real.sqrt (ρ / (1 - ρ)) := by gcongr
    _ = k * C * (ρ / (1 - ρ)) := by
        rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC, mul_assoc, mul_assoc,
          Real.mul_self_sqrt (div_nonneg hρ0 (sub_nonneg.mpr hρ1.le)), ← mul_assoc]

/-- Bounded-analytic Cauchy–Schwarz majorant bound under derivative domination:
`∑' n, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1) ≤ k * (1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ))`. -/
theorem tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {k : ℝ} (hk : 0 ≤ k) (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * ρ ^ (n + 1) ≤
      k * (1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ)) := by
  have h1h0_nn : 0 ≤ 1 - ‖h 0‖ ^ 2 := by
    have := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
    nlinarith [norm_nonneg (h 0)]
  exact tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le_of_coeff_le hh hg hk h1h0_nn hdom
    (fun n ↦ norm_taylorCoeffZero_le_one_sub_norm_sq hh hmaps (Nat.succ_pos n)) hρ0 hρ1

end DerivativeDomination

/-! ### 6. Quasi-subordination, holomorphic factorization, and derivative Bohr inequality -/

section QuasiSubordinationAndDerivativeBohr

/-- **Quasi-subordination** $f \prec_q g$ on `Metric.ball (0 : ℂ) 1`: there exist holomorphic
$\psi : B(0, 1) \to \overline{B(0, 1)}$ and a Schwarz map $\omega \in \Omega$ with
$f(z) = \psi(z) g(\omega(z))$ on `Metric.ball (0 : ℂ) 1`. -/
def IsQuasiSubordinate (f g : ℂ → ℂ) : Prop :=
  ∃ ψ ω : ℂ → ℂ,
    DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧
    MapsTo ψ (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
    IsSchwarzMap ω ∧
    EqOn f (fun z ↦ ψ z * g (ω z)) (ball (0 : ℂ) 1)

/-- Definitional characterization of `Complex.IsQuasiSubordinate`. -/
@[simp, grind =]
theorem isQuasiSubordinate_iff {f g : ℂ → ℂ} :
    IsQuasiSubordinate f g ↔
      ∃ ψ ω : ℂ → ℂ,
        DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧
        MapsTo ψ (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
        IsSchwarzMap ω ∧
        EqOn f (fun z ↦ ψ z * g (ω z)) (ball (0 : ℂ) 1) := Iff.rfl

/-- Reflexivity of `Complex.IsQuasiSubordinate`. -/
theorem IsQuasiSubordinate.refl (f : ℂ → ℂ) : IsQuasiSubordinate f f :=
  ⟨fun _ ↦ 1, id, differentiableOn_const 1, fun _ _ ↦ by simp, isSchwarzMap_id, fun _ _ ↦ by simp⟩

/-- Transitivity of `Complex.IsQuasiSubordinate`. -/
theorem IsQuasiSubordinate.trans {f g h : ℂ → ℂ}
    (hfg : IsQuasiSubordinate f g) (hgh : IsQuasiSubordinate g h) :
    IsQuasiSubordinate f h := by
  rcases hfg with ⟨ψ₁, ω₁, hψ₁_diff, hψ₁_maps, hω₁, heq₁⟩
  rcases hgh with ⟨ψ₂, ω₂, hψ₂_diff, hψ₂_maps, hω₂, heq₂⟩
  refine ⟨fun z ↦ ψ₁ z * ψ₂ (ω₁ z), ω₂ ∘ ω₁,
    hψ₁_diff.mul (hψ₂_diff.comp hω₁.differentiableOn hω₁.mapsTo), fun z hz ↦ ?_, hω₂.comp hω₁,
    fun z hz ↦ by
      dsimp only [Function.comp_apply]; rw [heq₁ hz]; dsimp only
      rw [heq₂ (hω₁.mapsTo hz), mul_assoc]⟩
  rw [mem_closedBall_zero_iff, norm_mul]
  exact (mul_le_mul (mem_closedBall_zero_iff.mp (hψ₁_maps hz))
    (mem_closedBall_zero_iff.mp (hψ₂_maps (hω₁.mapsTo hz))) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

/-- Every Lindelöf subordination `f ≺ g` is a quasi-subordination `f ≺_q g`. -/
theorem IsSubordinate.isQuasiSubordinate {f g : ℂ → ℂ} (h : IsSubordinate f g) :
    IsQuasiSubordinate f g := by
  rw [isSubordinate_iff] at h; rcases h with ⟨ω, hω, heq⟩
  exact ⟨fun _ ↦ 1, ω, differentiableOn_const 1, fun _ _ ↦ by simp, hω,
    fun z hz ↦ by simpa using heq hz⟩

/-- Equivalent formulation of `Complex.IsQuasiSubordinate` with `ω` mapping into `closedBall 0 1`.
-/
theorem isQuasiSubordinate_iff_exists_closedBall {f g : ℂ → ℂ} :
    IsQuasiSubordinate f g ↔
      ∃ ψ ω : ℂ → ℂ,
        DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧ MapsTo ψ (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
        DifferentiableOn ℂ ω (ball (0 : ℂ) 1) ∧ MapsTo ω (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
        ω 0 = 0 ∧ EqOn f (fun z ↦ ψ z * g (ω z)) (ball (0 : ℂ) 1) := by
  refine ⟨fun ⟨ψ, ω, hψd, hψm, hω, heq⟩ ↦ ⟨ψ, ω, hψd, hψm, hω.differentiableOn,
    hω.mapsTo.mono_right ball_subset_closedBall, hω.map_zero, heq⟩,
    fun ⟨ψ, ω, hψd, hψm, hωd, hωm, hω0, heq⟩ ↦ ⟨ψ, ω, hψd, hψm, isSchwarzMap_iff.mpr
      ⟨hωd, mapsTo_ball_of_mapsTo_closedBall_of_norm_lt_one hωd hωm
        (mem_ball_self one_pos) (by simp [hω0]), hω0⟩, heq⟩⟩

/-- Positive non-vacuity witness: `0` is quasi-subordinate to every function. -/
theorem isQuasiSubordinate_zero (g : ℂ → ℂ) : IsQuasiSubordinate (fun _ ↦ 0) g :=
  ⟨fun _ ↦ 0, id, differentiableOn_const 0, fun _ _ ↦ by simp, isSchwarzMap_id, fun _ _ ↦ by simp⟩

/-- Negative non-tautology witness: the constant `1` is not quasi-subordinate to `0`. -/
theorem not_isQuasiSubordinate_const_one_zero : ¬ IsQuasiSubordinate (fun _ ↦ 1) (fun _ ↦ 0) := by
  rintro ⟨ψ, ω, -, -, -, heq⟩; have h0 := heq (mem_ball_self one_pos); simp at h0

/-- **Holomorphic factorization under pointwise domination**: if `F, G` are holomorphic on
`Metric.ball (0 : ℂ) 1` and `‖F z‖ ≤ ‖G z‖` there, then there exists a holomorphic map
`ψ : B(0, 1) → closedBall 0 1` such that `F z = ψ z * G z` on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_holomorphic_mul_eqOn_of_norm_le {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hG : DifferentiableOn ℂ G (ball (0 : ℂ) 1))
    (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ ‖G z‖) :
    ∃ ψ : ℂ → ℂ,
      DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) ∧
      MapsTo ψ (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) ∧
      EqOn F (fun z ↦ ψ z * G z) (ball (0 : ℂ) 1) := by
  by_cases hG0 : ∀ z ∈ ball (0 : ℂ) 1, G z = 0
  · refine ⟨fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ by simp, fun z hz ↦ ?_⟩
    have hFz : ‖F z‖ ≤ 0 := by simpa [hG0 z hz] using hdom z hz
    simp [norm_le_zero_iff.mp hFz]
  · push Not at hG0
    obtain ⟨z₀, hz₀_mem, hGz₀⟩ := hG0
    have hG_an : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1) := hG.analyticOnNhd isOpen_ball
    have hne_nhds : ∀ c ∈ ball (0 : ℂ) 1, ∀ᶠ z in 𝓝[≠] c, G z ≠ 0 := fun c hc ↦
      (hG_an c hc).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦
        hGz₀ (hG_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
          (convex_ball (0 : ℂ) 1).isPreconnected hc
          (hzero.filter_mono nhdsWithin_le_nhds).frequently hz₀_mem)
    let q : ℂ → ℂ := fun z ↦ F z / G z
    let ψ : ℂ → ℂ := fun z ↦ limUnder (𝓝[≠] z) q
    have hpt : ∀ c ∈ ball (0 : ℂ) 1,
        DifferentiableWithinAt ℂ ψ (ball (0 : ℂ) 1) c ∧ ψ c ∈ closedBall (0 : ℂ) 1 ∧
          F c = ψ c * G c := by
      intro c hc
      obtain ⟨U, hUc, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hne_nhds c hc)
      obtain ⟨V, hVU, hV_open, hcV⟩ := _root_.mem_nhds_iff.mp hUc
      let s : Set ℂ := V ∩ ball (0 : ℂ) 1
      have hs_open : IsOpen s := hV_open.inter isOpen_ball
      have hs_nhds : s ∈ 𝓝 c := hs_open.mem_nhds ⟨hcV, hc⟩
      have hG_ne_s : ∀ w ∈ s \ {c}, G w ≠ 0 := fun w hw ↦ hU_sub ⟨hVU hw.1.1, hw.2⟩
      have hq_norm_s : ∀ w ∈ s \ {c}, ‖q w‖ ≤ 1 := fun w hw ↦ by
        dsimp only [q]
        rw [norm_div, div_le_one (norm_pos_iff.mpr (hG_ne_s w hw))]; exact hdom w hw.1.2
      have hq_diff : DifferentiableOn ℂ q (s \ {c}) :=
        (hF.mono (sdiff_subset.trans inter_subset_right)).div
          (hG.mono (sdiff_subset.trans inter_subset_right)) hG_ne_s
      have hupd_diff : DifferentiableOn ℂ (Function.update q c (ψ c)) s :=
        Complex.differentiableOn_update_limUnder_of_bddAbove hs_nhds hq_diff
          ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact hq_norm_s w hw⟩
      have heq_s : EqOn ψ (Function.update q c (ψ c)) s := fun z hz ↦ by
        by_cases hzc : z = c
        · subst hzc; simp
        · rw [Function.update_of_ne hzc]
          exact ((hq_diff.continuousOn.continuousAt
            ((hs_open.sdiff isClosed_singleton).mem_nhds ⟨hz, hzc⟩)).tendsto.mono_left
              nhdsWithin_le_nhds).limUnder_eq
      have htend_q : Tendsto q (𝓝[≠] c) (𝓝 (ψ c)) :=
        continuousAt_update_same.mp (hupd_diff.continuousOn.continuousAt hs_nhds)
      have hsdiff_mem : s \ {c} ∈ 𝓝[≠] c :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨s, hs_nhds, subset_rfl⟩
      refine ⟨((hupd_diff.differentiableAt hs_nhds).congr_of_eventuallyEq
          (heq_s.eventuallyEq_of_mem hs_nhds)).differentiableWithinAt,
        mem_closedBall_zero_iff.mpr (le_of_tendsto htend_q.norm
          (Eventually.mono hsdiff_mem hq_norm_s)),
        tendsto_nhds_unique (((hF.continuousOn.continuousAt
          (isOpen_ball.mem_nhds hc)).tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Eventually.mono hsdiff_mem fun w hw ↦ (div_mul_cancel₀ (F w) (hG_ne_s w hw)).symm))
          (htend_q.mul ((hG.continuousOn.continuousAt
            (isOpen_ball.mem_nhds hc)).tendsto.mono_left nhdsWithin_le_nhds))⟩
    exact ⟨ψ, fun c hc ↦ (hpt c hc).1, fun c hc ↦ (hpt c hc).2.1, fun c hc ↦ (hpt c hc).2.2⟩

/-- Pointwise domination `‖F z‖ ≤ ‖G z‖` on `Metric.ball (0 : ℂ) 1` implies `F ≺_q G`. -/
theorem isQuasiSubordinate_of_norm_le {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hG : DifferentiableOn ℂ G (ball (0 : ℂ) 1))
    (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ ‖G z‖) :
    IsQuasiSubordinate F G := by
  obtain ⟨ψ, hψ_diff, hψ_maps, heq⟩ := exists_holomorphic_mul_eqOn_of_norm_le hF hG hdom
  exact ⟨ψ, id, hψ_diff, hψ_maps, isSchwarzMap_id, heq⟩

/-- **Majorization Bohr inequality** on `0 ≤ ρ ≤ 1 / 3`: if `F, G` are holomorphic on
`Metric.ball (0 : ℂ) 1` and `‖F z‖ ≤ ‖G z‖` there, then
`∑' n, ‖taylorCoeffZero F n‖ * ρ ^ n ≤ ∑' n, ‖taylorCoeffZero G n‖ * ρ ^ n`. -/
theorem tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_le {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hG : DifferentiableOn ℂ G (ball (0 : ℂ) 1))
    (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ ‖G z‖)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 3) :
    ∑' n : ℕ, ‖taylorCoeffZero F n‖ * ρ ^ n ≤ ∑' n : ℕ, ‖taylorCoeffZero G n‖ * ρ ^ n := by
  have hρ1 : ρ < 1 := by linarith
  obtain ⟨ψ, hψ_diff, hψ_maps, heq⟩ := exists_holomorphic_mul_eqOn_of_norm_le hF hG hdom
  have hψ_abs : Summable (fun n : ℕ ↦ ‖‖taylorCoeffZero ψ n‖ * ρ ^ n‖) := by
    simpa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 _))] using
      summable_norm_taylorCoeffZero_mul_pow_of_nonneg hψ_diff hρ0 hρ1
  have hG_abs : Summable (fun n : ℕ ↦ ‖‖taylorCoeffZero G n‖ * ρ ^ n‖) := by
    simpa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 _))] using
      summable_norm_taylorCoeffZero_mul_pow_of_nonneg hG hρ0 hρ1
  have hprod_le : ∑' n : ℕ, ‖taylorCoeffZero F n‖ * ρ ^ n ≤
      (∑' n : ℕ, ‖taylorCoeffZero ψ n‖ * ρ ^ n) * (∑' n : ℕ, ‖taylorCoeffZero G n‖ * ρ ^ n) := by
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hψ_abs hG_abs]
    refine (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hF hρ0 hρ1).tsum_le_tsum (fun n ↦ ?_)
      (hasSum_sum_range_mul_of_summable_norm hψ_abs hG_abs).summable
    have hmul : (fun z ↦ ψ z * G z) = ψ * G := rfl
    rw [taylorCoeffZero_congr_on_ball heq n, hmul, taylorCoeffZero_mul hψ_diff hG]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hρ0 n)).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [norm_mul, show ρ ^ n = ρ ^ k * ρ ^ (n - k) by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]
    ring
  exact hprod_le.trans (mul_le_of_le_one_left (tsum_nonneg fun _ ↦ by positivity)
    (bohr_inequality_one_third hψ_diff hψ_maps hρ0 hρ))

/-- Under `‖deriv g z‖ ≤ k * ‖z * deriv h z‖` on `Metric.ball (0 : ℂ) 1`, `taylorCoeffZero g 1 = 0`.
-/
theorem taylorCoeffZero_one_eq_zero_of_norm_deriv_le_mul_norm {h g : ℂ → ℂ}
    {k : ℝ} (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖z * deriv h z‖) :
    taylorCoeffZero g 1 = 0 := by
  have h0 := hdom 0 (mem_ball_self one_pos)
  rw [zero_mul, norm_zero, mul_zero] at h0; rw [taylorCoeffZero_one]; exact norm_le_zero_iff.mp h0

/-- **Liu–Ponnusamy–Wang derivative Bohr inequality**: if `h, g` are holomorphic on
`Metric.ball (0 : ℂ) 1`, `0 ≤ k`, and `‖deriv g z‖ ≤ k * ‖z * deriv h z‖` there, then for
`0 ≤ ρ ≤ 1 / 3`,
`∑' n, ((n + 1 : ℝ) * ‖b_{n+1}‖ * ρ ^ n) ≤ k * ∑' n, ((n + 1 : ℝ) * ‖a_{n+1}‖ * ρ ^ (n + 1))`. -/
theorem tsum_nat_mul_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le_mul_norm {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {k : ℝ} (hk : 0 ≤ k) (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖z * deriv h z‖)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 3) :
    ∑' n : ℕ, ((n + 1 : ℝ) * ‖taylorCoeffZero g (n + 1)‖ * ρ ^ n) ≤
      k * ∑' n : ℕ, ((n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ * ρ ^ (n + 1)) := by
  let G : ℂ → ℂ := fun z ↦ (k : ℂ) * (z * deriv h z)
  have hh'_diff : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1) := hh.deriv isOpen_ball
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    (differentiableOn_id.mul hh'_diff).const_mul (k : ℂ)
  have hmaj := tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_le (hg.deriv isOpen_ball) hG_diff
    (fun z hz ↦ by dsimp only [G]; rw [norm_mul, Complex.norm_of_nonneg hk]; exact hdom z hz)
    hρ0 hρ
  rw [show ∑' n : ℕ, ‖taylorCoeffZero (deriv g) n‖ * ρ ^ n =
      ∑' n : ℕ, ((n + 1 : ℝ) * ‖taylorCoeffZero g (n + 1)‖ * ρ ^ n) by
        congr 1 with n; rw [taylorCoeffZero_deriv, norm_mul, Complex.norm_natCast]; push_cast; rfl,
    show ∑' n : ℕ, ‖taylorCoeffZero G n‖ * ρ ^ n =
      k * ∑' n : ℕ, ((n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ * ρ ^ (n + 1)) by
        rw [(summable_norm_taylorCoeffZero_mul_pow_of_nonneg
          hG_diff hρ0 (by linarith)).tsum_eq_zero_add,
          show taylorCoeffZero G 0 = 0 by
            dsimp only [G]; rw [taylorCoeffZero_const_mul, taylorCoeffZero_id_mul_zero, mul_zero],
          norm_zero, zero_mul, zero_add, ← tsum_mul_left]
        congr 1 with n; dsimp only [G]
        rw [taylorCoeffZero_const_mul, taylorCoeffZero_id_mul_succ hh'_diff, taylorCoeffZero_deriv,
          norm_mul, norm_mul, Complex.norm_of_nonneg hk, Complex.norm_natCast]
        push_cast; ring] at hmaj
  exact hmaj

/-- **Integrated Liu–Ponnusamy–Wang tail bound**: under `MapsTo h (ball 0 1) (closedBall 0 1)` and
`‖deriv g z‖ ≤ k * ‖z * deriv h z‖` on `Metric.ball (0 : ℂ) 1`, for every `0 ≤ ρ ≤ 1 / 3`,
`∑' n, ‖b_{n+2}‖ * ρ ^ (n + 2) ≤ k * (1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ) + Real.log (1 - ρ))`. -/
theorem tsum_norm_taylorCoeffZero_succ_succ_mul_pow_le_of_norm_deriv_le_mul_norm {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {k : ℝ} (hk : 0 ≤ k) (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖z * deriv h z‖)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 3) :
    ∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * ρ ^ (n + 2) ≤
      k * (1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ) + Real.log (1 - ρ)) := by
  have hρ1 : ρ < 1 := by linarith
  have hb1 := taylorCoeffZero_one_eq_zero_of_norm_deriv_le_mul_norm hdom
  let F : ℕ → ℝ → ℝ := fun n x ↦ (n + 2 : ℝ) * ‖taylorCoeffZero g (n + 2)‖ * x ^ (n + 1)
  have hA_summ : Summable (fun n : ℕ ↦ (n + 2 : ℝ) * ‖taylorCoeffZero g (n + 2)‖ * ρ ^ (n + 1)) :=
    ((summable_norm_taylorCoeffZero_mul_pow_of_nonneg (hg.deriv isOpen_ball) hρ0 hρ1).comp_injective
      (add_left_injective 1)).congr fun _ ↦ by
        simp only [Function.comp_apply, taylorCoeffZero_deriv, norm_mul, Complex.norm_natCast]
        push_cast; ring
  obtain ⟨hF_int, hF_eq⟩ := hasSum_intervalIntegral_of_le (a := F) hρ0
    (fun _ ↦ by dsimp only [F]; fun_prop)
    (fun _ _ hx ↦ by dsimp only [F]; have := hx.1; positivity)
    (fun _ _ hx ↦ by dsimp only [F]; have := hx.1; gcongr; exact hx.2) hA_summ
  have hF_eval : ∀ n : ℕ, ∫ x in (0 : ℝ)..ρ, F n x = ‖taylorCoeffZero g (n + 2)‖ * ρ ^ (n + 2) :=
    fun n ↦ by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) ρ,
          HasDerivAt (fun t : ℝ ↦ ‖taylorCoeffZero g (n + 2)‖ * t ^ (n + 2)) (F n x) x :=
        fun x _ ↦ ((hasDerivAt_pow (n + 2) x).const_mul _).congr_deriv (by
          dsimp only [F]; rw [show n + 2 - 1 = n + 1 by omega]; push_cast; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by dsimp only [F]; fun_prop : Continuous (F n)).intervalIntegrable 0 ρ),
        zero_pow (Nat.succ_ne_zero _), mul_zero, sub_zero]
  have hpt : ∀ x ∈ Icc 0 ρ, ∑' n, F n x ≤ k * (1 - ‖h 0‖ ^ 2) * (x / (1 - x) ^ 2) := fun x hx ↦ by
    have hx1 : x < 1 := by linarith [hx.2]
    have hgsumm_x : Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ‖taylorCoeffZero g (n + 1)‖ * x ^ n) :=
      (summable_norm_taylorCoeffZero_mul_pow_of_nonneg
        (hg.deriv isOpen_ball) hx.1 hx1).congr fun _ ↦ by
        rw [taylorCoeffZero_deriv, norm_mul, Complex.norm_natCast]; push_cast; rfl
    have hhsumm_x :
        Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ * x ^ (n + 1)) :=
      ((summable_norm_taylorCoeffZero_mul_pow_of_nonneg
        (hh.deriv isOpen_ball) hx.1 hx1).mul_right x).congr
        fun _ ↦ by
          rw [taylorCoeffZero_deriv, norm_mul, Complex.norm_natCast, pow_succ]; push_cast; ring
    have hlhs_shift :
        ∑' n, F n x = ∑' n : ℕ, ((n + 1 : ℝ) * ‖taylorCoeffZero g (n + 1)‖ * x ^ n) := by
      rw [hgsumm_x.tsum_eq_zero_add, hb1, norm_zero, mul_zero, zero_mul, zero_add]
      congr 1 with n; dsimp only [F]; push_cast; ring
    have hgeom_deriv : HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * x ^ (n + 1)) (x / (1 - x) ^ 2) := by
      have hhas : HasSum (fun n : ℕ ↦ (n : ℝ) * x ^ n) (x / (1 - x) ^ 2) :=
        hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hx.1]; exact hx1)
      have hshift : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * x ^ (n + 1)) (x / (1 - x) ^ 2) := by
        rw [← sub_zero (x / (1 - x) ^ 2),
          show (0 : ℝ) = ∑ i ∈ Finset.range 1, (i : ℝ) * x ^ i by simp]
        exact (hasSum_nat_add_iff' 1).mpr hhas
      exact hshift.congr_fun fun _ ↦ by simp only [Nat.cast_add, Nat.cast_one]
    have hrhs_bound : ∑' n : ℕ, ((n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ * x ^ (n + 1)) ≤
        (1 - ‖h 0‖ ^ 2) * (x / (1 - x) ^ 2) := by
      rw [← hgeom_deriv.tsum_eq, ← tsum_mul_left]
      refine hhsumm_x.tsum_le_tsum (fun n ↦ ?_) (hgeom_deriv.summable.mul_left _)
      have hw := norm_taylorCoeffZero_le_one_sub_norm_sq hh hmaps (Nat.succ_pos n)
      calc (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ * x ^ (n + 1)
          ≤ (n + 1 : ℝ) * (1 - ‖h 0‖ ^ 2) * x ^ (n + 1) := by have := hx.1; gcongr
        _ = (1 - ‖h 0‖ ^ 2) * ((n + 1 : ℝ) * x ^ (n + 1)) := by ring
    rw [hlhs_shift]
    calc ∑' n : ℕ, ((n + 1 : ℝ) * ‖taylorCoeffZero g (n + 1)‖ * x ^ n)
        ≤ k * ∑' n : ℕ, ((n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ * x ^ (n + 1)) :=
          tsum_nat_mul_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le_mul_norm
            hh hg hk hdom hx.1 (hx.2.trans hρ)
      _ ≤ k * ((1 - ‖h 0‖ ^ 2) * (x / (1 - x) ^ 2)) := mul_le_mul_of_nonneg_left hrhs_bound hk
      _ = _ := by ring
  have hcont_rat : ContinuousOn (fun x : ℝ ↦ x / (1 - x) ^ 2) (uIcc 0 ρ) := by
    rw [uIcc_of_le hρ0]
    exact continuousOn_id.div ((continuousOn_const.sub continuousOn_id).pow 2) fun x hx ↦
      pow_ne_zero 2 (sub_ne_zero.mpr (by linarith [hx.2]))
  have hrhs_eval : ∫ x in (0 : ℝ)..ρ, k * (1 - ‖h 0‖ ^ 2) * (x / (1 - x) ^ 2) =
      k * (1 - ‖h 0‖ ^ 2) * (ρ / (1 - ρ) + Real.log (1 - ρ)) := by
    rw [intervalIntegral.integral_const_mul]; congr 1
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) ρ,
        HasDerivAt (fun t : ℝ ↦ t / (1 - t) + Real.log (1 - t)) (x / (1 - x) ^ 2) x := fun x hx ↦ by
      rw [uIcc_of_le hρ0] at hx
      have h1x_ne : 1 - x ≠ 0 := sub_ne_zero.mpr (by linarith [hx.2])
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
      refine (((hasDerivAt_id x).fun_div hlin h1x_ne).add (hlin.log h1x_ne)).congr_deriv ?_
      simp only [id_eq]; field_simp [h1x_ne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_rat.intervalIntegrable]; simp
  rw [show ∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * ρ ^ (n + 2) = ∫ x in (0 : ℝ)..ρ, ∑' n, F n x by
      rw [← hF_eq]; congr 1 with n; exact (hF_eval n).symm, ← hrhs_eval]
  exact intervalIntegral.integral_mono_on hρ0 hF_int
    (continuousOn_const.mul hcont_rat).intervalIntegrable hpt

end QuasiSubordinationAndDerivativeBohr

end Complex
