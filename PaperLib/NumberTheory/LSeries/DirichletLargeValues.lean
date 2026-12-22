module

public import PaperLib.NumberTheory.LSeries.DirichletConvexity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
import PaperLib.NumberTheory.LFunctions.InghamContour
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Gaussian Halász–Montgomery Duality and Convexity-Absorption Large-Values Estimates

This module establishes, under standard Lean axioms:
1. Integrability of Gaussian-damped critical-line powers of Dirichlet $L$-functions
  (`PaperLib.DirichletCharacter.integrable_exp_neg_quarter_sq_mul_norm_LFunction_pow`) and Gaussian
  sum
   bounds over `1`-separated point sets (`PaperLib.DirichletCharacter.sum_sep_exp_neg_div_le`).
2. The Gaussian-smoothed Halász–Montgomery duality inequality for dyadic Dirichlet polynomials
   twisted by Dirichlet characters modulo `l`
   (`PaperLib.DirichletCharacter.halasz_duality_dirGaussKernel`).
3. The convexity-absorption Halász–Montgomery large-values estimate
   (`PaperLib.DirichletCharacter.exists_large_values_convexity_le`).

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Real MeasureTheory Filter Topology Set DirichletCharacter PaperLib

namespace PaperLib.DirichletCharacter

/-! ### Section 1: Gaussian Mellin kernel and critical-line contour shift -/

private lemma gaussian_mellin_inv (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    (1 / (2 * (Real.sqrt π : ℂ))) *
      ∫ v : ℝ, Complex.exp (((σ : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
        (x : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I)) =
      Complex.exp (-((Real.log x : ℂ) ^ 2)) := by
  set c : ℝ := 2 * Real.log x - σ
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hfun : (fun v : ℝ ↦ Complex.exp (((σ : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
      (x : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I))) =
      fun v : ℝ ↦ Complex.exp (-((Real.log x : ℂ) ^ 2)) *
        Complex.exp (-(1 / 4 : ℂ) * ((v : ℂ) + (c : ℂ) * I) ^ 2) := by
    ext v
    rw [Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; simp only [c, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring_nf; simp only [Complex.I_sq]; ring
  rw [hfun, integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (b := (1 / 4 : ℂ)) (by simp) c]
  have hsqrt : ((π : ℂ) / (1 / 4 : ℂ)) ^ (1 / 2 : ℂ) = 2 * (Real.sqrt π : ℂ) := by
    rw [show (π : ℂ) / (1 / 4 : ℂ) = ((4 * π : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    push_cast; ring
  have h2pi : (2 * (Real.sqrt π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
  rw [hsqrt]; field_simp [h2pi]

private noncomputable def gaussWeight (M n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.exp (-((Real.log ((n : ℝ) / M)) ^ 2))

private lemma gaussWeight_nonneg (M n : ℕ) : 0 ≤ gaussWeight M n := by
  dsimp only [gaussWeight]; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

private lemma summable_gaussWeight (M : ℕ) (hM : 1 ≤ M) : Summable (gaussWeight M) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set K : ℕ := ⌈Real.exp 2 * (M : ℝ)⌉₊
  have hdom : Summable (fun n : ℕ ↦ (M : ℝ) ^ 2 / (n : ℝ) ^ 2) :=
    ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left ((M : ℝ) ^ 2)).congr fun n ↦ by
      rw [div_eq_mul_inv]
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ ↦ (M : ℝ) ^ 2 / (n : ℝ) ^ 2) hdom ?_
  filter_upwards [Filter.eventually_ge_atTop (max K 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right K 1).trans hn
  have hnK : Real.exp 2 * (M : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left K 1).trans hn))
  have hlog : 2 ≤ Real.log ((n : ℝ) / M) := by
    rw [Real.le_log_iff_exp_le (div_pos (Nat.cast_pos.mpr hn1) hMpos), le_div_iff₀ hMpos]
    exact hnK
  have hsq : 2 * Real.log ((n : ℝ) / M) ≤ (Real.log ((n : ℝ) / M)) ^ 2 := by nlinarith
  have hn0 : n ≠ 0 := by omega
  rw [Real.norm_of_nonneg (gaussWeight_nonneg M n), gaussWeight]
  simp only [hn0, ↓reduceIte]
  calc Real.exp (-((Real.log ((n : ℝ) / M)) ^ 2))
      ≤ Real.exp (-(2 * Real.log ((n : ℝ) / M))) := Real.exp_le_exp.mpr (by linarith)
    _ = ((n : ℝ) / M) ^ (-2 : ℝ) := by
        rw [Real.rpow_def_of_pos (div_pos (Nat.cast_pos.mpr hn1) hMpos)]; congr 1; ring
    _ = (M : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
          mul_inv, inv_div]; ring

private noncomputable def dirGaussKernel {l : ℕ} (M : ℕ) (ψ : DirichletCharacter ℂ l)
    (w : ℂ) : ℂ :=
  ∑' n : ℕ, (gaussWeight M n : ℂ) * ψ n * (n : ℂ) ^ (-w)

private lemma norm_nat_cpow_eq_rpow_re {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]

private lemma exp_le_three_halves {x : ℝ} (hx : x ≤ 1 / 4) : Real.exp x ≤ 3 / 2 := by
  have h := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num) (n := 2) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h1 := (abs_sub_le_iff.mp h).1; norm_num at h1
  exact (Real.exp_le_exp.mpr hx).trans (by linarith)

private lemma rpow_mul_exp_neg_quarter_sq_le (B y : ℝ) :
    (1 + |y|) ^ B * Real.exp (-(y ^ 2 / 4)) ≤
      ((⌈B⌉₊.factorial : ℝ) * Real.exp 3) * Real.exp (-(1 / 8) * y ^ 2) := by
  set k : ℕ := ⌈B⌉₊
  have h1 : (1 + |y|) ^ B ≤ (1 + |y|) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (Nat.le_ceil B)
  have h2 : (1 + |y|) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + |y|) :=
    ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
      (Real.pow_div_factorial_le_exp (1 + |y|) (by positivity) k)).trans_eq (mul_comm _ _)
  have hq : 1 + |y| + -(y ^ 2 / 4) ≤ 3 + -(1 / 8) * y ^ 2 := by
    have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y; nlinarith [sq_nonneg (|y| - 4)]
  calc (1 + |y|) ^ B * Real.exp (-(y ^ 2 / 4))
      ≤ (k.factorial : ℝ) * Real.exp (1 + |y|) * Real.exp (-(y ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * Real.exp (1 + |y| + -(y ^ 2 / 4)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ (k.factorial : ℝ) * Real.exp (3 + -(1 / 8) * y ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by positivity)
    _ = ((k.factorial : ℝ) * Real.exp 3) * Real.exp (-(1 / 8) * y ^ 2) := by
        rw [Real.exp_add, mul_assoc]

private lemma integrable_rpow_mul_exp_neg_quarter_sq (B : ℝ) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ B * Real.exp (-(y ^ 2 / 4))) := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul
    ((⌈B⌉₊.factorial : ℝ) * Real.exp 3)).mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul ?_ (by fun_prop))
    exact Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl (by linarith [abs_nonneg y])
  · rw [Real.norm_of_nonneg (by positivity)]; exact rpow_mul_exp_neg_quarter_sq_le B y

private lemma dirGaussKernel_eq_vertical_integral {l : ℕ} [NeZero l] {M : ℕ} (hM : 1 ≤ M)
    (ψ : DirichletCharacter ℂ l) {w : ℂ} (hw : 0 ≤ w.re) :
    dirGaussKernel M ψ w = (1 / (2 * (Real.sqrt π : ℂ))) *
      ∫ v : ℝ, Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        ψ.LFunction (((2 : ℂ) + (v : ℂ) * I) + w) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set F : ℕ → ℝ → ℂ := fun n v ↦
    if n = 0 then 0 else Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
      (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) * ψ n *
      (n : ℂ) ^ (-(((2 : ℂ) + (v : ℂ) * I) + w))
  have hnormF : ∀ n : ℕ, ∀ v : ℝ, ‖F n v‖ ≤
      if n = 0 then 0 else (M : ℝ) ^ 2 / (n : ℝ) ^ 2 * Real.exp (1 - v ^ 2 / 4) := fun n v ↦ by
    dsimp only [F]; split_ifs with hn
    · simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hre : (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4).re = 1 - v ^ 2 / 4 := by
        simp [sq, Complex.mul_re]; ring
      have hnpow : (n : ℝ) ^ (-(2 + w.re)) ≤ (n : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, hre,
        norm_nat_cpow_eq_rpow_re hM, norm_nat_cpow_eq_rpow_re hn1,
        show ((2 : ℂ) + (v : ℂ) * I).re = 2 by simp,
        show (-(((2 : ℂ) + (v : ℂ) * I) + w)).re = -(2 + w.re) by simp, Real.rpow_two]
      calc Real.exp (1 - v ^ 2 / 4) * (M : ℝ) ^ 2 * ‖ψ n‖ * (n : ℝ) ^ (-(2 + w.re))
          ≤ Real.exp (1 - v ^ 2 / 4) * (M : ℝ) ^ 2 * 1 * (n : ℝ) ^ (-2 : ℝ) := by
            gcongr; exact ψ.norm_le_one _
        _ = (M : ℝ) ^ 2 / (n : ℝ) ^ 2 * Real.exp (1 - v ^ 2 / 4) := by
            rw [Real.rpow_neg hn_pos.le, Real.rpow_two]; ring
  have hexp_int : Integrable (fun v : ℝ ↦ Real.exp (1 - v ^ 2 / 4)) := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (Real.exp 1)
    exact h.congr
      (Filter.Eventually.of_forall fun v ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    by_cases hn : n = 0
    · simp [F, hn]
    · refine (hexp_int.const_mul ((M : ℝ) ^ 2 / (n : ℝ) ^ 2)).mono' ?_
        (Filter.Eventually.of_forall fun v ↦ by simpa [hn] using hnormF n v)
      have hFeq : F n = fun v : ℝ ↦ Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
          (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) * ψ n *
          (n : ℂ) ^ (-(((2 : ℂ) + (v : ℂ) * I) + w)) :=
        funext fun v ↦ by simp only [F, hn, ↓reduceIte]
      rw [hFeq]
      refine Continuous.aestronglyMeasurable ?_
      have hnc : Continuous (fun v : ℝ ↦ (n : ℂ) ^ (-(((2 : ℂ) + (v : ℂ) * I) + w))) :=
        Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hn))
      have hMc : Continuous (fun v : ℝ ↦ (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl hMne)
      exact (((Complex.continuous_exp.comp (by fun_prop)).mul hMc).mul continuous_const).mul hnc
  have hF_sum : Summable (fun n : ℕ ↦ ∫ v : ℝ, ‖F n v‖) := by
    refine (((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left
      ((M : ℝ) ^ 2 * ∫ v : ℝ, Real.exp (1 - v ^ 2 / 4)))).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    by_cases hn : n = 0
    · simp [F, hn]
    · calc ∫ v : ℝ, ‖F n v‖
          ≤ ∫ v : ℝ, (M : ℝ) ^ 2 / (n : ℝ) ^ 2 * Real.exp (1 - v ^ 2 / 4) :=
            integral_mono (hF_int n).norm (hexp_int.const_mul _) fun v ↦ by
              simpa [hn] using hnormF n v
        _ = (M : ℝ) ^ 2 * (∫ v : ℝ, Real.exp (1 - v ^ 2 / 4)) * ((n : ℝ) ^ 2)⁻¹ := by
            rw [integral_const_mul]; ring
  have htsum := (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq
  have hpoint : ∀ v : ℝ, (∑' n : ℕ, F n v) =
      Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) * (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        ψ.LFunction (((2 : ℂ) + (v : ℂ) * I) + w) := fun v ↦ by
    set s : ℂ := ((2 : ℂ) + (v : ℂ) * I) + w
    have hs1 : 1 < s.re := by simp [s]; linarith
    rw [ψ.LFunction_eq_LSeries hs1, LSeries, ← tsum_mul_left]
    congr 1; ext n; dsimp only [F]; split_ifs with hn
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, s, div_eq_mul_inv, ← Complex.cpow_neg]; ring
  have hterm : ∀ n : ℕ, (1 / (2 * (Real.sqrt π : ℂ))) * ∫ v : ℝ, F n v =
      (gaussWeight M n : ℂ) * ψ n * (n : ℂ) ^ (-w) := fun n ↦ by
    by_cases hn : n = 0
    · simp [F, gaussWeight, hn]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hfactor : F n = fun v : ℝ ↦ (ψ n * (n : ℂ) ^ (-w)) *
          (Complex.exp (((2 : ℂ) + (v : ℂ) * I) ^ 2 / 4) *
            (((n : ℝ) / (M : ℝ) : ℝ) : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I))) := by
        ext v; dsimp only [F]; simp only [hn, ↓reduceIte]
        have hdiv : (((n : ℝ) / (M : ℝ) : ℝ) : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) =
            (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) * (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hn_pos hMpos).ne'),
            Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hMne,
            ← Complex.ofReal_log (div_pos hn_pos hMpos).le, Real.log_div hn_pos.ne' hMpos.ne',
            Complex.ofReal_sub, ← Complex.ofReal_natCast n, ← Complex.ofReal_natCast M,
            ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log hMpos.le, ← Complex.exp_add]
          congr 1; ring
        have hpow : (n : ℂ) ^ (-(((2 : ℂ) + (v : ℂ) * I) + w)) =
            (n : ℂ) ^ (-w) * (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) := by
          rw [← Complex.cpow_add _ _ hn_ne]; congr 1; ring
        rw [hdiv, hpow]; ring
      have hgm := gaussian_mellin_inv 2 (div_pos hn_pos hMpos)
      rw [Complex.ofReal_ofNat] at hgm
      rw [hfactor, integral_const_mul, mul_left_comm, hgm]
      dsimp only [gaussWeight]; simp only [hn, ↓reduceIte]
      rw [Complex.ofReal_exp]; push_cast; ring
  dsimp only [dirGaussKernel]
  simp_rw [← hterm, tsum_mul_left, htsum, hpoint]

private lemma norm_LFunctionTrivChar₁_one_le (l : ℕ) [NeZero l] :
    ‖LFunctionTrivChar₁ l 1‖ ≤ 1 := by
  rw [LFunctionTrivChar₁, Function.update_self, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  rw [show (1 : ℂ) - (p : ℂ)⁻¹ = ((1 - (p : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ((inv_le_one₀ (by linarith)).mpr (by linarith)))]
  linarith [inv_pos.mpr (by linarith : (0 : ℝ) < p)]

/-- For every Dirichlet character `ψ` modulo `l`, vertical shift `u : ℝ`, and exponent `k : ℕ`,
the Gaussian-damped critical-line power
`v ↦ Real.exp (-(v ^ 2 / 4)) * ‖ψ.LFunction (1 / 2 + (u + v) * I)‖ ^ k` is integrable on `ℝ`. -/
theorem integrable_exp_neg_quarter_sq_mul_norm_LFunction_pow {l : ℕ} [NeZero l]
    (ψ : DirichletCharacter ℂ l) (u : ℝ) (k : ℕ) :
    Integrable (fun v : ℝ ↦ Real.exp (-(v ^ 2 / 4)) *
      ‖ψ.LFunction ((1 / 2 : ℂ) + ((u + v : ℝ) : ℂ) * Complex.I)‖ ^ k) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_LFunction_half_add_mul_I_all_le zero_lt_one le_rfl
  set M_c : ℝ := C * eulerFactorHalf l * (l : ℝ) ^ (1 / 4 + 1 / 2 : ℝ) * (1 + |u|)
  have hM_nn : 0 ≤ M_c := by have := (eulerFactorHalf_pos l).le; positivity
  have hcont : Continuous (fun v : ℝ ↦ Real.exp (-(v ^ 2 / 4)) *
      ‖ψ.LFunction ((1 / 2 : ℂ) + ((u + v : ℝ) : ℂ) * I)‖ ^ k) := by
    refine (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-(v ^ 2 / 4))).mul ?_
    refine (Continuous.norm ?_).pow k
    refine continuous_iff_continuousAt.mpr fun v ↦ ?_
    have hs1 : (1 / 2 : ℂ) + ((u + v : ℝ) : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    have hc : ContinuousAt (fun y : ℝ ↦ (1 / 2 : ℂ) + ((u + y : ℝ) : ℂ) * I) v := by fun_prop
    exact (differentiableAt_LFunction ψ _ (Or.inl hs1)).continuousAt.comp
      (f := fun y : ℝ ↦ (1 / 2 : ℂ) + ((u + y : ℝ) : ℂ) * I) hc
  refine ((integrable_rpow_mul_exp_neg_quarter_sq (k : ℝ)).const_mul (M_c ^ k)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖ψ.LFunction ((1 / 2 : ℂ) + ((u + v : ℝ) : ℂ) * I)‖ ≤ M_c * (1 + |v|) := by
    have h0 := hbd ψ (u + v)
    have hpow1 : (1 + |u + v|) ^ (1 / 4 + 1 / 2 : ℝ) ≤ (1 + |u + v|) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (u + v)]) (by norm_num)
    rw [Real.rpow_one] at hpow1
    have htri : 1 + |u + v| ≤ (1 + |u|) * (1 + |v|) := by
      have := abs_add_le u v; nlinarith [abs_nonneg u, abs_nonneg v]
    have hef_nn : 0 ≤ eulerFactorHalf l := (eulerFactorHalf_pos l).le
    calc ‖ψ.LFunction ((1 / 2 : ℂ) + ((u + v : ℝ) : ℂ) * I)‖
        ≤ C * eulerFactorHalf l * (l : ℝ) ^ (1 / 4 + 1 / 2 : ℝ) * ((1 + |u|) * (1 + |v|)) :=
          h0.trans (mul_le_mul_of_nonneg_left (hpow1.trans htri) (by positivity))
      _ = M_c * (1 + |v|) := by dsimp only [M_c]; ring
  calc Real.exp (-(v ^ 2 / 4)) * ‖ψ.LFunction ((1 / 2 : ℂ) + ((u + v : ℝ) : ℂ) * I)‖ ^ k
      ≤ Real.exp (-(v ^ 2 / 4)) * (M_c * (1 + |v|)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 k) (Real.exp_pos _).le
    _ = M_c ^ k * ((1 + |v|) ^ (k : ℝ) * Real.exp (-(v ^ 2 / 4))) := by
        rw [mul_pow, Real.rpow_natCast]; ring

private lemma norm_dirGaussKernel_le {l : ℕ} [NeZero l] {M : ℕ} (hM : 1 ≤ M)
    (ψ : DirichletCharacter ℂ l) [Decidable (ψ = 1)] {w : ℂ} (hw0 : 0 ≤ w.re) (hw1 : w.re ≤ 1 / 2) :
    ‖dirGaussKernel M ψ w‖ ≤
      (if ψ = 1 then 3 * (M : ℝ) * Real.exp (-(w.im ^ 2 / 4)) else 0) +
      Real.sqrt (M : ℝ) * ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
        ‖ψ.LFunction ((1 / 2 : ℂ) + ((w.im + v : ℝ) : ℂ) * I)‖ := by
  obtain ⟨Cs, As, Bs, hCs, _, hBs, hstrip⟩ :=
    exists_norm_LFunction_strip_bound_all (1 / 2) 3 (by norm_num)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set a : ℝ := 1 / 2 - w.re
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha_le : a ≤ 1 / 2 := by dsimp [a]; linarith
  have ha2 : a ≤ 2 := by linarith
  set F : ℂ → ℂ := fun z ↦ Complex.exp (z ^ 2 / 4) * (M : ℂ) ^ z * ψ.LFunction (z + w)
  set p : ℂ := 1 - w
  set L_res : ℂ := Complex.exp (p ^ 2 / 4) * (M : ℂ) ^ p * LFunctionTrivChar₁ l 1
  have hF_strip : ∀ x y : ℝ, a ≤ x → x ≤ 2 → |w.im| + 1 ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp 1 * (M : ℝ) ^ 2 * Cs * (l : ℝ) ^ As * (|w.im| + 4) ^ Bs *
          ((1 + |y|) ^ Bs * Real.exp (-(y ^ 2 / 4))) := fun x y hx_lo hx_hi hy ↦ by
    set z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hre1 : 1 / 2 ≤ (z + w).re := by simp [z, a] at hx_lo ⊢; linarith
    have hre2 : (z + w).re ≤ 3 := by simp [z]; linarith
    have him_ge : 1 ≤ |(z + w).im| := by
      have : (z + w).im = y + w.im := by simp [z]
      rw [this]
      have htri := abs_add_le (y + w.im) (-w.im)
      rw [show y + w.im + -w.im = y by ring, abs_neg] at htri; linarith
    have hL_bd : ‖ψ.LFunction (z + w)‖ ≤ Cs * (l : ℝ) ^ As * (|(z + w).im| + 4) ^ Bs := by
      by_cases h1 : ψ = 1
      · subst h1
        have him_ge' : 1 ≤ |z.im + w.im| := by simpa only [Complex.add_im] using him_ge
        have hne1 : z + w ≠ 1 := fun h0 ↦ by
          have h0im := congrArg Complex.im h0
          simp only [Complex.add_im, Complex.one_im] at h0im
          rw [h0im, abs_zero] at him_ge'; linarith
        have hge1 : 1 ≤ ‖z + w - 1‖ := by
          have h1im := Complex.abs_im_le_norm (z + w - 1)
          simp only [Complex.sub_im, Complex.add_im, Complex.one_im, sub_zero] at h1im
          linarith
        have hL1 : (1 : DirichletCharacter ℂ l).LFunction (z + w) =
            LFunctionTrivChar₁ l (z + w) / ((z + w) - 1) := by
          rw [show (1 : DirichletCharacter ℂ l).LFunction = LFunctionTrivChar l from rfl,
            LFunctionTrivChar₁, Function.update_of_ne hne1]; field_simp [sub_ne_zero.mpr hne1]
        rw [hL1, norm_div]
        exact (div_le_self (norm_nonneg _) hge1).trans ((hstrip 1 (z + w) hre1 hre2).2)
      · exact (hstrip ψ (z + w) hre1 hre2).1 h1
    have h1y : |(z + w).im| + 4 ≤ (|w.im| + 4) * (1 + |y|) := by
      have : (z + w).im = y + w.im := by simp [z]
      rw [this]; have := abs_add_le y w.im; nlinarith [abs_nonneg w.im, abs_nonneg y]
    have hexp : ‖Complex.exp (z ^ 2 / 4)‖ ≤ Real.exp 1 * Real.exp (-(y ^ 2 / 4)) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hre : (z ^ 2 / 4).re = (x ^ 2 - y ^ 2) / 4 := by simp [z, sq, Complex.mul_re]
      rw [hre]; nlinarith [sq_le_sq' (by linarith : -2 ≤ x) hx_hi]
    have hMz : ‖(M : ℂ) ^ z‖ ≤ (M : ℝ) ^ 2 := by
      rw [norm_nat_cpow_eq_rpow_re hM, show z.re = x by simp [z], ← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) hx_hi
    dsimp only [F]; rw [norm_mul, norm_mul]
    calc ‖Complex.exp (z ^ 2 / 4)‖ * ‖(M : ℂ) ^ z‖ * ‖ψ.LFunction (z + w)‖
        ≤ (Real.exp 1 * Real.exp (-(y ^ 2 / 4))) * (M : ℝ) ^ 2 *
            (Cs * (l : ℝ) ^ As * ((|w.im| + 4) * (1 + |y|)) ^ Bs) :=
          mul_le_mul (mul_le_mul hexp hMz (norm_nonneg _) (by positivity))
            (hL_bd.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) h1y (by linarith)) (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = Real.exp 1 * (M : ℝ) ^ 2 * Cs * (l : ℝ) ^ As * (|w.im| + 4) ^ Bs *
            ((1 + |y|) ^ Bs * Real.exp (-(y ^ 2 / 4))) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hF_vert : ∀ x : ℝ, a ≤ x → x ≤ 2 → x + w.re ≠ 1 →
      Integrable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) := fun x hx_lo hx_hi hx1 ↦ by
    have hcont : Continuous (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hne1 : (x : ℂ) + (y : ℂ) * I + w ≠ 1 := fun h ↦
          hx1 (by simpa using congrArg Complex.re h)
        have h1 : ContinuousAt (fun v : ℝ ↦ Complex.exp (((x : ℂ) + (v : ℂ) * I) ^ 2 / 4)) y := by
          fun_prop
        have h2 : ContinuousAt (fun v : ℝ ↦ (M : ℂ) ^ ((x : ℂ) + (v : ℂ) * I)) y :=
          (Continuous.const_cpow (by fun_prop) (Or.inl hMne)).continuousAt
        have h3 : ContinuousAt (fun v : ℝ ↦ ψ.LFunction (((x : ℂ) + (v : ℂ) * I) + w)) y := by
          have hc : ContinuousAt (fun v : ℝ ↦ ((x : ℂ) + (v : ℂ) * I) + w) y := by fun_prop
          exact (differentiableAt_LFunction ψ _ (Or.inl hne1)).continuousAt.comp
            (f := fun v : ℝ ↦ ((x : ℂ) + (v : ℂ) * I) + w) hc
        exact (h1.mul h2).mul h3
    set R₀ : ℝ := |w.im| + 1
    obtain ⟨Mc, hMc⟩ :=
      (isCompact_Icc (a := -R₀) (b := R₀)).exists_bound_of_continuousOn hcont.continuousOn
    set Cdom : ℝ := max (Real.exp 1 * (M : ℝ) ^ 2 * Cs * (l : ℝ) ^ As * (|w.im| + 4) ^ Bs)
      (Mc * Real.exp (R₀ ^ 2 / 4))
    refine ((integrable_rpow_mul_exp_neg_quarter_sq Bs).const_mul Cdom).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : R₀ ≤ |y|
    · exact (hF_strip x y hx_lo hx_hi hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hy
      have hym : y ∈ Set.Icc (-R₀) R₀ := abs_le.mp hy.le
      have hbd := hMc y hym
      have h1p : (1 : ℝ) ≤ (1 + |y|) ^ Bs :=
        Real.one_le_rpow (by linarith [abs_nonneg y]) (by linarith)
      have hexpR : Real.exp (-(R₀ ^ 2 / 4)) ≤ Real.exp (-(y ^ 2 / 4)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith [hym.1]) hym.2])
      have hMc_nn : 0 ≤ Mc := (norm_nonneg _).trans hbd
      calc ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ Mc := hbd
        _ = Mc * Real.exp (R₀ ^ 2 / 4) * (1 * Real.exp (-(R₀ ^ 2 / 4))) := by
            rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Cdom * ((1 + |y|) ^ Bs * Real.exp (-(y ^ 2 / 4))) :=
            mul_le_mul (le_max_right _ _)
              (mul_le_mul h1p hexpR (Real.exp_pos _).le (by positivity))
              (by positivity) (by positivity)
  have hint_pos := hF_vert 2 ha2 le_rfl (by linarith)
  have hint_a := hF_vert a le_rfl ha2 (by dsimp [a]; linarith)
  have hhoriz_zero : ∀ σ : ℝ, |σ| = 1 →
      Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..2, F ((x : ℂ) + ((σ * U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun σ hσ ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set Ch : ℝ := (2 - a) * (Real.exp 1 * (M : ℝ) ^ 2 * Cs * (l : ℝ) ^ As * (|w.im| + 4) ^ Bs)
    have htail : Tendsto
        (fun U : ℝ ↦ Ch * (((⌈Bs⌉₊.factorial : ℝ) * Real.exp 3) * Real.exp (-(1 / 8) * U ^ 2)))
        atTop (𝓝 0) := by
      have hlim : Tendsto (fun U : ℝ ↦ Real.exp (-(1 / 8) * U ^ 2)) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num : (0 : ℝ) < 8)))).congr
          fun U ↦ by dsimp only [Function.comp_apply]; congr 1; ring
      simpa using (hlim.const_mul ((⌈Bs⌉₊.factorial : ℝ) * Real.exp 3)).const_mul Ch
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_ge_atTop (|w.im| + 1)] with U hU
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hU0 : 0 ≤ U := by linarith [abs_nonneg w.im]
    have hσU : |σ * U| = U := by rw [abs_mul, hσ, one_mul, abs_of_nonneg hU0]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := 2)
      (C := Real.exp 1 * (M : ℝ) ^ 2 * Cs * (l : ℝ) ^ As * (|w.im| + 4) ^ Bs *
        ((1 + U) ^ Bs * Real.exp (-(U ^ 2 / 4)))) fun x hx ↦ by
        rw [Set.uIoc_of_le ha2] at hx
        have h := hF_strip x (σ * U) hx.1.le hx.2 (by rw [hσU]; exact hU)
        have hsq : (σ * U) ^ 2 = U ^ 2 := by rw [← sq_abs (σ * U), hσU]
        simpa only [hσU, hsq] using h
    have hpow := rpow_mul_exp_neg_quarter_sq_le Bs U
    rw [abs_of_nonneg hU0] at hpow
    refine hbd.trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr ha2)]
    have hrew : Real.exp 1 * (M : ℝ) ^ 2 * Cs * (l : ℝ) ^ As * (|w.im| + 4) ^ Bs *
        ((1 + U) ^ Bs * Real.exp (-(U ^ 2 / 4))) * (2 - a) =
        Ch * ((1 + U) ^ Bs * Real.exp (-(U ^ 2 / 4))) := by dsimp only [Ch]; ring
    rw [hrew]; exact mul_le_mul_of_nonneg_left hpow (by dsimp only [Ch]; positivity)
  have hlim_rect : Tendsto (fun U : ℝ ↦ RiemannZeta.rectInt F a 2 (-U) U) atTop
      (𝓝 (I * (∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)))) := by
    have hbot : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..2, F ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by simpa [neg_one_mul] using hhoriz_zero (-1) (by norm_num)
    have htop : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..2, F ((x : ℂ) + (U : ℂ) * I))
        atTop (𝓝 0) := by simpa [one_mul] using hhoriz_zero 1 (by norm_num)
    have hright :=
      (intervalIntegral_tendsto_integral hint_pos tendsto_neg_atTop_atBot tendsto_id).const_mul I
    have hleft :=
      (intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id).const_mul I
    simpa only [RiemannZeta.rectInt_def, Complex.ofReal_ofNat, Complex.ofReal_neg,
      sub_zero, zero_add, id_eq] using ((hbot.sub htop).add hright).sub hleft
  have hrect_val : ∀ U : ℝ, |w.im| + 1 ≤ U →
      RiemannZeta.rectInt F a 2 (-U) U = if ψ = 1 then 2 * (π : ℂ) * I * L_res else 0 := by
    intro U hU
    split_ifs with h1
    · subst h1
      set h_loc : ℂ → ℂ := fun z ↦
        Complex.exp (z ^ 2 / 4) * (M : ℂ) ^ z * LFunctionTrivChar₁ l (z + w)
      have hh_diff : Differentiable ℂ h_loc :=
        ((Complex.differentiable_exp.comp ((differentiable_id.pow 2).div_const 4)).mul
          (differentiable_id.const_cpow (Or.inl hMne))).mul
          ((differentiable_LFunctionTrivChar₁ l).comp (differentiable_id.add_const w))
      have hhp : h_loc p = L_res := by
        dsimp only [h_loc, L_res]; rw [show p + w = 1 by simp [p]]
      have hF_loc : ∀ z : ℂ, z ≠ p → F z = h_loc z / (z - p) := fun z hzp ↦ by
        have hzw1 : z + w ≠ 1 := fun h ↦ hzp (by linear_combination h)
        have hL1 : LFunctionTrivChar₁ l (z + w) = (z - p) * LFunctionTrivChar l (z + w) := by
          rw [LFunctionTrivChar₁, Function.update_of_ne hzw1,
            show z + w - 1 = z - p by simp [p]; ring]
        dsimp only [F, h_loc]
        rw [show (1 : DirichletCharacter ℂ l).LFunction = LFunctionTrivChar l from rfl, hL1]
        field_simp [sub_ne_zero.mpr hzp]
      set R : ℂ → ℂ := fun z ↦ if z = p then dslope h_loc p p else F z - L_res * (z - p)⁻¹
      have hR_diff : Differentiable ℂ R := fun z ↦ by
        by_cases hzp : z = p
        · subst hzp
          have hd : DifferentiableAt ℂ (dslope h_loc p) p :=
            ((Complex.differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 p)).mpr
              hh_diff.differentiableOn).differentiableAt Filter.univ_mem
          refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
          by_cases hup : u = p
          · subst hup; simp [R]
          · dsimp only [R]; simp only [hup, ↓reduceIte]
            rw [hF_loc u hup, dslope_of_ne _ hup, slope_def_field, hhp]
            field_simp [sub_ne_zero.mpr hup]
        · have hzw1 : z + w ≠ 1 := fun h ↦ hzp (by linear_combination h)
          have hFd : DifferentiableAt ℂ F z :=
            ((Complex.differentiable_exp.differentiableAt.comp z
              ((differentiableAt_id.pow 2).div_const 4)).mul
              (differentiableAt_id.const_cpow (Or.inl hMne))).mul
              ((differentiableAt_LFunction 1 _ (Or.inl hzw1)).comp z
                (differentiableAt_id.add_const w))
          have hPd : DifferentiableAt ℂ (fun u ↦ L_res * (u - p)⁻¹) z :=
            (differentiableAt_const L_res).mul
              ((differentiableAt_id.sub_const p).inv (sub_ne_zero.mpr hzp))
          refine (hFd.sub hPd).congr_of_eventuallyEq ?_
          filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hzp] with u hu
          have hup : u ≠ p := hu
          dsimp only [R]; simp only [hup, ↓reduceIte]; rfl
      have hpu1 : -U < p.im := by simp [p]; linarith [le_abs_self w.im]
      have hpu2 : p.im < U := by simp [p]; linarith [neg_abs_le w.im]
      have hp_re1 : a < p.re := by simp [p, a]; norm_num
      have hp_re2 : p.re < 2 := by simp [p]; linarith
      set E := Set.uIcc a 2 ×ℂ {-U, U} ∪ {a, 2} ×ℂ Set.uIcc (-U) U
      have hoff : ∀ z ∈ E, z ≠ p := fun z hz hzp ↦ by
        subst hzp
        simp only [E, Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;> linarith
      have hcongr : RiemannZeta.rectInt F a 2 (-U) U =
          RiemannZeta.rectInt (fun z ↦ R z + L_res * (z - p)⁻¹) a 2 (-U) U := by
        refine RiemannZeta.rectInt_congr
          (fun x hx ↦ by
            have hne := hoff ((x : ℂ) + ((-U : ℝ) : ℂ) * I)
              (Or.inl (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩))
            dsimp only [R]; simp only [hne, ↓reduceIte]; ring)
          (fun x hx ↦ by
            have hne := hoff ((x : ℂ) + (U : ℂ) * I)
              (Or.inl (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩))
            dsimp only [R]; simp only [hne, ↓reduceIte]; ring)
          (fun y hy ↦ by
            have hne := hoff (((2 : ℝ) : ℂ) + (y : ℂ) * I)
              (Or.inr (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩))
            dsimp only [R]; simp only [hne, ↓reduceIte]; ring)
          (fun y hy ↦ by
            have hne := hoff ((a : ℂ) + (y : ℂ) * I)
              (Or.inr (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩))
            dsimp only [R]; simp only [hne, ↓reduceIte]; ring)
      have hc_inv := RiemannZeta.continuousOn_rectEdges_inv_sub (p := p) (a := a) (b := 2)
        (c := -U) (d := U) hp_re1.ne' hp_re2.ne hpu1.ne' hpu2.ne
      have hadd : RiemannZeta.rectInt (fun z ↦ R z + L_res * (z - p)⁻¹) a 2 (-U) U =
          RiemannZeta.rectInt R a 2 (-U) U +
            RiemannZeta.rectInt (fun z ↦ L_res * (z - p)⁻¹) a 2 (-U) U :=
        RiemannZeta.rectInt_add_continuous hR_diff.continuous.continuousOn
          (continuousOn_const.mul hc_inv)
      rw [hcongr, hadd,
        RiemannZeta.rectInt_eq_zero_of_diff ha2 (by linarith [abs_nonneg w.im])
          hR_diff.differentiableOn, zero_add, RiemannZeta.rectInt_const_mul,
        RiemannZeta.rectInt_inv_sub hp_re1 hp_re2 hpu1 hpu2]; ring
    · have hF_diff : Differentiable ℂ F :=
        ((Complex.differentiable_exp.comp ((differentiable_id.pow 2).div_const 4)).mul
          (differentiable_id.const_cpow (Or.inl hMne))).mul
          ((differentiable_LFunction h1).comp (differentiable_id.add_const w))
      exact RiemannZeta.rectInt_eq_zero_of_diff ha2 (by linarith [abs_nonneg w.im])
        hF_diff.differentiableOn
  have hEq := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (|w.im| + 1)] with U hU
    exact (hrect_val U hU).symm)) hlim_rect
  have hI_eq : ∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * I) =
      (if ψ = 1 then 2 * (π : ℂ) * L_res else 0) + ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    by_cases h1 : ψ = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h] at hEq ⊢; linear_combination -hEq
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1] at hEq ⊢; linear_combination -hEq
  have hGK_eq : dirGaussKernel M ψ w =
      (if ψ = 1 then (Real.sqrt π : ℂ) * L_res else 0) +
      (1 / (2 * (Real.sqrt π : ℂ))) * ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I) := by
    rw [dirGaussKernel_eq_vertical_integral hM ψ hw0, hI_eq, mul_add]
    congr 1; split_ifs with h1
    · have hsp : (Real.sqrt π : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsp2 : (Real.sqrt π : ℂ) ^ 2 = (π : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
      rw [← hsp2]; field_simp [hsp]
    · simp
  have hres_bd : ‖if ψ = 1 then (Real.sqrt π : ℂ) * L_res else 0‖ ≤
      if ψ = 1 then 3 * (M : ℝ) * Real.exp (-(w.im ^ 2 / 4)) else 0 := by
    split_ifs with h1
    · have hp_re : (p ^ 2 / 4).re = ((1 - w.re) ^ 2 - w.im ^ 2) / 4 := by
        simp [p, sq, Complex.mul_re]
      have hsqrt_le : Real.sqrt π ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
      have hexp_le : Real.exp (1 / 4) ≤ 3 / 2 := exp_le_three_halves le_rfl
      have hexp_p : Real.exp (((1 - w.re) ^ 2 - w.im ^ 2) / 4) ≤
          Real.exp (1 / 4) * Real.exp (-(w.im ^ 2 / 4)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hMp : (M : ℝ) ^ (1 - w.re) ≤ (M : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (M : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) (by linarith)
      dsimp only [L_res]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp, hp_re,
        norm_nat_cpow_eq_rpow_re hM, show p.re = 1 - w.re by simp [p]]
      calc Real.sqrt π * (Real.exp (((1 - w.re) ^ 2 - w.im ^ 2) / 4) * (M : ℝ) ^ (1 - w.re) *
              ‖LFunctionTrivChar₁ l 1‖)
          ≤ Real.sqrt π * (Real.exp (1 / 4) * Real.exp (-(w.im ^ 2 / 4)) * (M : ℝ) * 1) := by
            gcongr; exact norm_LFunctionTrivChar₁_one_le l
        _ = (Real.sqrt π * Real.exp (1 / 4)) * (M : ℝ) * Real.exp (-(w.im ^ 2 / 4)) := by ring
        _ ≤ 3 * (M : ℝ) * Real.exp (-(w.im ^ 2 / 4)) := by
            have h3 : Real.sqrt π * Real.exp (1 / 4) ≤ 3 := by
              nlinarith [Real.sqrt_nonneg π, Real.exp_pos (1 / 4)]
            gcongr
    · simp
  have hcrit_bd : ‖(1 / (2 * (Real.sqrt π : ℂ))) * ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)‖ ≤
      Real.sqrt (M : ℝ) * ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
        ‖ψ.LFunction ((1 / 2 : ℂ) + ((w.im + v : ℝ) : ℂ) * I)‖ := by
    have hpref : 1 / (2 * Real.sqrt π) * Real.exp (1 / 16) ≤ 1 := by
      have hsp1 : 1 ≤ Real.sqrt π := by
        rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.two_le_pi]
      have hexp16 : Real.exp (1 / 16) ≤ 3 / 2 := exp_le_three_halves (by norm_num)
      rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
    have hpt : ∀ v : ℝ, ‖F ((a : ℂ) + (v : ℂ) * I)‖ ≤
        (Real.exp (1 / 16) * Real.sqrt (M : ℝ)) * (Real.exp (-(v ^ 2 / 4)) *
          ‖ψ.LFunction ((1 / 2 : ℂ) + ((w.im + v : ℝ) : ℂ) * I)‖) := fun v ↦ by
      have hzw : (a : ℂ) + (v : ℂ) * I + w = (1 / 2 : ℂ) + ((w.im + v : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [a]; ring
      have hre_sq : (((a : ℂ) + (v : ℂ) * I) ^ 2 / 4).re = (a ^ 2 - v ^ 2) / 4 := by
        simp [sq, Complex.mul_re]
      have hexp_a : Real.exp ((a ^ 2 - v ^ 2) / 4) ≤
          Real.exp (1 / 16) * Real.exp (-(v ^ 2 / 4)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hMa : (M : ℝ) ^ a ≤ Real.sqrt (M : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) ha_le
      dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_exp, hre_sq, norm_nat_cpow_eq_rpow_re hM,
        show ((a : ℂ) + (v : ℂ) * I).re = a by simp, hzw]
      calc Real.exp ((a ^ 2 - v ^ 2) / 4) * (M : ℝ) ^ a *
              ‖ψ.LFunction ((1 / 2 : ℂ) + ((w.im + v : ℝ) : ℂ) * I)‖
          ≤ (Real.exp (1 / 16) * Real.exp (-(v ^ 2 / 4))) * Real.sqrt (M : ℝ) *
              ‖ψ.LFunction ((1 / 2 : ℂ) + ((w.im + v : ℝ) : ℂ) * I)‖ := by gcongr
        _ = (Real.exp (1 / 16) * Real.sqrt (M : ℝ)) * (Real.exp (-(v ^ 2 / 4)) *
              ‖ψ.LFunction ((1 / 2 : ℂ) + ((w.im + v : ℝ) : ℂ) * I)‖) := by ring
    have hint_rhs : Integrable (fun v : ℝ ↦ Real.exp (-(v ^ 2 / 4)) *
        ‖ψ.LFunction ((1 / 2 : ℂ) + ((w.im + v : ℝ) : ℂ) * I)‖) :=
      (integrable_exp_neg_quarter_sq_mul_norm_LFunction_pow ψ w.im 1).congr
        (Filter.Eventually.of_forall fun v ↦ by simp only [pow_one])
    rw [norm_mul, one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← one_div]
    calc 1 / (2 * Real.sqrt π) * ‖∫ v : ℝ, F ((a : ℂ) + (v : ℂ) * I)‖
        ≤ 1 / (2 * Real.sqrt π) * ∫ v : ℝ, ‖F ((a : ℂ) + (v : ℂ) * I)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ 1 / (2 * Real.sqrt π) * ((Real.exp (1 / 16) * Real.sqrt (M : ℝ)) *
            ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
              ‖ψ.LFunction ((1 / 2 : ℂ) + ((w.im + v : ℝ) : ℂ) * I)‖) := by
          gcongr
          rw [← integral_const_mul]
          exact integral_mono hint_a.norm (hint_rhs.const_mul _) hpt
      _ = (1 / (2 * Real.sqrt π) * Real.exp (1 / 16)) * (Real.sqrt (M : ℝ) *
            ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
              ‖ψ.LFunction ((1 / 2 : ℂ) + ((w.im + v : ℝ) : ℂ) * I)‖) := by ring
      _ ≤ 1 * (Real.sqrt (M : ℝ) * ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
            ‖ψ.LFunction ((1 / 2 : ℂ) + ((w.im + v : ℝ) : ℂ) * I)‖) := by
          refine mul_le_mul_of_nonneg_right hpref ?_
          exact mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ ↦ by positivity)
      _ = _ := one_mul _
  rw [hGK_eq]
  exact (norm_add_le _ _).trans (add_le_add hres_bd hcrit_bd)

/-! ### Section 2: Gaussian Halász–Montgomery duality and convexity absorption -/

/-- For any `1`-separated finite set `S : Finset ℝ`, scale `c ∈ [4, 8]`, and basepoint `t₁ : ℝ`,
the Gaussian sum `∑ t₂ ∈ S, Real.exp (-((t₁ - t₂) ^ 2 / c))` is bounded above by `10`. -/
theorem sum_sep_exp_neg_div_le {c : ℝ} (hc : 4 ≤ c) (hc8 : c ≤ 8) {S : Finset ℝ}
    (hsep : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) (t₁ : ℝ) :
    ∑ t₂ ∈ S, Real.exp (-((t₁ - t₂) ^ 2 / c)) ≤ 10 := by
  by_cases hS : S = ∅
  · subst hS; norm_num
  have hne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS
  set A : ℝ := S.min' hne - 1
  set B : ℝ := S.max' hne + 1
  have hAB : A ≤ B := by
    have := Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne); linarith
  have hsub : ∀ τ ∈ S, A ≤ τ - 1 / 2 ∧ τ + 1 / 2 ≤ B := fun τ hτ ↦
    ⟨by linarith [Finset.min'_le S τ hτ], by linarith [Finset.le_max' S τ hτ]⟩
  set w : ℝ → ℝ := fun x ↦ Real.exp (-((x - t₁) ^ 2 / (2 * c)))
  have hw_cont : Continuous w := by fun_prop
  have hw_int : Integrable w := by
    have h := (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * c))).comp_sub_right t₁
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by dsimp only [w]; congr 1; ring)
  have hpt : ∀ t₂ ∈ S, Real.exp (-((t₁ - t₂) ^ 2 / c)) ≤
      Real.exp (1 / (4 * c)) * ∫ x in (t₂ - 1 / 2)..(t₂ + 1 / 2), w x := fun t₂ _ ↦ by
    have hmono : ∀ x ∈ Set.Icc (t₂ - 1 / 2) (t₂ + 1 / 2),
        Real.exp (-((t₁ - t₂) ^ 2 / c)) ≤ Real.exp (1 / (4 * c)) * w x := fun x hx ↦ by
      dsimp only [w]; rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hx2 : (x - t₂) ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
      have hsq : (x - t₁) ^ 2 ≤ 2 * (t₁ - t₂) ^ 2 + 2 * (x - t₂) ^ 2 := by
        nlinarith [sq_nonneg ((x - t₂) + (t₁ - t₂))]
      have hdiv : (x - t₁) ^ 2 / (2 * c) ≤ (t₁ - t₂) ^ 2 / c + 1 / (4 * c) := by
        rw [div_le_iff₀ (by positivity)]
        have : ((t₁ - t₂) ^ 2 / c + 1 / (4 * c)) * (2 * c) = 2 * (t₁ - t₂) ^ 2 + 1 / 2 := by
          field_simp; ring
        linarith
      linarith
    have hint := intervalIntegral.integral_mono_on (μ := volume) (a := t₂ - 1 / 2)
      (b := t₂ + 1 / 2) (by linarith)
      intervalIntegrable_const ((hw_cont.intervalIntegrable _ _).const_mul _) hmono
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (t₂ + 1 / 2) - (t₂ - 1 / 2) = 1 by ring, one_mul,
      intervalIntegral.integral_const_mul] at hint
    exact hint
  have hsum_int :
      ∑ t₂ ∈ S, ∫ x in (t₂ - 1 / 2)..(t₂ + 1 / 2), w x ≤ ∫ x : ℝ, w x := by
    have h1 := RiemannZeta.sum_integral_unit_intervals_le S hAB hsub
      (fun x hx y hy hne ↦ hsep x hx y hy hne) hw_cont (fun _ ↦ (Real.exp_pos _).le)
    rw [intervalIntegral.integral_of_le hAB] at h1
    exact h1.trans
      (setIntegral_le_integral hw_int (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))
  have hgauss : ∫ x : ℝ, w x = Real.sqrt (2 * c * π) := by
    have htr := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun x : ℝ ↦ Real.exp (-(1 / (2 * c)) * x ^ 2)) t₁
    have h1 : ∫ x : ℝ, w x = ∫ x : ℝ, Real.exp (-(1 / (2 * c)) * x ^ 2) :=
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [w]; congr 1; ring)).trans htr
    rw [h1, integral_gaussian (1 / (2 * c) : ℝ)]; congr 1; field_simp
  have hconst : Real.exp (1 / (4 * c)) * Real.sqrt (2 * c * π) ≤ 10 := by
    have hexp : Real.exp (1 / (4 * c)) ≤ 5 / 4 := by
      have h16 : 1 / (4 * c) ≤ 1 / 16 := one_div_le_one_div_of_le (by positivity) (by linarith)
      have hb := Real.exp_bound (x := (1 / 16 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hb
      have h1' := (abs_sub_le_iff.mp hb).1; norm_num at h1'
      exact (Real.exp_le_exp.mpr h16).trans (by linarith)
    have hsq : Real.sqrt (2 * c * π) ≤ 8 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_four]
    nlinarith [Real.sqrt_nonneg (2 * c * π), Real.exp_pos (1 / (4 * c))]
  calc ∑ t₂ ∈ S, Real.exp (-((t₁ - t₂) ^ 2 / c))
      ≤ ∑ t₂ ∈ S, Real.exp (1 / (4 * c)) * ∫ x in (t₂ - 1 / 2)..(t₂ + 1 / 2), w x :=
        Finset.sum_le_sum hpt
    _ = Real.exp (1 / (4 * c)) * ∑ t₂ ∈ S, ∫ x in (t₂ - 1 / 2)..(t₂ + 1 / 2), w x :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (1 / (4 * c)) * ∫ x : ℝ, w x :=
        mul_le_mul_of_nonneg_left hsum_int (Real.exp_pos _).le
    _ = Real.exp (1 / (4 * c)) * Real.sqrt (2 * c * π) := by rw [hgauss]
    _ ≤ 10 := hconst

private lemma conj_char_eq_inv {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (a : ZMod l) :
    starRingEnd ℂ (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · have h1 : χ a * χ⁻¹ a = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply ha]
    have hprod : ‖χ a‖ * ‖χ⁻¹ a‖ = 1 := by rw [← norm_mul, h1, norm_one]
    have hnorm : ‖χ a‖ = 1 := by
      nlinarith [χ.norm_le_one a, χ⁻¹.norm_le_one a, norm_nonneg (χ a), norm_nonneg (χ⁻¹ a)]
    have hmul : starRingEnd ℂ (χ a) * χ a = 1 := by
      rw [Complex.conj_mul', hnorm]; norm_num
    have hne : χ a ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm; norm_num at hnorm
    exact mul_right_cancel₀ hne (hmul.trans (by rw [mul_comm]; exact h1.symm))
  · rw [χ.map_nonunit ha, map_zero, χ⁻¹.map_nonunit ha]

/-- **Gaussian Halász–Montgomery duality inequality** for dyadic Dirichlet polynomials twisted by
Dirichlet characters modulo `l`: for `M ≥ 1`, `3 / 4 ≤ σ`, `V > 0`, and `1`-separated sets `R χ`
in the strip `σ ≤ Re ρ ≤ 1` where `V ≤ ‖∑_{M < n ≤ 2M} a n * χ n * n ^ (-ρ)‖`, the combined
large-value set `P = Finset.univ.sigma R` and `L²`-energy
`G = ∑_{M < n ≤ 2M} ‖a n‖ ^ 2 * n ^ (-2 σ)` satisfy
`(P.card) ^ 2 * V ^ 2 ≤
  30 * e * G * M * P.card +
    e * G * √M * ∑_{p, q ∈ P} ∫ exp (-v^2 / 4) * ‖(p.1 * q.1⁻¹).LFunction (1 / 2 +
      (p.2.im - q.2.im + v) * I)‖ dv`. -/
theorem halasz_duality_dirGaussKernel {l : ℕ} [NeZero l] {M : ℕ} {σ V : ℝ}
    (a : ℕ → ℂ) (R : DirichletCharacter ℂ l → Finset ℂ)
    (hM : 1 ≤ M) (hσ_lo : 3 / 4 ≤ σ) (hV : 0 < V)
    (hre : ∀ χ, ∀ ρ ∈ R χ, σ ≤ ρ.re ∧ ρ.re ≤ 1)
    (hsep : ∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|)
    (hlarge : ∀ χ, ∀ ρ ∈ R χ,
      V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * χ n * (n : ℂ) ^ (-ρ)‖) :
    let P := (Finset.univ : Finset (DirichletCharacter ℂ l)).sigma R
    let G : ℝ := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
    (P.card : ℝ) ^ 2 * V ^ 2 ≤
      (30 * Real.exp 1) * G * (M : ℝ) * (P.card : ℝ) +
      Real.exp 1 * G * Real.sqrt (M : ℝ) *
        ∑ p ∈ P, ∑ q ∈ P,
          ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
            ‖(p.1 * q.1⁻¹).LFunction
              ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * Complex.I)‖ := by
  classical
  intro P G
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun n _ ↦ by positivity
  set D : Sigma (fun _ : DirichletCharacter ℂ l ↦ ℂ) → ℂ := fun p ↦
    ∑ n ∈ Finset.Ioc M (2 * M), a n * p.1 n * (n : ℂ) ^ (-p.2)
  set c : Sigma (fun _ : DirichletCharacter ℂ l ↦ ℂ) → ℂ := fun p ↦
    if D p = 0 then 0 else starRingEnd ℂ (D p) / (‖D p‖ : ℂ)
  have hc_norm : ∀ p, ‖c p‖ ≤ 1 := fun p ↦ by
    dsimp only [c]; split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hcD : ∀ p, c p * D p = (‖D p‖ : ℂ) := fun p ↦ by
    dsimp only [c]; split_ifs with h0
    · simp [h0]
    · rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
  have hVsum : (P.card : ℝ) * V ≤ ∑ n ∈ Finset.Ioc M (2 * M),
      (‖a n‖ * (n : ℝ) ^ (-σ)) *
        ‖∑ p ∈ P, c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ)))‖ := by
    have h1 : (P.card : ℝ) * V ≤ ∑ p ∈ P, ‖D p‖ :=
      (by simp : (P.card : ℝ) * V = ∑ _p ∈ P, V).trans_le
        (Finset.sum_le_sum fun p hp ↦ hlarge p.1 p.2 (Finset.mem_sigma.mp hp).2)
    have h2 : ((∑ p ∈ P, ‖D p‖ : ℝ) : ℂ) =
        ∑ n ∈ Finset.Ioc M (2 * M), (a n * (n : ℂ) ^ (-(σ : ℂ))) *
          ∑ p ∈ P, c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ))) := by
      calc ((∑ p ∈ P, ‖D p‖ : ℝ) : ℂ)
          = ∑ p ∈ P, c p * D p := by
              push_cast; exact Finset.sum_congr rfl fun p _ ↦ (hcD p).symm
        _ = ∑ p ∈ P, ∑ n ∈ Finset.Ioc M (2 * M),
              (a n * (n : ℂ) ^ (-(σ : ℂ))) * (c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ)))) :=
            Finset.sum_congr rfl fun p _ ↦ by
              dsimp only [D]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
                have := (Finset.mem_Ioc.mp hn).1; omega)
              rw [show (n : ℂ) ^ (-p.2) = (n : ℂ) ^ (-(σ : ℂ)) * (n : ℂ) ^ (-(p.2 - (σ : ℂ))) by
                rw [← Complex.cpow_add _ _ hn_ne]; congr 1; ring]; ring
        _ = _ := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have h3 : ∑ p ∈ P, ‖D p‖ ≤ ‖((∑ p ∈ P, ‖D p‖ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    refine h1.trans (h3.trans ?_)
    rw [h2]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [norm_mul, norm_mul, norm_nat_cpow_eq_rpow_re hn1, show (-(σ : ℂ)).re = -σ by simp]
  have hG_eq : ∑ n ∈ Finset.Ioc M (2 * M), (‖a n‖ * (n : ℝ) ^ (-σ)) ^ 2 = G :=
    Finset.sum_congr rfl fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-σ)) 2, ← Real.rpow_mul hn_pos.le]
      congr 2; ring
  have hstep1 : (P.card : ℝ) ^ 2 * V ^ 2 ≤
      G * ∑ n ∈ Finset.Ioc M (2 * M),
        ‖∑ p ∈ P, c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ)))‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hVsum 2
    rw [mul_pow] at hsq
    exact hsq.trans (hG_eq ▸ Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc M (2 * M))
      (fun n ↦ ‖a n‖ * (n : ℝ) ^ (-σ))
      (fun n ↦ ‖∑ p ∈ P, c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ)))‖))
  have hw_lo : ∀ n ∈ Finset.Ioc M (2 * M), Real.exp (-1) ≤ gaussWeight M n := fun n hn ↦ by
    have hn1 : M < n := (Finset.mem_Ioc.mp hn).1
    have hn2 : n ≤ 2 * M := (Finset.mem_Ioc.mp hn).2
    have hn0 : n ≠ 0 := by omega
    dsimp only [gaussWeight]; simp only [hn0, ↓reduceIte]; refine Real.exp_le_exp.mpr ?_
    have hdiv_ge : 1 ≤ (n : ℝ) / M := (one_le_div hMpos).mpr (Nat.cast_le.mpr hn1.le)
    have hdiv_le : (n : ℝ) / M ≤ 2 := (div_le_iff₀ hMpos).mpr (by exact_mod_cast hn2)
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) / M) := Real.log_nonneg hdiv_ge
    have hlog_le : Real.log ((n : ℝ) / M) ≤ 1 :=
      (Real.log_le_log (by linarith) hdiv_le).trans
        ((Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)]))
    nlinarith
  have hsum_w : Summable (fun n : ℕ ↦
      gaussWeight M n * ‖∑ p ∈ P, c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ)))‖ ^ 2) := by
    refine ((summable_gaussWeight M hM).mul_right ((P.card : ℝ) ^ 2)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (gaussWeight_nonneg M n) (sq_nonneg _)) fun n ↦ ?_
    by_cases hn : n = 0
    · simp [gaussWeight, hn]
    · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
        (gaussWeight_nonneg M n)
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun p hp ↦ ?_).trans_eq (by simp))
      have hp_re := (hre p.1 p.2 (Finset.mem_sigma.mp hp).2).1
      rw [norm_mul, norm_mul, norm_nat_cpow_eq_rpow_re hn1,
        show (-(p.2 - (σ : ℂ))).re = -(p.2.re - σ) by simp]
      have hnp : (n : ℝ) ^ (-(p.2.re - σ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn1) (by linarith)
      exact (mul_le_mul (mul_le_mul (hc_norm p) (p.1.norm_le_one _) (norm_nonneg _) zero_le_one)
        hnp (by positivity) (by norm_num)).trans_eq (by ring)
  have hstep2 :
      ∑ n ∈ Finset.Ioc M (2 * M), ‖∑ p ∈ P, c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ)))‖ ^ 2 ≤
      Real.exp 1 * ∑' n : ℕ,
        gaussWeight M n * ‖∑ p ∈ P, c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ)))‖ ^ 2 := by
    have h1 : ∑ n ∈ Finset.Ioc M (2 * M),
          ‖∑ p ∈ P, c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ)))‖ ^ 2 ≤
        Real.exp 1 * ∑ n ∈ Finset.Ioc M (2 * M),
          gaussWeight M n * ‖∑ p ∈ P, c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ)))‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn ↦ ?_
      have hmul : 1 ≤ Real.exp 1 * gaussWeight M n :=
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] :
            (1 : ℝ) = Real.exp 1 * Real.exp (-1)).trans_le
          (mul_le_mul_of_nonneg_left (hw_lo n hn) (Real.exp_pos _).le)
      rw [← mul_assoc]; exact le_mul_of_one_le_left (sq_nonneg _) hmul
    exact h1.trans (mul_le_mul_of_nonneg_left
      (hsum_w.sum_le_tsum _ fun n _ ↦ mul_nonneg (gaussWeight_nonneg M n) (sq_nonneg _))
      (Real.exp_pos _).le)
  have hexpand :
      ((∑' n : ℕ, gaussWeight M n *
          ‖∑ p ∈ P, c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ)))‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ P, ∑ q ∈ P, c p * starRingEnd ℂ (c q) *
        dirGaussKernel M (p.1 * q.1⁻¹) ((p.2 - (σ : ℂ)) + starRingEnd ℂ (q.2 - (σ : ℂ))) := by
    rw [Complex.ofReal_tsum]
    have hsum_pair : ∀ p ∈ P, ∀ q ∈ P,
        Summable (fun n : ℕ ↦ c p * starRingEnd ℂ (c q) *
          ((gaussWeight M n : ℂ) * (p.1 * q.1⁻¹) n *
            (n : ℂ) ^ (-((p.2 - (σ : ℂ)) + starRingEnd ℂ (q.2 - (σ : ℂ)))))) := fun p hp q hq ↦ by
      have hp_re := (hre p.1 p.2 (Finset.mem_sigma.mp hp).2).1
      have hq_re := (hre q.1 q.2 (Finset.mem_sigma.mp hq).2).1
      refine ((summable_gaussWeight M hM).mul_left (‖c p * starRingEnd ℂ (c q)‖)).of_norm_bounded
        fun n ↦ ?_
      by_cases hn : n = 0
      · simp [gaussWeight, hn]
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        simp only [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (gaussWeight_nonneg M n), norm_nat_cpow_eq_rpow_re hn1]
        have hnp : (n : ℝ) ^ (-((p.2 - (σ : ℂ)) + starRingEnd ℂ (q.2 - (σ : ℂ)))).re ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn1) (by simp; linarith)
        have hch : ‖(p.1 * q.1⁻¹) n‖ ≤ 1 := (p.1 * q.1⁻¹).norm_le_one _
        have hgw := gaussWeight_nonneg M n
        exact (by gcongr : ‖c p‖ * ‖starRingEnd ℂ (c q)‖ * (gaussWeight M n * ‖(p.1 * q.1⁻¹) n‖ *
          (n : ℝ) ^ (-((p.2 - (σ : ℂ)) + starRingEnd ℂ (q.2 - (σ : ℂ)))).re) ≤
          ‖c p‖ * ‖starRingEnd ℂ (c q)‖ * (gaussWeight M n * 1 * 1)).trans_eq (by ring)
    have hpt_eq : ∀ n : ℕ,
        ((gaussWeight M n *
            ‖∑ p ∈ P, c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ)))‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ P, ∑ q ∈ P, c p * starRingEnd ℂ (c q) *
          ((gaussWeight M n : ℂ) * (p.1 * q.1⁻¹) n *
            (n : ℂ) ^ (-((p.2 - (σ : ℂ)) + starRingEnd ℂ (q.2 - (σ : ℂ))))) := fun n ↦ by
      by_cases hn : n = 0
      · simp [gaussWeight, hn]
      · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hn_arg : (n : ℂ).arg ≠ π := by
          rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
          exact Real.pi_pos.ne
        rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
          map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hc_pow : starRingEnd ℂ ((n : ℂ) ^ (-(q.2 - (σ : ℂ)))) =
            (n : ℂ) ^ (-starRingEnd ℂ (q.2 - (σ : ℂ))) := by
          simpa only [Complex.conj_natCast, map_neg] using
            (Complex.cpow_conj (n : ℂ) (-(q.2 - (σ : ℂ))) hn_arg).symm
        rw [map_mul, map_mul, conj_char_eq_inv, hc_pow, MulChar.mul_apply, neg_add,
          Complex.cpow_add _ _ hn_ne]; ring
    simp_rw [hpt_eq]
    rw [Summable.tsum_finsetSum fun p hp ↦ summable_sum fun q hq ↦ hsum_pair p hp q hq]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Summable.tsum_finsetSum fun q hq ↦ hsum_pair p hp q hq]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [dirGaussKernel, tsum_mul_left]
  have htsum_bd :
      ∑' n : ℕ, gaussWeight M n * ‖∑ p ∈ P, c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ)))‖ ^ 2 ≤
      30 * (M : ℝ) * (P.card : ℝ) +
      Real.sqrt (M : ℝ) * ∑ p ∈ P, ∑ q ∈ P,
        ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
          ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖ := by
    have hnn : 0 ≤ ∑' n : ℕ, gaussWeight M n *
        ‖∑ p ∈ P, c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ)))‖ ^ 2 :=
      tsum_nonneg fun n ↦ mul_nonneg (gaussWeight_nonneg M n) (sq_nonneg _)
    have h1 : ∑' n : ℕ, gaussWeight M n *
          ‖∑ p ∈ P, c p * p.1 n * (n : ℂ) ^ (-(p.2 - (σ : ℂ)))‖ ^ 2 ≤
        ∑ p ∈ P, ∑ q ∈ P, ‖dirGaussKernel M (p.1 * q.1⁻¹)
            ((p.2 - (σ : ℂ)) + starRingEnd ℂ (q.2 - (σ : ℂ)))‖ := by
      rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, hexpand]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_))
      rw [norm_mul, norm_mul, Complex.norm_conj]
      exact (by gcongr; exacts [hc_norm p, hc_norm q] : ‖c p‖ * ‖c q‖ * ‖dirGaussKernel M _ _‖ ≤
        1 * 1 * ‖dirGaussKernel M _ _‖).trans_eq (by ring)
    have h2 : ∑ p ∈ P, ∑ q ∈ P, ‖dirGaussKernel M (p.1 * q.1⁻¹)
            ((p.2 - (σ : ℂ)) + starRingEnd ℂ (q.2 - (σ : ℂ)))‖ ≤
        (∑ p ∈ P, ∑ q ∈ P, if p.1 * q.1⁻¹ = 1 then
            3 * (M : ℝ) * Real.exp (-((p.2.im - q.2.im) ^ 2 / 4)) else 0) +
        Real.sqrt (M : ℝ) * ∑ p ∈ P, ∑ q ∈ P,
          ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
            ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hp_re := hre p.1 p.2 (Finset.mem_sigma.mp hp).2
      have hq_re := hre q.1 q.2 (Finset.mem_sigma.mp hq).2
      set w : ℂ := (p.2 - (σ : ℂ)) + starRingEnd ℂ (q.2 - (σ : ℂ))
      have hw_im : w.im = p.2.im - q.2.im := by simp [w]; ring
      simpa only [hw_im] using norm_dirGaussKernel_le hM (p.1 * q.1⁻¹) (w := w)
        (by simp [w]; linarith) (by simp [w]; linarith)
    have hpole : ∑ p ∈ P, ∑ q ∈ P,
        (if p.1 * q.1⁻¹ = 1 then 3 * (M : ℝ) * Real.exp (-((p.2.im - q.2.im) ^ 2 / 4)) else 0) ≤
        30 * (M : ℝ) * (P.card : ℝ) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ 30 * (M : ℝ)) fun p _ ↦ ?_).trans_eq
        (by simp [mul_comm])
      have hinner : ∑ q ∈ P, (if p.1 * q.1⁻¹ = 1 then
            3 * (M : ℝ) * Real.exp (-((p.2.im - q.2.im) ^ 2 / 4)) else 0) =
          3 * (M : ℝ) * ∑ ρ ∈ R p.1, Real.exp (-((p.2.im - ρ.im) ^ 2 / 4)) := by
        rw [Finset.sum_sigma, Finset.mul_sum]
        have hsub : ∀ χ : DirichletCharacter ℂ l, (∑ ρ ∈ R χ, if p.1 * χ⁻¹ = 1 then
              3 * (M : ℝ) * Real.exp (-((p.2.im - ρ.im) ^ 2 / 4)) else 0) =
            if χ = p.1 then ∑ ρ ∈ R p.1, 3 * (M : ℝ) * Real.exp (-((p.2.im - ρ.im) ^ 2 / 4))
            else 0 := fun χ ↦ by
          by_cases hχ : χ = p.1
          · subst hχ; simp
          · have hne : p.1 * χ⁻¹ ≠ 1 := fun h ↦ hχ (mul_inv_eq_one.mp h).symm
            simp [hχ, hne]
        simp_rw [hsub]; simp
      rw [hinner]
      have hinj : Set.InjOn Complex.im (R p.1 : Set ℂ) := fun ρ₁ h₁ ρ₂ h₂ him ↦ by
        by_contra hne
        have := hsep p.1 ρ₁ h₁ ρ₂ h₂ hne; rw [him, sub_self, abs_zero] at this; linarith
      rw [(Finset.sum_image (f := fun t : ℝ ↦ Real.exp (-((p.2.im - t) ^ 2 / 4)))
        fun x hx y hy hxy ↦ hinj hx hy hxy).symm]
      have hsep_im : ∀ t₁ ∈ (R p.1).image Complex.im, ∀ t₂ ∈ (R p.1).image Complex.im,
          t₁ ≠ t₂ → 1 ≤ |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ hne ↦ by
        obtain ⟨ρ₁, hρ₁, rfl⟩ := Finset.mem_image.mp ht₁
        obtain ⟨ρ₂, hρ₂, rfl⟩ := Finset.mem_image.mp ht₂
        exact hsep p.1 ρ₁ hρ₁ ρ₂ hρ₂ (fun h ↦ hne (congrArg Complex.im h))
      have hbd10 := sum_sep_exp_neg_div_le (c := 4) le_rfl (by norm_num) hsep_im p.2.im
      nlinarith
    exact h1.trans (h2.trans (add_le_add hpole le_rfl))
  calc (P.card : ℝ) ^ 2 * V ^ 2
      ≤ G * (Real.exp 1 * (30 * (M : ℝ) * (P.card : ℝ) +
          Real.sqrt (M : ℝ) * ∑ p ∈ P, ∑ q ∈ P,
            ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
              ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left
          (hstep2.trans (mul_le_mul_of_nonneg_left htsum_bd (Real.exp_pos _).le)) hG_nn)
    _ = _ := by ring

/-- **Convexity-absorption Halász–Montgomery large-values theorem** for a fixed modulus `l`:
when the off-diagonal convexity contribution is at most `V ^ 2 / 2`, the total number of
well-separated large-value pairs `(χ, ρ)` is bounded by `C₁ * G * M / V ^ 2`. -/
theorem exists_large_values_convexity_le :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ {l : ℕ} [NeZero l] {T : ℝ} {M : ℕ} {σ V : ℝ}
      (a : ℕ → ℂ) (R : DirichletCharacter ℂ l → Finset ℂ),
      1 ≤ T → 1 ≤ M → 3 / 4 ≤ σ → σ ≤ 1 → 0 < V →
      (∀ χ, ∀ ρ ∈ R χ, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
      (∀ χ, ∀ ρ₁ ∈ R χ, ∀ ρ₂ ∈ R χ, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ χ, ∀ ρ ∈ R χ,
        V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * χ n * (n : ℂ) ^ (-ρ)‖) →
      let G : ℝ := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
      C₀ * eulerFactorHalf l * G * Real.sqrt (M : ℝ) * ((l : ℝ) * T) ^ (13 / 50 : ℝ) ≤ V ^ 2 / 2 →
      (∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ)) ≤ C₁ * (G * (M : ℝ) / V ^ 2) := by
  obtain ⟨Cc, hCc, hconv⟩ := exists_norm_LFunction_half_add_mul_I_all_le
    (η := 1 / 50) (by norm_num) (by norm_num)
  have hIc_int := integrable_rpow_mul_exp_neg_quarter_sq (13 / 50 : ℝ)
  set Ic : ℝ := ∫ v : ℝ, (1 + |v|) ^ (13 / 50 : ℝ) * Real.exp (-(v ^ 2 / 4))
  have hIc_nn : 0 ≤ Ic := integral_nonneg fun _ ↦ by positivity
  set C₀ : ℝ := Real.exp 1 * Cc * (3 : ℝ) ^ (13 / 50 : ℝ) * (Ic + 1)
  set C₁ : ℝ := 60 * Real.exp 1
  refine ⟨C₀, C₁, by positivity, by positivity,
    fun {l} _ {T M σ V} a R hT hM hσ_lo _ hV hbox hsep hlarge habs ↦ ?_⟩
  set G : ℝ := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
  set P := (Finset.univ : Finset (DirichletCharacter ℂ l)).sigma R
  have hcard : (∑ χ : DirichletCharacter ℂ l, ((R χ).card : ℝ)) = (P.card : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
  rw [hcard]
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hhal := halasz_duality_dirGaussKernel a R hM hσ_lo hV
    (fun χ ρ hρ ↦ ⟨(hbox χ ρ hρ).1, (hbox χ ρ hρ).2.1⟩) hsep hlarge
  have hterm_bd : ∀ p ∈ P, ∀ q ∈ P,
      ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
        ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖ ≤
      Cc * (3 : ℝ) ^ (13 / 50 : ℝ) * (Ic + 1) * eulerFactorHalf l *
        ((l : ℝ) * T) ^ (13 / 50 : ℝ) := fun p hp q hq ↦ by
    have hpim : |p.2.im| ≤ T := (hbox p.1 p.2 (Finset.mem_sigma.mp hp).2).2.2
    have hqim : |q.2.im| ≤ T := (hbox q.1 q.2 (Finset.mem_sigma.mp hq).2).2.2
    have hint_lhs : Integrable (fun v : ℝ ↦ Real.exp (-(v ^ 2 / 4)) *
        ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖) :=
      (integrable_exp_neg_quarter_sq_mul_norm_LFunction_pow
        (p.1 * q.1⁻¹) (p.2.im - q.2.im) 1).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp only [pow_one])
    have hpt : ∀ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
        ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖ ≤
        (Cc * eulerFactorHalf l * (3 : ℝ) ^ (13 / 50 : ℝ) * ((l : ℝ) * T) ^ (13 / 50 : ℝ)) *
          ((1 + |v|) ^ (13 / 50 : ℝ) * Real.exp (-(v ^ 2 / 4))) := fun v ↦ by
      have h0 := hconv (p.1 * q.1⁻¹) (p.2.im - q.2.im + v)
      rw [show (1 / 4 : ℝ) + 1 / 50 / 2 = 13 / 50 by norm_num] at h0
      have htri : 1 + |p.2.im - q.2.im + v| ≤ (3 * T) * (1 + |v|) := by
        have h1 : |p.2.im - q.2.im + v| ≤ |p.2.im - q.2.im| + |v| := abs_add_le _ _
        have h2 : |p.2.im - q.2.im| ≤ 2 * T := by
          have := abs_sub_le p.2.im 0 q.2.im; simp only [sub_zero, zero_sub, abs_neg] at this
          linarith
        nlinarith [abs_nonneg v]
      have hpow : (1 + |p.2.im - q.2.im + v|) ^ (13 / 50 : ℝ) ≤
          (3 : ℝ) ^ (13 / 50 : ℝ) * T ^ (13 / 50 : ℝ) * (1 + |v|) ^ (13 / 50 : ℝ) := by
        calc (1 + |p.2.im - q.2.im + v|) ^ (13 / 50 : ℝ)
            ≤ ((3 * T) * (1 + |v|)) ^ (13 / 50 : ℝ) :=
              Real.rpow_le_rpow (by positivity) htri (by norm_num)
          _ = (3 * T) ^ (13 / 50 : ℝ) * (1 + |v|) ^ (13 / 50 : ℝ) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (3 : ℝ) ^ (13 / 50 : ℝ) * T ^ (13 / 50 : ℝ) * (1 + |v|) ^ (13 / 50 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) (by linarith)]
      have hlT : (l : ℝ) ^ (13 / 50 : ℝ) * T ^ (13 / 50 : ℝ) = ((l : ℝ) * T) ^ (13 / 50 : ℝ) :=
        (Real.mul_rpow (Nat.cast_nonneg l) (by linarith)).symm
      have hef := (eulerFactorHalf_pos l).le
      calc Real.exp (-(v ^ 2 / 4)) *
            ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖
          ≤ Real.exp (-(v ^ 2 / 4)) * (Cc * eulerFactorHalf l * (l : ℝ) ^ (13 / 50 : ℝ) *
              ((3 : ℝ) ^ (13 / 50 : ℝ) * T ^ (13 / 50 : ℝ) * (1 + |v|) ^ (13 / 50 : ℝ))) :=
            mul_le_mul_of_nonneg_left (h0.trans (by gcongr)) (Real.exp_pos _).le
        _ = (Cc * eulerFactorHalf l * (3 : ℝ) ^ (13 / 50 : ℝ) *
              ((l : ℝ) ^ (13 / 50 : ℝ) * T ^ (13 / 50 : ℝ))) *
              ((1 + |v|) ^ (13 / 50 : ℝ) * Real.exp (-(v ^ 2 / 4))) := by ring
        _ = _ := by rw [hlT]
    have hef := (eulerFactorHalf_pos l).le
    calc ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
            ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖
        ≤ (Cc * eulerFactorHalf l * (3 : ℝ) ^ (13 / 50 : ℝ) * ((l : ℝ) * T) ^ (13 / 50 : ℝ)) *
            Ic := by
          rw [← integral_const_mul]; exact integral_mono hint_lhs (hIc_int.const_mul _) hpt
      _ ≤ Cc * (3 : ℝ) ^ (13 / 50 : ℝ) * (Ic + 1) * eulerFactorHalf l *
            ((l : ℝ) * T) ^ (13 / 50 : ℝ) := by
          have : 0 ≤ Cc * eulerFactorHalf l * (3 : ℝ) ^ (13 / 50 : ℝ) *
              ((l : ℝ) * T) ^ (13 / 50 : ℝ) := by positivity
          nlinarith
  have hsum_bd : ∑ p ∈ P, ∑ q ∈ P,
      ∫ v : ℝ, Real.exp (-(v ^ 2 / 4)) *
        ‖(p.1 * q.1⁻¹).LFunction ((1 / 2 : ℂ) + ((p.2.im - q.2.im + v : ℝ) : ℂ) * I)‖ ≤
      (P.card : ℝ) ^ 2 * (Cc * (3 : ℝ) ^ (13 / 50 : ℝ) * (Ic + 1) * eulerFactorHalf l *
        ((l : ℝ) * T) ^ (13 / 50 : ℝ)) := by
    calc ∑ p ∈ P, ∑ q ∈ P, _
        ≤ ∑ _p ∈ P, ∑ _q ∈ P, (Cc * (3 : ℝ) ^ (13 / 50 : ℝ) * (Ic + 1) * eulerFactorHalf l *
            ((l : ℝ) * T) ^ (13 / 50 : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hterm_bd p hp q hq
      _ = _ := by simp [sq, mul_assoc]
  have hquad : (P.card : ℝ) ^ 2 * V ^ 2 ≤
      (30 * Real.exp 1) * G * (M : ℝ) * (P.card : ℝ) + (V ^ 2 / 2) * (P.card : ℝ) ^ 2 := by
    refine hhal.trans (add_le_add le_rfl ?_)
    calc Real.exp 1 * G * Real.sqrt (M : ℝ) * ∑ p ∈ P, ∑ q ∈ P, _
        ≤ Real.exp 1 * G * Real.sqrt (M : ℝ) * ((P.card : ℝ) ^ 2 *
            (Cc * (3 : ℝ) ^ (13 / 50 : ℝ) * (Ic + 1) * eulerFactorHalf l *
              ((l : ℝ) * T) ^ (13 / 50 : ℝ))) := by gcongr
      _ = (C₀ * eulerFactorHalf l * G * Real.sqrt (M : ℝ) * ((l : ℝ) * T) ^ (13 / 50 : ℝ)) *
            (P.card : ℝ) ^ 2 := by dsimp only [C₀]; ring
      _ ≤ (V ^ 2 / 2) * (P.card : ℝ) ^ 2 := by gcongr
  by_cases hP0 : P.card = 0
  · rw [hP0, Nat.cast_zero]; positivity
  · have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP0)
    have hhalf : (P.card : ℝ) * (V ^ 2 / 2) ≤ (30 * Real.exp 1) * G * (M : ℝ) := by
      have : (P.card : ℝ) ^ 2 * (V ^ 2 / 2) ≤
          (30 * Real.exp 1) * G * (M : ℝ) * (P.card : ℝ) := by
        linarith
      nlinarith
    rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hV)]
    dsimp only [C₁]; linarith

end PaperLib.DirichletCharacter
