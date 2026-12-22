module

public import PaperLib.NumberTheory.LFunctions.InghamContour
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.LFunctions.DirichletBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Ingham Zero-Detection Dichotomy for Dirichlet $L$-Functions

This module develops the zero-detection dichotomy for complex Dirichlet $L$-functions modulo
$l \ge 1$. Combining the vertical contour shifts of
`PaperLib.NumberTheory.LFunctions.InghamContour`
with Dirichlet-series expansion at $\mathrm{Re}(w) = 2$, right-tail truncation above
$Y_1 = \lfloor Y^{1 + \eta} \rfloor_+$, and Gaussian tail truncation on the critical line
$\mathrm{Re}(s) = 1 / 2$, every critical-strip zero $\rho$ (with $\chi \neq 1$ or
$\lvert \mathrm{Im}(\rho) \rvert \ge 2 \log(2 Q) + 4$) satisfies either a Class~I Dirichlet
polynomial lower bound or a Class~II Gaussian-damped critical-line integral lower bound.

## Main declarations

- `DirichletCharacter.exists_norm_LFunction_half_bound`: uniform polynomial bound for
  `‖χ.LFunction (1 / 2 + t * I)‖` valid for all complex characters modulo `l ≥ 1`, including
  `χ = 1`.
- `DirichletCharacter.continuous_norm_LFunction_half` and
  `DirichletCharacter.continuous_norm_truncatedMoebiusMollifier_half`: continuity of `L` and
  the truncated Möbius mollifier along the critical line.
- `DirichletCharacter.inghamCoeff`, `DirichletCharacter.inghamCoeff_def`, and
  `DirichletCharacter.norm_inghamCoeff_divisor_part_le`: the Ingham zero-detection polynomial
  coefficients `b_n = (∑_{d ∣ n, d ≤ X} μ(d)) * W(n / Y)`.
- `DirichletCharacter.ingham_zero_dichotomy`: the main Class~I / Class~II dichotomy for
  critical-strip zeros of `χ.LFunction`.

## References

* Wei Zhang, *On an exponential sum related to the Möbius function*, arXiv:2204.04613 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Set Finset MeasureTheory intervalIntegral
open scoped Topology

namespace DirichletCharacter

/-! ### Section 1: Critical-line bounds and Ingham polynomial coefficients -/

/-- Uniform polynomial critical-line bound `‖χ.LFunction (1/2 + t*I)‖ ≤ C * l^A * (|t| + 4)^B`
for all complex Dirichlet characters modulo `l ≥ 1`, including `χ = 1`. -/
theorem exists_norm_LFunction_half_bound :
    ∃ C₀ A₀ B₀ : ℝ, 0 < C₀ ∧ 1 ≤ A₀ ∧ 1 ≤ B₀ ∧
      ∀ {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (t : ℝ),
        ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C₀ * (l : ℝ) ^ A₀ * (|t| + 4) ^ B₀ := by
  obtain ⟨C₁, A₁, B₁, hC₁, hA₁, hB₁, hstrip⟩ :=
    exists_norm_LFunction_strip_bound_all (1 / 2) 1 (by norm_num)
  refine ⟨2 * C₁, A₁, B₁, by positivity, hA₁, hB₁, fun {l} _ χ t ↦ ?_⟩
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hs_re; norm_num at hs_re
  have hnorm_s1 : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
    have hre : (s - 1).re = -1 / 2 := by simp [hs_re]; norm_num
    simpa only [hre, Real.norm_eq_abs, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num] using
      Complex.abs_re_le_norm (s - 1)
  have hb := hstrip χ s (by linarith) (by linarith)
  by_cases hχ : χ = 1
  · subst hχ
    have hL : (1 : DirichletCharacter ℂ l).LFunction s = LFunctionTrivChar₁ l s / (s - 1) := by
      rw [show (1 : DirichletCharacter ℂ l).LFunction = LFunctionTrivChar l from rfl,
        LFunctionTrivChar₁, Function.update_of_ne hs1]
      field_simp [sub_ne_zero.mpr hs1]
    rw [hL, norm_div]
    calc ‖LFunctionTrivChar₁ l s‖ / ‖s - 1‖
        ≤ (C₁ * (l : ℝ) ^ A₁ * (|s.im| + 4) ^ B₁) / (1 / 2) :=
          div_le_div₀ (by positivity) hb.2 (by norm_num) hnorm_s1
      _ = 2 * C₁ * (l : ℝ) ^ A₁ * (|t| + 4) ^ B₁ := by rw [hs_im]; ring
  · refine (hb.1 hχ).trans ?_
    rw [hs_im]
    have hpos : 0 ≤ C₁ * (l : ℝ) ^ A₁ * (|t| + 4) ^ B₁ := by positivity
    linarith

/-- Continuity of `t ↦ ‖χ.LFunction (1 / 2 + t * I)‖` on `ℝ`. -/
theorem continuous_norm_LFunction_half {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) :
    Continuous fun t : ℝ ↦ ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hcont : Continuous fun t : ℝ ↦ χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hne : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp at hre
    exact ContinuousAt.comp (g := χ.LFunction)
      (differentiableAt_LFunction χ _ (.inl hne)).continuousAt
      (by fun_prop : Continuous fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * Complex.I).continuousAt
  exact hcont.norm

/-- Continuity of `t ↦ ‖truncatedMoebiusMollifier χ X (1 / 2 + t * I)‖` on `ℝ`. -/
theorem continuous_norm_truncatedMoebiusMollifier_half {l : ℕ} (χ : DirichletCharacter ℂ l)
    (X : ℕ) :
    Continuous fun t : ℝ ↦
      ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hfn : (fun t : ℝ ↦ truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      fun t : ℝ ↦ ∑ m ∈ Finset.Icc 1 X,
        (ArithmeticFunction.moebius m : ℂ) * χ m *
          (m : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) :=
    funext fun t ↦ truncatedMoebiusMollifier_def χ X _
  have hcont : Continuous fun t : ℝ ↦
      truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    rw [hfn]
    refine continuous_finsetSum _ fun m hm ↦ ?_
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hm).1])
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hm_ne)).continuousAt.comp
      (by fun_prop : Continuous fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * Complex.I).continuousAt
  exact hcont.norm

/-- Zero-detection polynomial coefficient
`b_n = (∑_{d ∣ n, d ≤ X} μ(d)) * W(n / Y)`. -/
noncomputable def inghamCoeff (X : ℕ) (Y : ℝ) (n : ℕ) : ℂ :=
  (∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)) *
    inghamSmoothingWeight ((n : ℝ) / Y)

/-- Definitional expansion of `DirichletCharacter.inghamCoeff`. -/
theorem inghamCoeff_def (X : ℕ) (Y : ℝ) (n : ℕ) :
    inghamCoeff X Y n =
      (∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)) *
        inghamSmoothingWeight ((n : ℝ) / Y) :=
  (rfl)

/-- Bound on the truncated Möbius divisor factor `‖∑_{d ∣ n, d ≤ X} μ(d)‖ ≤ τ(n)`. -/
theorem norm_inghamCoeff_divisor_part_le (X n : ℕ) :
    ‖∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)‖ ≤
      (n.divisors.card : ℝ) := by
  calc ‖∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)‖
      ≤ ∑ d ∈ n.divisors.filter (· ≤ X), ‖(ArithmeticFunction.moebius d : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors.filter (· ≤ X), (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    _ = ((n.divisors.filter (· ≤ X)).card : ℝ) := by simp
    _ ≤ (n.divisors.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-! ### Section 2: Right-line expansion, tail estimates, and dichotomy -/

private lemma cpow_neg_mul_cpow_eq_div_cpow_neg {n : ℕ} (hn : 1 ≤ n) {Y : ℝ} (hY : 0 < Y)
    (w : ℂ) :
    (n : ℂ) ^ (-w) * (Y : ℂ) ^ w = (((n : ℝ) / Y : ℝ) : ℂ) ^ (-w) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv_pos : 0 < (n : ℝ) / Y := div_pos hn_pos hY
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hY_ne : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hdiv_ne : (((n : ℝ) / Y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdiv_pos.ne'
  rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hY_ne,
    Complex.cpow_def_of_ne_zero hdiv_ne, ← Complex.exp_add, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log hY.le,
    ← Complex.ofReal_log hdiv_pos.le, Real.log_div hn_pos.ne' hY.ne']
  congr 1; push_cast; ring

/-- Right-line Dirichlet-series expansion at `Re w = 2`, truncated at `Y₁ ≥ X`:
`(2π)⁻¹ ∫_{(2)} L(ρ + w, χ) M_X(χ, ρ + w) (exp(w^2) / w) Y^w = W(Y⁻¹) + S_I + W_tail`. -/
private lemma ingham_right_line_expansion {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {X Y₁ : ℕ} (hX : 1 ≤ X) (hXY : X ≤ Y₁) {Y : ℝ} (hY : 1 ≤ Y) {ρ : ℂ} (hρ : 1 / 2 ≤ ρ.re) :
    (2 * (Real.pi : ℂ))⁻¹ *
        (∫ t : ℝ,
          χ.LFunction (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            truncatedMoebiusMollifier χ X (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) /
              ((2 : ℂ) + (t : ℂ) * Complex.I)) *
            (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      inghamSmoothingWeight Y⁻¹ +
        (∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)) +
        ∑' n : ℕ, if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0 := by
  have hY_pos : 0 < Y := by linarith
  let w : ℝ → ℂ := fun t ↦ (2 : ℂ) + (t : ℂ) * Complex.I
  let K : ℝ → ℂ := fun t ↦ (Complex.exp (w t ^ 2) / w t) * (Y : ℂ) ^ w t
  let a : ℕ → ℂ := fun n ↦
    (∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)) * χ n
  let F : ℕ → ℝ → ℂ := fun n t ↦
    if X < n then a n * (n : ℂ) ^ (-(ρ + w t)) * K t else 0
  have hK_int : Integrable K := by
    simpa only [K, w, Complex.ofReal_ofNat] using
      integrable_gaussianMellinKernel hY_pos (c := 2) (by norm_num)
  have hK_bd : ∀ t : ℝ, ‖K t‖ ≤ (Real.exp 4 * Y ^ 2 / 2) * Real.exp (-t ^ 2) := fun t ↦ by
    have h := norm_gaussianMellinKernel_le hY_pos (c := 2) (by norm_num) t
    simpa only [K, w, Complex.ofReal_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show (2 : ℝ) ^ 2 = 4 by norm_num, Real.rpow_two] using h
  have hF_bd : ∀ n : ℕ, ∀ t : ℝ,
      ‖F n t‖ ≤ (if X < n then
        (Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-t ^ 2) else 0) := by
    intro n t
    by_cases hn : X < n
    · have hn1 : 1 ≤ n := by omega
      have hre : (ρ + w t).re = ρ.re + 2 := by simp [w]
      have ha_bd : ‖a n‖ ≤ (n : ℝ) := by
        dsimp only [a]; rw [norm_mul]
        calc ‖∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)‖ * ‖χ n‖
            ≤ (n.divisors.card : ℝ) * 1 :=
              mul_le_mul (norm_inghamCoeff_divisor_part_le X n) (χ.norm_le_one n)
                (norm_nonneg _) (Nat.cast_nonneg _)
          _ ≤ (n : ℝ) := by rw [mul_one]; exact Nat.cast_le.mpr (Nat.card_divisors_le_self n)
      have hnp : ‖(n : ℂ) ^ (-(ρ + w t))‖ ≤ (n : ℝ) ^ (-5 / 2 : ℝ) := by
        rw [← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn1), neg_re, hre]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      have hpow_eq : (n : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        calc (n : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) + (-5 / 2 : ℝ)) := (Real.rpow_add hnpos _ _).symm
          _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by norm_num
          _ = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := Real.rpow_neg hnpos.le _
      simp only [F, hn, ↓reduceIte, norm_mul]
      calc ‖a n‖ * ‖(n : ℂ) ^ (-(ρ + w t))‖ * ‖K t‖
          ≤ ((n : ℝ) * (n : ℝ) ^ (-5 / 2 : ℝ)) * ((Real.exp 4 * Y ^ 2 / 2) * Real.exp (-t ^ 2)) :=
            mul_le_mul (mul_le_mul ha_bd hnp (norm_nonneg _) (Nat.cast_nonneg n))
              (hK_bd t) (norm_nonneg _) (by positivity)
        _ = (Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-t ^ 2) := by
            rw [hpow_eq]; ring
    · simp only [F, hn, ↓reduceIte, norm_zero, le_refl]
  have hw_cont : Continuous w := by fun_prop
  have hK_cont : Continuous K :=
    (Continuous.div (Complex.continuous_exp.comp (hw_cont.pow 2)) hw_cont fun t h0 ↦ by
      have := congrArg Complex.re h0; simp [w] at this).mul
      (continuous_iff_continuousAt.mpr fun t ↦
        (DifferentiableAt.const_cpow differentiableAt_id
          (Or.inl (Complex.ofReal_ne_zero.mpr hY_pos.ne'))).continuousAt.comp hw_cont.continuousAt)
  have hF_cont : ∀ n : ℕ, Continuous (F n) := fun n ↦ by
    by_cases hn : X < n
    · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hF_eq : F n = fun t ↦ a n * (n : ℂ) ^ (-(ρ + w t)) * K t := funext fun t ↦ by
        simp only [F, hn, ↓reduceIte]
      rw [hF_eq]
      refine (continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ ?_)).mul hK_cont
      exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hn_ne)).continuousAt.comp
        (continuous_const.add hw_cont).continuousAt
    · simp only [F, hn, ↓reduceIte]; exact continuous_const
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦ by
    have hgauss : Integrable fun t : ℝ ↦
        (if X < n then (Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ else 0) *
          Real.exp (-t ^ 2) := by
      simpa only [neg_mul, one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
    refine hgauss.mono' (hF_cont n).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    have h1 := hF_bd n t
    split_ifs at h1 ⊢ <;> simpa using h1
  have hgauss_val : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
    simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
  have hF_sum_norm : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖ := by
    have hmaj : Summable fun n : ℕ ↦
        (Real.exp 4 * Y ^ 2 / 2 * Real.sqrt Real.pi) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hmaj
    by_cases hn : X < n
    · have hgauss_int : Integrable fun t : ℝ ↦
          ((Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) * Real.exp (-t ^ 2) := by
        simpa only [neg_mul, one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
      calc ∫ t : ℝ, ‖F n t‖
          ≤ ∫ t : ℝ, ((Real.exp 4 * Y ^ 2 / 2) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
              Real.exp (-t ^ 2) :=
            MeasureTheory.integral_mono (hF_int n).norm hgauss_int fun t ↦ by
              have h1 := hF_bd n t; simp only [hn, ↓reduceIte] at h1; exact h1
        _ = (Real.exp 4 * Y ^ 2 / 2 * Real.sqrt Real.pi) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [MeasureTheory.integral_const_mul, hgauss_val]; ring
    · simp only [F, hn, ↓reduceIte, norm_zero, MeasureTheory.integral_zero]
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hpt : ∀ t : ℝ,
      χ.LFunction (ρ + w t) * truncatedMoebiusMollifier χ X (ρ + w t) * K t =
        K t + ∑' n : ℕ, F n t := fun t ↦ by
    have hre : 1 < (ρ + w t).re := by simp [w]; linarith
    have hconv := LFunction_mul_truncatedMoebiusMollifier_sub_one_eq χ hX hre
    have hL_eq : χ.LFunction (ρ + w t) * truncatedMoebiusMollifier χ X (ρ + w t) =
        1 + ∑' n : ℕ, if X < n then a n * (n : ℂ) ^ (-(ρ + w t)) else 0 :=
      eq_add_of_sub_eq' (by simpa only [add_comm (1 : ℂ), a] using hconv)
    rw [hL_eq, add_mul, one_mul]
    congr 1
    rw [← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]; split_ifs <;> simp
  have htsum_int : Integrable fun t : ℝ ↦ ∑' n : ℕ, F n t := by
    let S_32 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
    have hS32_sum : Summable fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    have hL_cont : Continuous fun t : ℝ ↦ χ.LFunction (ρ + w t) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hne : ρ + w t ≠ 1 := fun h ↦ by
          have hre := congrArg Complex.re h
          simp only [w, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
            Complex.one_re] at hre
          linarith
        exact ContinuousAt.comp (g := χ.LFunction)
          (differentiableAt_LFunction χ _ (.inl hne)).continuousAt
          (continuous_const.add hw_cont).continuousAt
    have hM_cont : Continuous fun t : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + w t) := by
      have hfn : (fun t : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + w t)) = fun t ↦
          ∑ m ∈ Finset.Icc 1 X,
            (ArithmeticFunction.moebius m : ℂ) * χ m * (m : ℂ) ^ (-(ρ + w t)) :=
        funext fun t ↦ truncatedMoebiusMollifier_def χ X (ρ + w t)
      rw [hfn]
      refine continuous_finsetSum _ fun m hm ↦ ?_
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hm).1])
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ ?_)
      exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hm_ne)).continuousAt.comp
        (continuous_const.add hw_cont).continuousAt
    have hsum_cont : Continuous fun t : ℝ ↦ ∑' n : ℕ, F n t := by
      rw [show (fun t : ℝ ↦ ∑' n : ℕ, F n t) =
          fun t ↦ χ.LFunction (ρ + w t) * truncatedMoebiusMollifier χ X (ρ + w t) * K t - K t from
        funext fun t ↦ eq_sub_of_add_eq' (hpt t).symm]
      exact ((hL_cont.mul hM_cont).mul hK_cont).sub hK_cont
    have hdom_int : Integrable fun t : ℝ ↦
        (Real.exp 4 * Y ^ 2 / 2 * S_32) * Real.exp (-t ^ 2) := by
      simpa only [neg_mul, one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul _
    refine hdom_int.mono' hsum_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    have hterm_bd : ∀ n : ℕ, ‖F n t‖ ≤
        (Real.exp 4 * Y ^ 2 / 2 * Real.exp (-t ^ 2)) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := fun n ↦ by
      have h1 := hF_bd n t
      split_ifs at h1
      · exact h1.trans_eq (by ring)
      · exact h1.trans (by positivity)
    have hsumm_t : Summable fun n : ℕ ↦ ‖F n t‖ :=
      (hS32_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
    calc ‖∑' n : ℕ, F n t‖ ≤ ∑' n : ℕ, ‖F n t‖ := norm_tsum_le_tsum_norm hsumm_t
      _ ≤ ∑' n : ℕ, (Real.exp 4 * Y ^ 2 / 2 * Real.exp (-t ^ 2)) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
          hsumm_t.tsum_le_tsum hterm_bd (hS32_sum.mul_left _)
      _ = (Real.exp 4 * Y ^ 2 / 2 * S_32) * Real.exp (-t ^ 2) := by
          rw [tsum_mul_left]; ring
  have hexchange : ∑' n : ℕ, ∫ t : ℝ, F n t = ∫ t : ℝ, ∑' n : ℕ, F n t :=
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum_norm
  have hterm_eq : ∀ n : ℕ, (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, F n t) =
      if X < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0 := fun n ↦ by
    by_cases hn : X < n
    · have hn1 : 1 ≤ n := by omega
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hF_rw : (fun t : ℝ ↦ F n t) = fun t : ℝ ↦
          (a n * (n : ℂ) ^ (-ρ)) *
            ((Complex.exp (w t ^ 2) / w t) * (((n : ℝ) / Y : ℝ) : ℂ) ^ (-w t)) := by
        ext t
        simp only [F, hn, ↓reduceIte, K]
        rw [show -(ρ + w t) = -ρ + (-w t) by ring, Complex.cpow_add _ _ hn_ne,
          ← cpow_neg_mul_cpow_eq_div_cpow_neg hn1 hY_pos (w t)]
        ring
      rw [hF_rw, MeasureTheory.integral_const_mul, inghamCoeff_def, inghamSmoothingWeight_def]
      simp only [hn, ↓reduceIte, a, w]
      ring
    · simp only [F, hn, ↓reduceIte, MeasureTheory.integral_zero, mul_zero]
  have htsum_int_summ0 : Summable fun n : ℕ ↦ ∫ t : ℝ, F n t :=
    hF_sum_norm.of_norm_bounded fun n ↦ MeasureTheory.norm_integral_le_integral_norm (F n)
  have htsum_int_summ : Summable fun n : ℕ ↦ (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, F n t) :=
    htsum_int_summ0.mul_left _
  let c : ℕ → ℂ := fun n ↦ inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)
  have hc_summ : Summable fun n : ℕ ↦ if X < n then c n else 0 :=
    htsum_int_summ.congr hterm_eq
  have hfin_summ : Summable fun n : ℕ ↦ if n ∈ Finset.Ioc X Y₁ then c n else 0 :=
    summable_of_ne_finset_zero (s := Finset.Ioc X Y₁) fun _ h ↦ by simp [h]
  have hsplit_pt : ∀ n : ℕ,
      (if X < n then c n else 0) =
        (if n ∈ Finset.Ioc X Y₁ then c n else 0) + (if Y₁ < n then c n else 0) := fun n ↦ by
    by_cases h1 : X < n <;> by_cases h2 : n ≤ Y₁
    · simp [Finset.mem_Ioc, h1, h2, not_lt.mpr h2]
    · have hgt : Y₁ < n := Nat.lt_of_not_le h2
      simp [Finset.mem_Ioc, h1, h2, hgt]
    · simp [Finset.mem_Ioc, h1, h2, not_lt.mpr h2]
    · omega
  have hsplit_fun : (fun n : ℕ ↦ if X < n then c n else 0) =
      fun n ↦ (if n ∈ Finset.Ioc X Y₁ then c n else 0) + (if Y₁ < n then c n else 0) :=
    funext hsplit_pt
  have htail_summ : Summable fun n : ℕ ↦ if Y₁ < n then c n else 0 := by
    have hsub : (fun n : ℕ ↦ if Y₁ < n then c n else 0) =
        fun n ↦ (if X < n then c n else 0) - (if n ∈ Finset.Ioc X Y₁ then c n else 0) :=
      funext fun n ↦ eq_sub_of_add_eq' (hsplit_pt n).symm
    rw [hsub]
    exact hc_summ.sub hfin_summ
  have hW_inv : (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, K t = inghamSmoothingWeight Y⁻¹ := by
    rw [inghamSmoothingWeight_eq_integral_inv (inv_pos.mpr hY_pos), inv_inv]
  have hint_split : (∫ t : ℝ,
      χ.LFunction (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        truncatedMoebiusMollifier χ X (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) / ((2 : ℂ) + (t : ℂ) * Complex.I)) *
        (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t : ℝ, K t) + ∫ t : ℝ, ∑' n : ℕ, F n t := by
    rw [← MeasureTheory.integral_add hK_int htsum_int]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun t ↦ by simpa only [w, K, mul_assoc] using hpt t)
  have hfin_eq : (∑' n : ℕ, if n ∈ Finset.Ioc X Y₁ then c n else 0) =
      ∑ n ∈ Finset.Ioc X Y₁, c n := by
    rw [tsum_eq_sum (s := Finset.Ioc X Y₁) fun n hn ↦ by simp [hn]]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
  rw [hint_split, mul_add, hW_inv, ← hexchange, ← tsum_mul_left]
  simp_rw [hterm_eq]
  rw [show (fun n : ℕ ↦ if X < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0) =
      fun n : ℕ ↦ if X < n then c n else 0 from rfl,
    hsplit_fun, hfin_summ.tsum_add htail_summ, hfin_eq]
  simp only [c, add_assoc]

/-- Tail estimate for `n > Y₁ = ⌊Y^(1 + η)⌋₊` on the right line: choosing `A = ⌈4/η⌉₊ + 4` makes
the tail `O_η(Q⁻¹)`. -/
private lemma ingham_tail_right_bound {l : ℕ} (χ : DirichletCharacter ℂ l)
    (X : ℕ) {Q Y η : ℝ} (hQ : 1 ≤ Q) (hQY : Q ≤ Y) (hη_pos : 0 < η) (_hη_hi : η ≤ 1 / 8)
    {ρ : ℂ} (hρ : 1 / 2 ≤ ρ.re) :
    let Y₁ : ℕ := ⌊Y ^ (1 + η)⌋₊
    let A : ℝ := ((⌈4 / η⌉₊ + 4 : ℕ) : ℝ)
    let S₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
    ‖∑' n : ℕ, if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0‖ ≤
      (Real.exp (A ^ 2) * S₂) * Q⁻¹ := by
  intro Y₁ A S₂
  have hY_pos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := hQ.trans hQY
  have hA4 : (4 : ℝ) ≤ A := by
    dsimp only [A]; exact_mod_cast Nat.le_add_left 4 ⌈4 / η⌉₊
  have hA2 : (2 : ℝ) ≤ A := by linarith
  have hηA : 4 ≤ η * A := by
    have h1 : 4 / η ≤ A := by
      have hceil : 4 / η ≤ (⌈4 / η⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [A]; push_cast; linarith
    exact (div_le_iff₀' hη_pos).mp h1
  have hS2_sum : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
  let c : ℕ → ℂ := fun n ↦ if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0
  have hterm : ∀ n : ℕ, ‖c n‖ ≤ (Real.exp (A ^ 2) * Q⁻¹) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
    intro n
    dsimp only [c]
    split_ifs with hn
    · have hn1 : 1 ≤ n := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hYn : Y ^ (1 + η) < (n : ℝ) := Nat.lt_of_floor_lt hn
      have hdiv_le : ‖∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)‖ ≤
          (n : ℝ) :=
        (norm_inghamCoeff_divisor_part_le X n).trans
          (Nat.cast_le.mpr (Nat.card_divisors_le_self n))
      have hW_le := norm_inghamSmoothingWeight_div_le_rpow hY_pos hn1 hA2
      have hnp : ‖(n : ℂ) ^ (-ρ)‖ ≤ (n : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, neg_re]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
      have hpow_n : (n : ℝ) * (n : ℝ) ^ (-A) * (n : ℝ) ^ (-1 / 2 : ℝ) =
          (n : ℝ) ^ (-(A - 5 / 2 : ℝ)) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
        calc (n : ℝ) * (n : ℝ) ^ (-A) * (n : ℝ) ^ (-1 / 2 : ℝ)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-A) * (n : ℝ) ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ ((1 : ℝ) + (-A) + (-1 / 2 : ℝ)) := by
              rw [Real.rpow_add hnpos, Real.rpow_add hnpos]
          _ = (n : ℝ) ^ (-(A - 5 / 2 : ℝ) + (-2 : ℝ)) := by congr 1; ring
          _ = (n : ℝ) ^ (-(A - 5 / 2 : ℝ)) * (n : ℝ) ^ (-2 : ℝ) := Real.rpow_add hnpos _ _
          _ = (n : ℝ) ^ (-(A - 5 / 2 : ℝ)) * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
              rw [← Real.rpow_neg hnpos.le]
      have hY_n_pow : (n : ℝ) ^ (-(A - 5 / 2 : ℝ)) ≤ (Y ^ (1 + η)) ^ (-(A - 5 / 2 : ℝ)) := by
        rw [Real.rpow_neg hnpos.le, Real.rpow_neg (Real.rpow_nonneg hY_pos.le _)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hY_pos _) _)
          (Real.rpow_le_rpow (Real.rpow_nonneg hY_pos.le _) hYn.le (by linarith))
      have hY_exp : Y ^ A * (Y ^ (1 + η)) ^ (-(A - 5 / 2 : ℝ)) ≤ Q⁻¹ := by
        rw [← Real.rpow_mul hY_pos.le, ← Real.rpow_add hY_pos, ← Real.rpow_neg_one Q]
        have hexp_le : A + (1 + η) * -(A - 5 / 2) ≤ -1 := by nlinarith
        exact (Real.rpow_le_rpow_of_exponent_le hY1 hexp_le).trans
          (by rw [Real.rpow_neg_one, Real.rpow_neg_one]; exact inv_anti₀ (by linarith) hQY)
      calc ‖inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖
          = ‖∑ d ∈ n.divisors.filter (· ≤ X), (ArithmeticFunction.moebius d : ℂ)‖ *
              ‖inghamSmoothingWeight ((n : ℝ) / Y)‖ * ‖χ n‖ * ‖(n : ℂ) ^ (-ρ)‖ := by
            rw [inghamCoeff_def, norm_mul, norm_mul, norm_mul]
        _ ≤ (n : ℝ) * (Real.exp (A ^ 2) * (Y / (n : ℝ)) ^ A) * 1 * (n : ℝ) ^ (-1 / 2 : ℝ) := by
            gcongr; exact χ.norm_le_one n
        _ = Real.exp (A ^ 2) * Y ^ A *
              ((n : ℝ) * (n : ℝ) ^ (-A) * (n : ℝ) ^ (-1 / 2 : ℝ)) := by
            rw [Real.div_rpow hY_pos.le hnpos.le, Real.rpow_neg hnpos.le]; ring
        _ = Real.exp (A ^ 2) * (Y ^ A * (n : ℝ) ^ (-(A - 5 / 2 : ℝ))) *
              ((n : ℝ) ^ (2 : ℝ))⁻¹ := by rw [hpow_n]; ring
        _ ≤ Real.exp (A ^ 2) * (Y ^ A * (Y ^ (1 + η)) ^ (-(A - 5 / 2 : ℝ))) *
              ((n : ℝ) ^ (2 : ℝ))⁻¹ := by gcongr
        _ ≤ Real.exp (A ^ 2) * Q⁻¹ * ((n : ℝ) ^ (2 : ℝ))⁻¹ := by gcongr
    · simp only [norm_zero]; positivity
  have hsumm_norm : Summable fun n : ℕ ↦ ‖c n‖ :=
    (hS2_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc ‖∑' n : ℕ, c n‖ ≤ ∑' n : ℕ, ‖c n‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' n : ℕ, (Real.exp (A ^ 2) * Q⁻¹) * ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
        hsumm_norm.tsum_le_tsum hterm (hS2_sum.mul_left _)
    _ = (Real.exp (A ^ 2) * S₂) * Q⁻¹ := by rw [tsum_mul_left]; ring

/-- Splitting the left-line integral on `Re w = 1/2 - ρ.re` into the core interval `[-V₀, V₀]`
and the Gaussian tail `|v| > V₀` where `V₀ = √(2(A₀ + B₀ + 3) log(2Q)) + 2`. -/
private lemma ingham_left_line_truncation {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l)
    {X : ℕ} {Q T Y σ δ C₀ A₀ B₀ : ℝ} (hC₀ : 0 < C₀) (hA₀ : 1 ≤ A₀) (hB₀ : 1 ≤ B₀)
    (hstrip_half : ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (t : ℝ),
      ‖ψ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C₀ * (q : ℝ) ^ A₀ * (|t| + 4) ^ B₀)
    (hQ : 1 ≤ Q) (hlQ : (l : ℝ) ≤ Q) (hTQ : T ≤ Q) (hXQ : (X : ℝ) ≤ 2 * Q) (hY : 1 ≤ Y)
    (hδ_pos : 0 < δ) (hσ_lo : 1 / 2 + δ ≤ σ) {ρ : ℂ} (hρ_lo : σ ≤ ρ.re) (hρ_hi : ρ.re < 1)
    (hρ_im : |ρ.im| ≤ T) :
    let V₀ : ℝ := Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * Q)) + 2
    let C_tail : ℝ :=
      4 * (C₀ * (5 : ℝ) ^ B₀ * 2 * Real.exp 1 * ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2))
    ‖(2 * (Real.pi : ℂ))⁻¹ *
        ∫ v : ℝ,
          χ.LFunction (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
            truncatedMoebiusMollifier χ X
              (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
            (Complex.exp ((((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
              (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
            (Y : ℂ) ^ (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (Real.exp 1 / (2 * Real.pi * δ)) * Y ^ (1 / 2 - σ) *
        (∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
          ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ *
          ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖) +
        (C_tail * δ⁻¹) * Q⁻¹ := by
  intro V₀ C_tail
  have hV₀_nonneg : 0 ≤ V₀ := by positivity
  have hY_pos : 0 < Y := by linarith
  let a : ℝ := 1 / 2 - ρ.re
  have ha_neg : a < 0 := by dsimp only [a]; linarith
  have ha_abs : δ ≤ |a| := by
    have : δ ≤ -a := by dsimp only [a]; linarith
    exact this.trans_eq (abs_of_neg ha_neg).symm
  have ha_sq : a ^ 2 ≤ 1 := by dsimp only [a]; nlinarith
  let w : ℝ → ℂ := fun v ↦ (a : ℂ) + (v : ℂ) * Complex.I
  have hρw_eq : ∀ v : ℝ, ρ + w v = (1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I := fun v ↦ by
    apply Complex.ext
    · simp only [w, a, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      norm_num
    · simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, add_zero]
      norm_num
  let L : ℝ → ℝ := fun t ↦ ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
  let M : ℝ → ℝ := fun t ↦
    ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
  let f : ℝ → ℂ := fun v ↦
    χ.LFunction (ρ + w v) * truncatedMoebiusMollifier χ X (ρ + w v) *
      (Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v
  have hw_cont : Continuous w := by fun_prop
  have hf_cont : Continuous f := by
    have hL_c : Continuous fun v : ℝ ↦ χ.LFunction (ρ + w v) := by
      refine continuous_iff_continuousAt.mpr fun v ↦ ?_
      have heq_s : ρ + w v = (1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I := hρw_eq v
      have hne : ρ + w v ≠ 1 := fun h ↦ by
        rw [heq_s] at h
        have := congrArg Complex.re h; norm_num at this
      exact ContinuousAt.comp (g := χ.LFunction)
        (differentiableAt_LFunction χ (ρ + w v) (.inl hne)).continuousAt
        (continuous_const.add hw_cont).continuousAt
    have hM_c : Continuous fun v : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + w v) := by
      have hfn : (fun v : ℝ ↦ truncatedMoebiusMollifier χ X (ρ + w v)) = fun v ↦
          ∑ m ∈ Finset.Icc 1 X,
            (ArithmeticFunction.moebius m : ℂ) * χ m * (m : ℂ) ^ (-(ρ + w v)) :=
        funext fun v ↦ truncatedMoebiusMollifier_def χ X (ρ + w v)
      rw [hfn]
      refine continuous_finsetSum _ fun m hm ↦ ?_
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hm).1])
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun v ↦ ?_)
      exact (DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl hm_ne)).continuousAt.comp
        (continuous_const.add hw_cont).continuousAt
    have hK_c1 : Continuous fun v : ℝ ↦ Complex.exp (w v ^ 2) / w v :=
      Continuous.div (Complex.continuous_exp.comp (hw_cont.pow 2)) hw_cont fun v h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at hre
        exact ha_neg.ne hre
    have hK_c2 : Continuous fun v : ℝ ↦ (Y : ℂ) ^ w v :=
      continuous_iff_continuousAt.mpr fun v ↦
        (DifferentiableAt.const_cpow differentiableAt_id
          (Or.inl (Complex.ofReal_ne_zero.mpr hY_pos.ne'))).continuousAt.comp hw_cont.continuousAt
    exact ((hL_c.mul hM_c).mul hK_c1).mul hK_c2
  have hK_bd : ∀ v : ℝ,
      ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖ ≤
        Real.exp 1 * δ⁻¹ * Y ^ a * Real.exp (-v ^ 2) := fun v ↦ by
    have hre : (w v).re = a := by simp [w]
    have him : (w v).im = v := by simp [w]
    have hw_ge : δ ≤ ‖w v‖ :=
      ha_abs.trans (by simpa only [hre, Real.norm_eq_abs] using Complex.abs_re_le_norm (w v))
    have hw2_re : (w v ^ 2).re = a ^ 2 - v ^ 2 := by rw [sq, Complex.mul_re, hre, him]; ring
    have hexp_a : Real.exp (a ^ 2 - v ^ 2) ≤ Real.exp 1 * Real.exp (-v ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    rw [norm_mul, norm_div, Complex.norm_exp, hw2_re,
      Complex.norm_cpow_eq_rpow_re_of_pos hY_pos, hre]
    calc (Real.exp (a ^ 2 - v ^ 2) / ‖w v‖) * Y ^ a
        ≤ (Real.exp 1 * Real.exp (-v ^ 2) / δ) * Y ^ a := by gcongr
      _ = Real.exp 1 * δ⁻¹ * Y ^ a * Real.exp (-v ^ 2) := by ring
  have hL_bd : ∀ v : ℝ, L (ρ.im + v) ≤
      C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (1 + |v|) ^ B₀ := fun v ↦ by
    have hlQ' : (l : ℝ) ^ A₀ ≤ Q ^ A₀ := Real.rpow_le_rpow (Nat.cast_nonneg l) hlQ (by linarith)
    have h5Q : |ρ.im + v| + 4 ≤ (5 * Q) * (1 + |v|) := by
      have h1 : |ρ.im + v| ≤ Q + |v| := (abs_add_le _ _).trans (by linarith)
      nlinarith [abs_nonneg v]
    have hpow : (|ρ.im + v| + 4) ^ B₀ ≤ (5 : ℝ) ^ B₀ * Q ^ B₀ * (1 + |v|) ^ B₀ := by
      calc (|ρ.im + v| + 4) ^ B₀
          ≤ ((5 * Q) * (1 + |v|)) ^ B₀ :=
            Real.rpow_le_rpow (by positivity) h5Q (by linarith)
        _ = (5 * Q) ^ B₀ * (1 + |v|) ^ B₀ := Real.mul_rpow (by positivity) (by positivity)
        _ = (5 : ℝ) ^ B₀ * Q ^ B₀ * (1 + |v|) ^ B₀ := by
            rw [Real.mul_rpow (by norm_num) (by linarith)]
    calc L (ρ.im + v) ≤ C₀ * (l : ℝ) ^ A₀ * (|ρ.im + v| + 4) ^ B₀ := hstrip_half χ (ρ.im + v)
      _ ≤ C₀ * Q ^ A₀ * ((5 : ℝ) ^ B₀ * Q ^ B₀ * (1 + |v|) ^ B₀) := by gcongr
      _ = C₀ * (5 : ℝ) ^ B₀ * (Q ^ A₀ * Q ^ B₀) * (1 + |v|) ^ B₀ := by ring
      _ = C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (1 + |v|) ^ B₀ := by
          rw [← Real.rpow_add (by linarith)]
  have hM_bd : ∀ v : ℝ, M (ρ.im + v) ≤ 2 * Q := fun v ↦ by
    refine (norm_truncatedMoebiusMollifier_le χ X ?_).trans hXQ
    simp
  have hf_norm_eq : ∀ v : ℝ, ‖f v‖ =
      L (ρ.im + v) * M (ρ.im + v) * ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖ :=
    fun v ↦ by simp only [f, L, M, hρw_eq v, norm_mul, mul_assoc]
  have hB_exp : ∀ v : ℝ, (1 + |v|) ^ B₀ * Real.exp (-(1 / 2 : ℝ) * v ^ 2) ≤
      (⌈B₀⌉₊.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := fun v ↦ by
    set k : ℕ := ⌈B₀⌉₊
    have h1 : (1 + |v|) ^ B₀ ≤ (1 + |v|) ^ k :=
      Real.rpow_natCast _ k ▸ Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v])
        (Nat.le_ceil B₀)
    have h2 : (1 + |v|) ^ k ≤ (k.factorial : ℝ) * Real.exp (1 + |v|) :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
        (Real.pow_div_factorial_le_exp (1 + |v|) (by positivity) k)).trans_eq (mul_comm _ _)
    have hq : 1 + |v| + (-(1 / 2 : ℝ) * v ^ 2) ≤ 2 + (-(1 / 4 : ℝ) * v ^ 2) := by
      have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
      nlinarith [sq_nonneg (1 / 2 * |v| - 1)]
    calc (1 + |v|) ^ B₀ * Real.exp (-(1 / 2 : ℝ) * v ^ 2)
        ≤ (k.factorial : ℝ) * Real.exp (1 + |v|) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = (k.factorial : ℝ) * Real.exp (1 + |v| + (-(1 / 2 : ℝ) * v ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ (k.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by positivity)
  have hf_all_bd : ∀ v : ℝ,
      ‖f v‖ ≤ (C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (2 * Q) * Real.exp 1 * δ⁻¹ *
        ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2)) *
        Real.exp (-(1 / 4 : ℝ) * v ^ 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := fun v ↦ by
    have hYa : Y ^ a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY ha_neg.le
    have hexp_split : Real.exp (-v ^ 2) =
        Real.exp (-(1 / 2 : ℝ) * v ^ 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hK1 : ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖ ≤
        Real.exp 1 * δ⁻¹ * 1 * Real.exp (-v ^ 2) :=
      (hK_bd v).trans (by gcongr)
    rw [hf_norm_eq v]
    calc L (ρ.im + v) * M (ρ.im + v) * ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖
        ≤ (C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (1 + |v|) ^ B₀) * (2 * Q) *
            (Real.exp 1 * δ⁻¹ * 1 * Real.exp (-v ^ 2)) :=
          mul_le_mul (mul_le_mul (hL_bd v) (hM_bd v) (norm_nonneg _) (by positivity)) hK1
            (norm_nonneg _) (by positivity)
      _ = (C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (2 * Q) * Real.exp 1 * δ⁻¹) *
            ((1 + |v|) ^ B₀ * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) *
            Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by rw [hexp_split]; ring
      _ ≤ (C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (2 * Q) * Real.exp 1 * δ⁻¹) *
            ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * v ^ 2)) *
            Real.exp (-(1 / 2 : ℝ) * v ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hB_exp v) (by positivity)) (Real.exp_pos _).le
      _ = _ := by ring
  have hf_int : Integrable f := by
    have hdom : Integrable fun v : ℝ ↦
        (C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (2 * Q) * Real.exp 1 * δ⁻¹ *
          ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2)) * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
      simpa only [neg_mul] using
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
    refine hdom.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
    have h1 := hf_all_bd v
    have h2 : Real.exp (-(1 / 2 : ℝ) * v ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
    calc ‖f v‖ ≤ _ * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := h1
      _ ≤ _ * 1 := by gcongr
      _ = _ := mul_one _
  have hsplit := MeasureTheory.integral_add_compl (measurableSet_Ioc (a := -V₀) (b := V₀)) hf_int
  have hcore :
      ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ v in Set.Ioc (-V₀) V₀, f v‖ ≤
        (Real.exp 1 / (2 * Real.pi * δ)) * Y ^ (1 / 2 - σ) *
          ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v) := by
    have hYa : Y ^ a ≤ Y ^ (1 / 2 - σ) :=
      Real.rpow_le_rpow_of_exponent_le hY (by dsimp only [a]; linarith)
    have hbd_core : ∀ v : ℝ, ‖f v‖ ≤
        (Real.exp 1 * δ⁻¹ * Y ^ (1 / 2 - σ)) *
          (Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v)) := fun v ↦ by
      have hK_c : ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖ ≤
          Real.exp 1 * δ⁻¹ * Y ^ (1 / 2 - σ) * Real.exp (-v ^ 2) :=
        (hK_bd v).trans (by gcongr)
      rw [hf_norm_eq v]
      calc L (ρ.im + v) * M (ρ.im + v) * ‖(Complex.exp (w v ^ 2) / w v) * (Y : ℂ) ^ w v‖
          ≤ L (ρ.im + v) * M (ρ.im + v) * (Real.exp 1 * δ⁻¹ * Y ^ (1 / 2 - σ) *
              Real.exp (-v ^ 2)) :=
            mul_le_mul_of_nonneg_left hK_c (by positivity)
        _ = (Real.exp 1 * δ⁻¹ * Y ^ (1 / 2 - σ)) *
              (Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v)) := by ring
    have hg_cont : Continuous fun v : ℝ ↦ Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v) :=
      ((Real.continuous_exp.comp (continuous_pow 2).neg).mul
        ((continuous_norm_LFunction_half χ).comp (continuous_const.add continuous_id))).mul
        ((continuous_norm_truncatedMoebiusMollifier_half χ X).comp
          (continuous_const.add continuous_id))
    have hg_intOn : IntegrableOn (fun v : ℝ ↦ Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v))
        (Set.Ioc (-V₀) V₀) :=
      hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hnorm_inv : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_mul, hnorm_inv]
    calc (2 * Real.pi)⁻¹ * ‖∫ v in Set.Ioc (-V₀) V₀, f v‖
        ≤ (2 * Real.pi)⁻¹ * ∫ v in Set.Ioc (-V₀) V₀, ‖f v‖ := by
          gcongr; exact MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ (2 * Real.pi)⁻¹ * ∫ v in Set.Ioc (-V₀) V₀,
            (Real.exp 1 * δ⁻¹ * Y ^ (1 / 2 - σ)) *
              (Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact MeasureTheory.setIntegral_mono_on hf_int.norm.integrableOn
            (hg_intOn.const_mul _) measurableSet_Ioc fun v _ ↦ hbd_core v
      _ = (Real.exp 1 / (2 * Real.pi * δ)) * Y ^ (1 / 2 - σ) *
            ∫ v in Set.Ioc (-V₀) V₀, Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v) := by
          rw [MeasureTheory.integral_const_mul]; ring
      _ = (Real.exp 1 / (2 * Real.pi * δ)) * Y ^ (1 / 2 - σ) *
            ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) * L (ρ.im + v) * M (ρ.im + v) := by
          rw [intervalIntegral.integral_of_le (by linarith)]
  have htail :
      ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ v in (Set.Ioc (-V₀) V₀)ᶜ, f v‖ ≤ (C_tail * δ⁻¹) * Q⁻¹ := by
    have hpi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hnorm_inv : ‖(2 * (Real.pi : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact inv_le_one_of_one_le₀ (by linarith)
    have hexp_V₀ : Real.exp (-(1 / 2 : ℝ) * V₀ ^ 2) ≤ Q ^ (-(A₀ + B₀ + 3)) := by
      have harg_nn : 0 ≤ 2 * (A₀ + B₀ + 3) * Real.log (2 * Q) := by
        have := Real.log_nonneg (by linarith : 1 ≤ 2 * Q); positivity
      have hV₀_sq : 2 * (A₀ + B₀ + 3) * Real.log (2 * Q) ≤ V₀ ^ 2 := by
        have hsq : (Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * Q))) ^ 2 =
            2 * (A₀ + B₀ + 3) * Real.log (2 * Q) := Real.sq_sqrt harg_nn
        dsimp only [V₀]
        nlinarith [Real.sqrt_nonneg (2 * (A₀ + B₀ + 3) * Real.log (2 * Q))]
      calc Real.exp (-(1 / 2 : ℝ) * V₀ ^ 2)
          ≤ Real.exp (-(A₀ + B₀ + 3) * Real.log (2 * Q)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (2 * Q) ^ (-(A₀ + B₀ + 3)) := by
            rw [Real.rpow_def_of_pos (by linarith : 0 < 2 * Q), mul_comm]
        _ ≤ Q ^ (-(A₀ + B₀ + 3)) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
            exact inv_anti₀ (by positivity)
              (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
    have hQ_pow : Q ^ (A₀ + B₀) * (2 * Q) * Q ^ (-(A₀ + B₀ + 3)) ≤ 2 * Q⁻¹ := by
      have h1 : Q ^ (A₀ + B₀) * Q * Q ^ (-(A₀ + B₀ + 3)) = Q ^ (-2 : ℝ) := by
        calc Q ^ (A₀ + B₀) * Q * Q ^ (-(A₀ + B₀ + 3))
            = Q ^ (A₀ + B₀) * Q ^ (1 : ℝ) * Q ^ (-(A₀ + B₀ + 3)) := by rw [Real.rpow_one]
          _ = Q ^ ((A₀ + B₀) + 1 + (-(A₀ + B₀ + 3))) := by
              rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
          _ = Q ^ (-2 : ℝ) := by congr 1; ring
      have h2 : Q ^ (-2 : ℝ) ≤ Q⁻¹ := by
        rw [← Real.rpow_neg_one Q]
        exact Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
      linarith [show Q ^ (A₀ + B₀) * (2 * Q) * Q ^ (-(A₀ + B₀ + 3)) =
        2 * (Q ^ (A₀ + B₀) * Q * Q ^ (-(A₀ + B₀ + 3))) by ring]
    have hV₀_tail : ∀ v ∈ (Set.Ioc (-V₀) V₀)ᶜ,
        Real.exp (-(1 / 2 : ℝ) * v ^ 2) ≤ Q ^ (-(A₀ + B₀ + 3)) := fun v hv ↦ by
      have hV_le : V₀ ≤ |v| := by
        rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
        rcases hv with hv1 | hv2
        · exact (le_neg.mpr hv1).trans (neg_le_abs v)
        · exact hv2.le.trans (le_abs_self v)
      have hv2 : V₀ ^ 2 ≤ v ^ 2 := by
        rw [← sq_abs v]; exact sq_le_sq' (by linarith) hV_le
      exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_V₀
    let K_c : ℝ := C₀ * (5 : ℝ) ^ B₀ * 2 * Real.exp 1 *
      ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2) * δ⁻¹ * Q⁻¹
    have hgauss4_int : Integrable fun v : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
      simpa only [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
    have hgauss4_val : ∫ v : ℝ, Real.exp (-(1 / 4 : ℝ) * v ^ 2) ≤ 4 := by
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h1 : ∫ v : ℝ, Real.exp (-(1 / 4 : ℝ) * v ^ 2) = 2 * Real.sqrt Real.pi := by
        simpa only [neg_mul] using (integral_gaussian (1 / 4 : ℝ)).trans (by
          rw [div_eq_mul_inv, show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, Real.sqrt_mul Real.pi_pos.le,
            hsqrt4]; ring)
      have hsqrt : Real.sqrt Real.pi ≤ 2 := by
        have hlt := Real.pi_lt_four
        calc Real.sqrt Real.pi ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hlt.le
          _ = 2 := hsqrt4
      linarith
    have hbd_tail : ∀ v ∈ (Set.Ioc (-V₀) V₀)ᶜ,
        ‖f v‖ ≤ K_c * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := fun v hv ↦ by
      calc ‖f v‖ ≤ (C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (2 * Q) * Real.exp 1 * δ⁻¹ *
            ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2)) *
            Real.exp (-(1 / 4 : ℝ) * v ^ 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := hf_all_bd v
        _ ≤ (C₀ * (5 : ℝ) ^ B₀ * Q ^ (A₀ + B₀) * (2 * Q) * Real.exp 1 * δ⁻¹ *
            ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2)) *
            Real.exp (-(1 / 4 : ℝ) * v ^ 2) * Q ^ (-(A₀ + B₀ + 3)) := by
            gcongr; exact hV₀_tail v hv
        _ = (C₀ * (5 : ℝ) ^ B₀ * Real.exp 1 * ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2) * δ⁻¹) *
              (Q ^ (A₀ + B₀) * (2 * Q) * Q ^ (-(A₀ + B₀ + 3))) *
              Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by ring
        _ ≤ (C₀ * (5 : ℝ) ^ B₀ * Real.exp 1 * ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2) * δ⁻¹) *
              (2 * Q⁻¹) * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by gcongr
        _ = K_c * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by dsimp only [K_c]; ring
    rw [norm_mul]
    calc ‖(2 * (Real.pi : ℂ))⁻¹‖ * ‖∫ v in (Set.Ioc (-V₀) V₀)ᶜ, f v‖
        ≤ 1 * ∫ v in (Set.Ioc (-V₀) V₀)ᶜ, ‖f v‖ :=
          mul_le_mul hnorm_inv (MeasureTheory.norm_integral_le_integral_norm _)
            (norm_nonneg _) zero_le_one
      _ ≤ ∫ v in (Set.Ioc (-V₀) V₀)ᶜ, K_c * Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
          rw [one_mul]
          refine MeasureTheory.setIntegral_mono_on hf_int.norm.integrableOn
            (hgauss4_int.const_mul K_c).integrableOn measurableSet_Ioc.compl hbd_tail
      _ = K_c * ∫ v in (Set.Ioc (-V₀) V₀)ᶜ, Real.exp (-(1 / 4 : ℝ) * v ^ 2) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ K_c * ∫ v : ℝ, Real.exp (-(1 / 4 : ℝ) * v ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact MeasureTheory.setIntegral_le_integral hgauss4_int
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      _ ≤ K_c * 4 := by gcongr
      _ = (C_tail * δ⁻¹) * Q⁻¹ := by dsimp only [C_tail, K_c]; ring
  calc ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ v : ℝ, f v‖
      = ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ v in Set.Ioc (-V₀) V₀, f v) +
          (2 * (Real.pi : ℂ))⁻¹ * (∫ v in (Set.Ioc (-V₀) V₀)ᶜ, f v)‖ := by
        rw [← hsplit, mul_add]
    _ ≤ ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ v in Set.Ioc (-V₀) V₀, f v‖ +
          ‖(2 * (Real.pi : ℂ))⁻¹ * ∫ v in (Set.Ioc (-V₀) V₀)ᶜ, f v‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hcore htail

/-- Ingham zero-detection dichotomy: for `Q ≥ Q₀(ε)` and `1/2 + δ₀ ≤ σ < 1`, every critical-strip
zero `ρ` with `(χ ≠ 1 ∨ 2 log(2Q) + 4 ≤ |ρ.im|)` satisfies either the Class I Dirichlet-polynomial
lower bound `1/4 ≤ ‖S_I‖` or the Class II critical-line integral lower bound. -/
theorem ingham_zero_dichotomy {ε : ℝ} (hε : 0 < ε) :
    let δ₀ : ℝ := min (1 / 8) (ε / 8)
    let η : ℝ := min (1 / 8) (ε / 64)
    ∃ C₀ A₀ B₀ Q₀ : ℝ, 0 < C₀ ∧ 1 ≤ A₀ ∧ 1 ≤ B₀ ∧ 4 ≤ Q₀ ∧
      ∀ {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) {σ T : ℝ} {ρ : ℂ},
        1 ≤ T → Q₀ ≤ (l : ℝ) * T → 1 / 2 + δ₀ ≤ σ → σ ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ T →
        χ.LFunction ρ = 0 → (χ ≠ 1 ∨ 2 * Real.log (2 * ((l : ℝ) * T)) + 4 ≤ |ρ.im|) →
        let Q : ℝ := (l : ℝ) * T
        let X : ℕ := ⌈Q⌉₊
        let Y : ℝ := Q ^ (3 / (2 * (2 - σ)))
        let Y₁ : ℕ := ⌊Y ^ (1 + η)⌋₊
        let V₀ : ℝ := Real.sqrt (2 * (A₀ + B₀ + 3) * Real.log (2 * Q)) + 2
        1 / 4 ≤ ‖∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)‖ ∨
        1 / 4 ≤ (Real.exp 1 / (2 * Real.pi * δ₀)) * Y ^ (1 / 2 - σ) *
          ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
            ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ *
            ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ := by
  intro δ₀ η
  obtain ⟨C₀, A₀, B₀, hC₀, hA₀, hB₀, hstrip⟩ := exists_norm_LFunction_half_bound
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_hi : η ≤ 1 / 8 := min_le_left _ _
  let A_tail : ℝ := ((⌈4 / η⌉₊ + 4 : ℕ) : ℝ)
  let S₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  let C_tail : ℝ :=
    4 * (C₀ * (5 : ℝ) ^ B₀ * 2 * Real.exp 1 * ((⌈B₀⌉₊.factorial : ℝ) * Real.exp 2))
  let Q₀ : ℝ := max (max 4 (2 ^ η⁻¹))
    (max (8 * Real.exp 1) (max (8 * Real.exp (A_tail ^ 2) * S₂) (8 * C_tail * δ₀⁻¹)))
  have hQ₀_4 : 4 ≤ Q₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨C₀, A₀, B₀, Q₀, hC₀, hA₀, hB₀, hQ₀_4, ?_⟩
  intro l _ χ σ T ρ hT hQQ₀ hσ_lo hρ_lo hρ_hi hρ_im hL hcond Q X Y Y₁ V₀
  have hQ4 : 4 ≤ Q := hQ₀_4.trans hQQ₀
  have hQ1 : 1 ≤ Q := by linarith
  have hlQ : (l : ℝ) ≤ Q := by dsimp only [Q]; nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hTQ : T ≤ Q := by
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (NeZero.pos l)
    dsimp only [Q]; nlinarith
  have hX1 : 1 ≤ X := Nat.one_le_ceil_iff.mpr (by linarith)
  have hXQ : (X : ℝ) ≤ 2 * Q := by
    have : (X : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hexp_lo : 1 ≤ 3 / (2 * (2 - σ)) := by
    have hσ1 : σ < 1 := by linarith
    have hden_pos : 0 < 2 * (2 - σ) := by linarith
    rw [le_div_iff₀ hden_pos]; linarith
  have hQY : Q ≤ Y := by
    dsimp only [Y]
    calc Q = Q ^ (1 : ℝ) := (Real.rpow_one Q).symm
      _ ≤ Q ^ (3 / (2 * (2 - σ))) := Real.rpow_le_rpow_of_exponent_le hQ1 hexp_lo
  have hY1 : 1 ≤ Y := hQ1.trans hQY
  have hXY : X ≤ Y₁ := by
    have h2Q : 2 ^ η⁻¹ ≤ Q := ((le_max_right _ _).trans (le_max_left _ _)).trans hQQ₀
    have hQ_η : 2 ≤ Q ^ η := by
      have := Real.rpow_le_rpow (by positivity) h2Q hη_pos.le
      rwa [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hη_pos.ne', Real.rpow_one] at this
    have hXQ' : (X : ℝ) ≤ Y ^ (1 + η) := by
      have hQ_1η : 2 * Q ≤ Q ^ (1 + η) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]; nlinarith
      exact hXQ.trans (hQ_1η.trans (Real.rpow_le_rpow (by linarith) hQY (by positivity)))
    exact Nat.le_floor hXQ'
  have hexp_hi : 3 / (2 * (2 - σ)) ≤ 3 / 2 := by
    have hσ1 : σ < 1 := by linarith
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hY_hi : Y ≤ Q ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 hexp_hi
  let I₂ : ℂ := (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ,
    χ.LFunction (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
      truncatedMoebiusMollifier χ X (ρ + ((2 : ℂ) + (t : ℂ) * Complex.I)) *
      (Complex.exp (((2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) / ((2 : ℂ) + (t : ℂ) * Complex.I)) *
      (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)
  let I_left : ℂ := (2 * (Real.pi : ℂ))⁻¹ * ∫ v : ℝ,
    χ.LFunction (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
      truncatedMoebiusMollifier χ X (ρ + (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
      (Complex.exp ((((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
        (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
      (Y : ℂ) ^ (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * Complex.I)
  let S_I : ℂ := ∑ n ∈ Finset.Ioc X Y₁, inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ)
  let W_tail : ℂ := ∑' n : ℕ, if Y₁ < n then inghamCoeff X Y n * χ n * (n : ℂ) ^ (-ρ) else 0
  have hright : I₂ = 1 + (inghamSmoothingWeight Y⁻¹ - 1) + S_I + W_tail := by
    have hexp := ingham_right_line_expansion χ hX1 hXY hY1 (by linarith) (ρ := ρ)
    dsimp only [I₂, S_I, W_tail]
    rw [hexp]; ring
  have hE1 : ‖inghamSmoothingWeight Y⁻¹ - 1‖ ≤ 1 / 8 := by
    have h8e : 8 * Real.exp 1 ≤ Q :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hQQ₀
    calc ‖inghamSmoothingWeight Y⁻¹ - 1‖ ≤ Real.exp 1 * Y⁻¹ :=
          norm_inghamSmoothingWeight_inv_sub_one_le hY1
      _ ≤ Real.exp 1 * Q⁻¹ := by gcongr
      _ ≤ 1 / 8 := by
          rw [mul_inv_le_iff₀ (by linarith)]; linarith
  have hE3 : ‖W_tail‖ ≤ 1 / 8 := by
    have h8S : 8 * Real.exp (A_tail ^ 2) * S₂ ≤ Q :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQQ₀
    have hbd := ingham_tail_right_bound χ X hQ1 hQY hη_pos hη_hi (by linarith) (ρ := ρ)
    refine hbd.trans ?_
    rw [mul_inv_le_iff₀ (by linarith)]; linarith
  have hleft_bd : ‖I₂‖ ≤ ‖I_left‖ + 1 / 8 := by
    by_cases hχ : χ = 1
    · subst hχ
      have him_ge : 2 * Real.log (2 * Q) + 4 ≤ |ρ.im| := hcond.resolve_left (by simp)
      have hlog2Q : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith)
      have him_ge4 : 4 ≤ |ρ.im| := by linarith
      have him_ge1 : 1 ≤ |ρ.im| := by linarith
      have hL₀_sq : 16 * Real.log (2 * Q) + 16 ≤ ρ.im ^ 2 := by
        rw [← sq_abs ρ.im]
        nlinarith [sq_nonneg (2 * Real.log (2 * Q))]
      have hexp_im : Real.exp (-ρ.im ^ 2) ≤ (2 * Q) ^ (-16 : ℝ) * Real.exp (-16) := by
        calc Real.exp (-ρ.im ^ 2)
            ≤ Real.exp (-(16 * Real.log (2 * Q) + 16)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (Real.log (2 * Q) * (-16 : ℝ)) * Real.exp (-16) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = (2 * Q) ^ (-16 : ℝ) * Real.exp (-16) := by
              rw [Real.rpow_def_of_pos (by linarith : 0 < 2 * Q)]
      have hQ_pow : 4 * Real.exp 5 * (X : ℝ) * Y ^ (1 / 2 : ℝ) * Real.exp (-ρ.im ^ 2) ≤
          8 * Real.exp (-11) := by
        have hY12 : Y ^ (1 / 2 : ℝ) ≤ Q := by
          calc Y ^ (1 / 2 : ℝ) ≤ (Q ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by linarith) hY_hi (by norm_num)
            _ = Q ^ (3 / 4 : ℝ) := by rw [← Real.rpow_mul (by linarith)]; norm_num
            _ ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
            _ = Q := Real.rpow_one Q
        have hQ16 : (2 * Q) ^ (-16 : ℝ) ≤ Q ^ (-2 : ℝ) := by
          calc (2 * Q) ^ (-16 : ℝ) ≤ Q ^ (-16 : ℝ) := by
                rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
                exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by linarith) (by linarith)
                  (by norm_num))
            _ ≤ Q ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
        have hQ2_eq : Q ^ (2 : ℕ) * Q ^ (-2 : ℝ) = 1 := by
          rw [← Real.rpow_natCast Q 2, ← Real.rpow_add (by linarith)]; norm_num
        have hexp516 : Real.exp 5 * Real.exp (-16) = Real.exp (-11) := by
          rw [← Real.exp_add]; norm_num
        calc 4 * Real.exp 5 * (X : ℝ) * Y ^ (1 / 2 : ℝ) * Real.exp (-ρ.im ^ 2)
            ≤ 4 * Real.exp 5 * (2 * Q) * Q * ((2 * Q) ^ (-16 : ℝ) * Real.exp (-16)) := by gcongr
          _ ≤ 4 * Real.exp 5 * (2 * Q) * Q * (Q ^ (-2 : ℝ) * Real.exp (-16)) := by gcongr
          _ = 8 * (Real.exp 5 * Real.exp (-16)) * (Q ^ (2 : ℕ) * Q ^ (-2 : ℝ)) := by ring
          _ = 8 * Real.exp (-11) := by rw [hexp516, hQ2_eq, mul_one]
      have hexp11 : 8 * Real.exp (-11) ≤ 1 / 8 := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he11 : (64 : ℝ) ≤ Real.exp 11 := by
          have : (2 : ℝ) ^ (11 : ℕ) ≤ (Real.exp 1) ^ (11 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) he2 11
          rw [← Real.exp_natCast_mul, mul_one] at this
          norm_num at this
          linarith
        rw [Real.exp_neg]
        calc 8 * (Real.exp 11)⁻¹ ≤ 8 * (64 : ℝ)⁻¹ := by gcongr
          _ = 1 / 8 := by norm_num
      have hshift := norm_ingham_contour_left_integral_le_one X hY1 hL (by linarith) hρ_hi him_ge1
      exact hshift.trans (add_le_add le_rfl (hQ_pow.trans hexp11))
    · have hshift := norm_ingham_contour_left_integral_le_of_ne_one hχ X hY1 hL
        (by linarith) hρ_hi
      exact hshift.trans (le_add_of_nonneg_right (by norm_num))
  have htrunc := ingham_left_line_truncation χ hC₀ hA₀ hB₀ hstrip hQ1 hlQ hTQ hXQ hY1
    hδ₀_pos hσ_lo hρ_lo hρ_hi hρ_im
  have hE4 : (C_tail * δ₀⁻¹) * Q⁻¹ ≤ 1 / 8 := by
    have h8C : 8 * C_tail * δ₀⁻¹ ≤ Q :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQQ₀
    rw [mul_inv_le_iff₀ (by linarith)]; linarith
  have h1_le : (1 : ℝ) ≤ ‖I₂‖ + ‖inghamSmoothingWeight Y⁻¹ - 1‖ + ‖S_I‖ + ‖W_tail‖ := by
    have h1eq : (1 : ℂ) = I₂ - (inghamSmoothingWeight Y⁻¹ - 1) - S_I - W_tail := by
      rw [hright]; ring
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖I₂ - (inghamSmoothingWeight Y⁻¹ - 1) - S_I - W_tail‖ := by conv_lhs => rw [h1eq]
      _ ≤ ‖I₂ - (inghamSmoothingWeight Y⁻¹ - 1) - S_I‖ + ‖W_tail‖ := norm_sub_le _ _
      _ ≤ (‖I₂ - (inghamSmoothingWeight Y⁻¹ - 1)‖ + ‖S_I‖) + ‖W_tail‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (‖I₂‖ + ‖inghamSmoothingWeight Y⁻¹ - 1‖) + ‖S_I‖ + ‖W_tail‖ :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
  set I_core : ℝ := (Real.exp 1 / (2 * Real.pi * δ₀)) * Y ^ (1 / 2 - σ) *
    ∫ v in (-V₀)..V₀, Real.exp (-v ^ 2) *
      ‖χ.LFunction ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖ *
      ‖truncatedMoebiusMollifier χ X ((1 / 2 : ℂ) + ((ρ.im + v : ℝ) : ℂ) * Complex.I)‖
  have hsum_main : 1 / 2 ≤ ‖S_I‖ + I_core := by
    have hI_left_le : ‖I_left‖ ≤ I_core + 1 / 8 := htrunc.trans (add_le_add le_rfl hE4)
    linarith
  by_cases hI : 1 / 4 ≤ ‖S_I‖
  · exact Or.inl hI
  · right; linarith

end DirichletCharacter
