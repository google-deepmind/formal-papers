module

public import Mathlib.NumberTheory.Chebyshev
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaPartialFraction
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HannKernel
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Basic
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RiemannHeightCert

/-!
# Windowed Explicit Formula Lower Bound for Chebyshev's $\psi(x)$

This module establishes an unconditional, contour-free explicit formula lower bound for
`Chebyshev.psi x` using the compactly supported Hann smoothing kernel from `HannKernel`.

Combining `smoothed_vonMangoldt_eq_integral`,
`ZetaPartialFraction.logDeriv_riemannZeta_eq_of_re_pos`,
and `Complex.digamma_eq_gaussSeries` on the single vertical line $\mathrm{Re}\,s = 2$, we obtain
`Nat.ExplicitPrimeAbundancy.psi_ge_of_hannKernel`:
for $h > 0$ and $e^h < x$,
$$\psi(x) \ge x\left(1 - \frac{h}{2}\right)
  - \sum_{\rho} m(\rho)\, x^{\mathrm{Re}\,\rho} \frac{\|M_h(\rho)\|}{\|\rho\|} - 3.$$
-/

open Real Complex Set MeasureTheory Filter Finset
open ArithmeticFunction hiding log id

namespace Nat.ExplicitPrimeAbundancy

/-! ### Digamma Tail and Zero Sum Bounds on $\mathrm{Re}\,s = 2$ -/

private lemma toNat_divisor_zetaEntireCompletion_one_sub (ρ : ℂ) :
    (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (1 - ρ)).toNat =
      (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat := by
  have h :=
    TauCeti.LFunctions.riemannZetaData_hasFunctionalEquation.divisor_entireCompletion_one_sub
      TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation ρ
  rw [TauCeti.LFunctions.riemannZetaData_dual,
    TauCeti.LFunctions.riemannZetaData_entireCompletion] at h
  exact congrArg Int.toNat h

private lemma integral_digamma_tail {x h : ℝ} (hh : 0 < h) (hx : Real.exp h < x) :
    let G : ℕ → ℝ → ℂ := fun k t ↦
      ((((2 * (k + 2) : ℕ) : ℂ)⁻¹ -
        ((2 : ℂ) + (t : ℂ) * I + ((2 * (k + 1) : ℕ) : ℂ))⁻¹) *
        (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
        (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)))
    Integrable (fun t : ℝ ↦ ∑' k : ℕ, G k t) ∧
    -(1 / 2 : ℝ) ≤
      (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, ∑' k : ℕ, G k t).re := by
  intro G
  have hx0 : 0 < x := lt_trans (Real.exp_pos h) hx
  obtain ⟨C, hC0, hC⟩ := exists_bound_hannKernel_div_two hh
  have hG_bound : ∀ (k : ℕ) (t : ℝ),
      ‖G k t‖ ≤ (x ^ (2 : ℝ) * C / (4 * ((k + 2 : ℕ) : ℝ) ^ 2)) / (1 + t ^ 2) := by
    intro k t
    dsimp [G]
    set s : ℂ := (2 : ℂ) + (t : ℂ) * I
    have hdiff : (((2 * (k + 2) : ℕ) : ℂ)⁻¹ - (s + ((2 * (k + 1) : ℕ) : ℂ))⁻¹) =
        ((t : ℂ) * I) / (((2 * (k + 2) : ℕ) : ℂ) * (s + ((2 * (k + 1) : ℕ) : ℂ))) := by
      have h1 : ((2 * (k + 2) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : s + ((2 * (k + 1) : ℕ) : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp [s] at this
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsum : s + ((2 * (k + 1) : ℕ) : ℂ) - ((2 * (k + 2) : ℕ) : ℂ) =
          (t : ℂ) * I := by
        dsimp [s]; push_cast; ring
      field_simp [h1, h2]
      linear_combination hsum
    have hre_den : ((2 * (k + 2) : ℕ) : ℝ) ≤ ‖s + ((2 * (k + 1) : ℕ) : ℂ)‖ := by
      have hre : (s + ((2 * (k + 1) : ℕ) : ℂ)).re = ((2 * (k + 2) : ℕ) : ℝ) := by
        simp [s]; ring
      calc ((2 * (k + 2) : ℕ) : ℝ) = |(s + ((2 * (k + 1) : ℕ) : ℂ)).re| := by
            rw [hre, abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ ‖s + ((2 * (k + 1) : ℕ) : ℂ)‖ := Complex.abs_re_le_norm _
    have hnorm_diff :
        ‖(((2 * (k + 2) : ℕ) : ℂ)⁻¹ - (s + ((2 * (k + 1) : ℕ) : ℂ))⁻¹)‖ ≤
        |t| / (4 * ((k + 2 : ℕ) : ℝ) ^ 2) := by
      rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Complex.norm_natCast]
      have hden_ge : 4 * ((k + 2 : ℕ) : ℝ) ^ 2 ≤
          ((2 * (k + 2) : ℕ) : ℝ) * ‖s + ((2 * (k + 1) : ℕ) : ℂ)‖ := by
        have hmul : ((2 * (k + 2) : ℕ) : ℝ) * ((2 * (k + 2) : ℕ) : ℝ) =
            4 * ((k + 2 : ℕ) : ℝ) ^ 2 := by push_cast; ring
        rw [← hmul]
        exact mul_le_mul_of_nonneg_left hre_den (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_left (abs_nonneg t) (by positivity) hden_ge
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hsre : s.re = 2 := by simp [s]
    rw [hsre]
    have ht_le : |t| / (1 + t ^ 2) ^ 2 ≤ 1 / (1 + t ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : |t| ≤ 1 + t ^ 2 := by
        rcases le_total t 0 with ht0 | ht0
        · rw [abs_of_nonpos ht0]; nlinarith [sq_nonneg (t + 1)]
        · rw [abs_of_nonneg ht0]; nlinarith [sq_nonneg (t - 1)]
      nlinarith [sq_nonneg t]
    calc ‖((2 * (k + 2) : ℕ) : ℂ)⁻¹ - (s + ((2 * (k + 1) : ℕ) : ℂ))⁻¹‖ *
            x ^ (2 : ℝ) *
            ‖hannKernel h s / s‖
        ≤ (|t| / (4 * ((k + 2 : ℕ) : ℝ) ^ 2)) * x ^ (2 : ℝ) * (C / (1 + t ^ 2) ^ 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hnorm_diff (by positivity))
            (hC t) (norm_nonneg _) (by positivity)
      _ = (x ^ (2 : ℝ) * C / (4 * ((k + 2 : ℕ) : ℝ) ^ 2)) * (|t| / (1 + t ^ 2) ^ 2) := by ring
      _ ≤ (x ^ (2 : ℝ) * C / (4 * ((k + 2 : ℕ) : ℝ) ^ 2)) * (1 / (1 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left ht_le (by positivity)
      _ = (x ^ (2 : ℝ) * C / (4 * ((k + 2 : ℕ) : ℝ) ^ 2)) / (1 + t ^ 2) := by ring
  have hG_cont : ∀ k : ℕ, Continuous (G k) := by
    intro k
    dsimp [G]
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · refine continuous_const.sub (Continuous.inv₀ (by fun_prop) fun t ↦ ?_)
      intro h0; have := congrArg Complex.re h0; simp at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
    · refine Continuous.div (continuous_hannKernel_two h) (by fun_prop) fun t ↦ ?_
      intro h0; have := congrArg Complex.re h0; simp at this
  have hG_int : ∀ k : ℕ, Integrable (G k) := by
    intro k
    have hbase : Integrable (fun t : ℝ ↦
        (x ^ (2 : ℝ) * C / (4 * ((k + 2 : ℕ) : ℝ) ^ 2)) / (1 + t ^ 2)) := by
      convert integrable_inv_one_add_sq.const_mul
        (x ^ (2 : ℝ) * C / (4 * ((k + 2 : ℕ) : ℝ) ^ 2)) using 1
      ext t; ring
    exact hbase.mono' (hG_cont k).aestronglyMeasurable (Eventually.of_forall fun t ↦ hG_bound k t)
  have hinv2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) := by
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
      simp [one_div]
    exact (summable_nat_add_iff 2).mpr h1
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ t : ℝ, ‖G k t‖) := by
    set K0 : ℝ := (x ^ (2 : ℝ) * C / 4) * ∫ t : ℝ, (1 + t ^ 2)⁻¹
    refine Summable.of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hinv2.mul_left K0)
    have hbase : Integrable (fun t : ℝ ↦
        (x ^ (2 : ℝ) * C / (4 * ((k + 2 : ℕ) : ℝ) ^ 2)) / (1 + t ^ 2)) := by
      convert integrable_inv_one_add_sq.const_mul
        (x ^ (2 : ℝ) * C / (4 * ((k + 2 : ℕ) : ℝ) ^ 2)) using 1
      ext t; ring
    have hle := integral_mono (hG_int k).norm hbase (hG_bound k)
    calc ∫ t : ℝ, ‖G k t‖
        ≤ ∫ t : ℝ, (x ^ (2 : ℝ) * C / (4 * ((k + 2 : ℕ) : ℝ) ^ 2)) / (1 + t ^ 2) := hle
      _ = K0 * (1 / ((k + 2 : ℕ) : ℝ) ^ 2) := by
          simp_rw [div_eq_mul_inv, MeasureTheory.integral_const_mul]
          dsimp [K0]; ring
  have hcoeff_sum : Summable (fun k : ℕ ↦ x ^ (2 : ℝ) * C / (4 * ((k + 2 : ℕ) : ℝ) ^ 2)) := by
    refine (hinv2.mul_left (x ^ (2 : ℝ) * C / 4)).congr fun k ↦ ?_; ring
  have hint_tsum : Integrable (fun t : ℝ ↦ ∑' k : ℕ, G k t) := by
    have hcont_tsum : Continuous (fun t : ℝ ↦ ∑' k : ℕ, G k t) := by
      refine continuous_tsum hG_cont hcoeff_sum fun k t ↦ ?_
      calc ‖G k t‖ ≤ (x ^ (2 : ℝ) * C / (4 * ((k + 2 : ℕ) : ℝ) ^ 2)) / (1 + t ^ 2) := hG_bound k t
        _ ≤ x ^ (2 : ℝ) * C / (4 * ((k + 2 : ℕ) : ℝ) ^ 2) :=
            _root_.div_le_self (by positivity) (by nlinarith [sq_nonneg t])
    set M0 : ℝ := ∑' k : ℕ, x ^ (2 : ℝ) * C / (4 * ((k + 2 : ℕ) : ℝ) ^ 2)
    refine (integrable_inv_one_add_sq.const_mul M0).mono' hcont_tsum.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    have hnorm_sum : Summable (fun k : ℕ ↦ ‖G k t‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ (hG_bound k t).trans
          (_root_.div_le_self (by positivity) (by nlinarith [sq_nonneg t])))
        hcoeff_sum
    calc ‖∑' k : ℕ, G k t‖ ≤ ∑' k : ℕ, ‖G k t‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, (x ^ (2 : ℝ) * C / (4 * ((k + 2 : ℕ) : ℝ) ^ 2)) * (1 + t ^ 2)⁻¹ :=
          Summable.tsum_le_tsum (fun k ↦ by simpa [div_eq_mul_inv] using hG_bound k t) hnorm_sum
            (hcoeff_sum.mul_right _)
      _ = M0 * (1 + t ^ 2)⁻¹ := by rw [tsum_mul_right]
  refine ⟨hint_tsum, ?_⟩
  have hhas := (MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hsum_norm).mul_left
    ((2 * Real.pi : ℝ)⁻¹ : ℂ)
  have hterm_eval : ∀ k : ℕ, ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, G k t =
      (((2 * (k + 2) : ℕ) : ℂ)⁻¹) -
        ((x : ℂ) ^ (-((2 * (k + 1) : ℕ) : ℂ)) *
          hannKernel h (-((2 * (k + 1) : ℕ) : ℂ)) - 1) /
          (-((2 * (k + 1) : ℕ) : ℂ)) := by
    intro k
    have hint1 : Integrable (fun t : ℝ ↦ ((2 * (k + 2) : ℕ) : ℂ)⁻¹ *
        ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
          (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)))) := by
      have h1 := integrable_cpow_hannKernel_div hh hx0
      exact h1.const_mul _
    have hint2 : Integrable (fun t : ℝ ↦
        ((2 : ℂ) + (t : ℂ) * I + ((2 * (k + 1) : ℕ) : ℂ))⁻¹ *
        ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
          (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)))) := by
      have h1 := integrable_cpow_hannKernel_div hh hx0
      refine h1.norm.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
      · refine Continuous.aestronglyMeasurable ?_
        refine Continuous.mul (Continuous.inv₀ (by fun_prop) fun t ↦ ?_)
          (Continuous.mul (Continuous.const_cpow (by fun_prop)
            (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne')))
            (Continuous.div (continuous_hannKernel_two h) (by fun_prop) fun t ↦ ?_))
        · intro h0; have := congrArg Complex.re h0; simp at this
          linarith [Nat.cast_nonneg (α := ℝ) k]
        · intro h0; have := congrArg Complex.re h0; simp at this
      · rw [norm_mul, norm_inv]
        have hge1 : 1 ≤ ‖(2 : ℂ) + (t : ℂ) * I + ((2 * (k + 1) : ℕ) : ℂ)‖ := by
          have hre : ((2 : ℂ) + (t : ℂ) * I + ((2 * (k + 1) : ℕ) : ℂ)).re =
              2 + 2 * (k + 1 : ℝ) := by
            simp
          calc (1 : ℝ) ≤ |((2 : ℂ) + (t : ℂ) * I + ((2 * (k + 1) : ℕ) : ℂ)).re| := by
                rw [hre, abs_of_nonneg (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
            _ ≤ _ := Complex.abs_re_le_norm _
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hge1)
    have hsplit_G : G k = fun t : ℝ ↦
        ((2 * (k + 2) : ℕ) : ℂ)⁻¹ * ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
          (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I))) -
        ((2 : ℂ) + (t : ℂ) * I + ((2 * (k + 1) : ℕ) : ℂ))⁻¹ *
          ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
          (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I))) := by
      ext t; dsimp [G]; ring
    rw [hsplit_G, MeasureTheory.integral_sub hint1 hint2, mul_sub,
      MeasureTheory.integral_const_mul, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ)⁻¹ : ℂ),
      mul_assoc, mellinInv_kernel_one hh hx, mul_one]
    congr 1
    set α : ℂ := -((2 * (k + 1) : ℕ) : ℂ)
    have hα_re : α.re < 2 := by simp [α]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hα_ne : α ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [α] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpole := mellinInv_kernel_pole hh hx hα_re hα_ne
    rw [← hpole]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp [α]; rw [sub_neg_eq_add, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have hsum_eq := hhas.tsum_eq.symm
  simp_rw [hterm_eval] at hsum_eq
  rw [hsum_eq]
  exact re_tsum_digamma_tail_ge hh hx

private lemma bound_paired_inv_on_two (ρ : zetaZeroSupport) (t : ℝ) :
    ‖(((2 : ℂ) + (t : ℂ) * I - (ρ : ℂ))⁻¹ +
        ((2 : ℂ) + (t : ℂ) * I - (1 - (ρ : ℂ)))⁻¹)‖ ≤
      10 * (1 + t ^ 2) / ‖(ρ : ℂ)‖ ^ 2 := by
  have hρ := Set.mem_Ioo.mp
    (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
      (mem_zetaZeroSupport_iff.mp ρ.property))
  have him_gt : (27 / 2 : ℝ) < |(ρ : ℂ).im| := abs_im_gt_of_zetaZeroSupport ρ
  set s : ℂ := (2 : ℂ) + (t : ℂ) * I
  set β : ℝ := (ρ : ℂ).re
  set γ : ℝ := (ρ : ℂ).im
  have hs1_ne : s - (ρ : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [s] at this; linarith
  have hs2_ne : s - (1 - (ρ : ℂ)) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [s] at this; linarith
  have hadd : (s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹ =
      (2 * s - 1) / ((s - (ρ : ℂ)) * (s - (1 - (ρ : ℂ)))) := by
    field_simp [hs1_ne, hs2_ne]; ring
  rw [hadd, norm_div, norm_mul]
  have hnum : ‖2 * s - 1‖ ^ 2 ≤ 9 * (1 + t ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq]; simp [s, Complex.normSq_apply]; nlinarith
  have hnum_le : ‖2 * s - 1‖ ≤ 3 * Real.sqrt (1 + t ^ 2) := by
    have : ‖2 * s - 1‖ ^ 2 ≤ (3 * Real.sqrt (1 + t ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    nlinarith [norm_nonneg (2 * s - 1), Real.sqrt_nonneg (1 + t ^ 2)]
  have h1 : 1 + (t - γ) ^ 2 ≤ ‖s - (ρ : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have : Complex.normSq (s - (ρ : ℂ)) = (2 - β) ^ 2 + (t - γ) ^ 2 := by
      simp [s, β, γ, Complex.normSq_apply]; ring
    rw [this]; nlinarith
  have h2 : 1 + (t + γ) ^ 2 ≤ ‖s - (1 - (ρ : ℂ))‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have : Complex.normSq (s - (1 - (ρ : ℂ))) = (1 + β) ^ 2 + (t + γ) ^ 2 := by
      simp [s, β, γ, Complex.normSq_apply]; ring
    rw [this]; nlinarith
  have hpeetre1 : γ ^ 2 ≤ 2 * (1 + (t - γ) ^ 2) * (1 + t ^ 2) := by
    have : γ ^ 2 ≤ 2 * (t - γ) ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (2 * t - γ)]
    nlinarith [sq_nonneg (t - γ), sq_nonneg t]
  have hpeetre2 : γ ^ 2 ≤ 2 * (1 + (t + γ) ^ 2) * (1 + t ^ 2) := by
    have : γ ^ 2 ≤ 2 * (t + γ) ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (2 * t + γ)]
    nlinarith [sq_nonneg (t + γ), sq_nonneg t]
  have hmax : γ ^ 2 ≤ (t - γ) ^ 2 ∨ γ ^ 2 ≤ (t + γ) ^ 2 := by
    rcases le_total 0 (t * γ) with htg | htg
    · right; nlinarith [sq_nonneg t]
    · left; nlinarith [sq_nonneg t]
  have hden_sq : γ ^ 4 ≤
      2 * (1 + t ^ 2) * (‖s - (ρ : ℂ)‖ * ‖s - (1 - (ρ : ℂ))‖) ^ 2 := by
    rw [mul_pow]
    rcases hmax with hm | hm
    · have ha : γ ^ 2 ≤ ‖s - (ρ : ℂ)‖ ^ 2 := by linarith
      have hb : γ ^ 2 ≤ 2 * ‖s - (1 - (ρ : ℂ))‖ ^ 2 * (1 + t ^ 2) := by
        nlinarith [sq_nonneg t]
      nlinarith [sq_nonneg γ, sq_nonneg ‖s - (ρ : ℂ)‖]
    · have hb : γ ^ 2 ≤ ‖s - (1 - (ρ : ℂ))‖ ^ 2 := by linarith
      have ha : γ ^ 2 ≤ 2 * ‖s - (ρ : ℂ)‖ ^ 2 * (1 + t ^ 2) := by
        nlinarith [sq_nonneg t]
      nlinarith [sq_nonneg γ, sq_nonneg ‖s - (1 - (ρ : ℂ))‖]
  have hγ2_ge : ‖(ρ : ℂ)‖ ^ 2 ≤ 2 * γ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hγ1 : 1 ≤ γ ^ 2 := by
      have : (1 : ℝ) ≤ |γ| := by linarith
      nlinarith [sq_abs γ]
    dsimp [β, γ]; nlinarith
  have hden_lb : ‖(ρ : ℂ)‖ ^ 2 / (3 * Real.sqrt (1 + t ^ 2)) ≤
      ‖s - (ρ : ℂ)‖ * ‖s - (1 - (ρ : ℂ))‖ := by
    have hsq_lb : (‖(ρ : ℂ)‖ ^ 2) ^ 2 ≤
        (3 * Real.sqrt (1 + t ^ 2) * (‖s - (ρ : ℂ)‖ * ‖s - (1 - (ρ : ℂ))‖)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have : (‖(ρ : ℂ)‖ ^ 2) ^ 2 ≤ 4 * γ ^ 4 := by
        nlinarith [sq_nonneg γ, norm_nonneg (ρ : ℂ)]
      nlinarith [sq_nonneg t, sq_nonneg (‖s - (ρ : ℂ)‖ * ‖s - (1 - (ρ : ℂ))‖)]
    rw [div_le_iff₀ (by positivity)]
    have hprod_nn : 0 ≤ 3 * Real.sqrt (1 + t ^ 2) * (‖s - (ρ : ℂ)‖ * ‖s - (1 - (ρ : ℂ))‖) := by
      positivity
    nlinarith [sq_nonneg (‖(ρ : ℂ)‖ ^ 2), hprod_nn]
  have hρ_pos : 0 < ‖(ρ : ℂ)‖ ^ 2 := by
    have : (0 : ℝ) < |γ| := by linarith
    have : 0 < ‖(ρ : ℂ)‖ := lt_of_lt_of_le this (Complex.abs_im_le_norm _)
    positivity
  calc ‖2 * s - 1‖ / (‖s - (ρ : ℂ)‖ * ‖s - (1 - (ρ : ℂ))‖)
      ≤ (3 * Real.sqrt (1 + t ^ 2)) / (‖(ρ : ℂ)‖ ^ 2 / (3 * Real.sqrt (1 + t ^ 2))) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_lb
    _ = 9 * (1 + t ^ 2) / ‖(ρ : ℂ)‖ ^ 2 := by
        rw [div_div_eq_mul_div,
          show 3 * Real.sqrt (1 + t ^ 2) * (3 * Real.sqrt (1 + t ^ 2)) =
            9 * (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) by ring,
          Real.mul_self_sqrt (by positivity)]
    _ ≤ 10 * (1 + t ^ 2) / ‖(ρ : ℂ)‖ ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith [sq_nonneg t]

private lemma summable_hannKernel_div_zero {x h : ℝ} (hh : 0 < h) (hx1 : 1 ≤ x) :
    Summable (fun ρ : zetaZeroSupport ↦
      ((MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
        x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)) := by
  set w : ℝ := 2 * Real.pi / h
  have hw_pos : 0 < w := by dsimp [w]; positivity
  set C : ℝ := max (1 + 2 * (w ^ 2 + 1)) (4 * w ^ 3 / Real.pi)
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine Summable.of_nonneg_of_le (fun ρ ↦ by positivity) (fun ρ ↦ ?_)
    ((summable_zetaZeroMult_div_norm_sq.mul_left x).mul_right C)
  have hρ := Set.mem_Ioo.mp
    (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
      (mem_zetaZeroSupport_iff.mp ρ.property))
  have him_gt : (27 / 2 : ℝ) < |(ρ : ℂ).im| := abs_im_gt_of_zetaZeroSupport ρ
  have hγ1 : 1 ≤ (ρ : ℂ).im ^ 2 := by
    have : (1 : ℝ) ≤ |(ρ : ℂ).im| := by linarith
    nlinarith [sq_abs (ρ : ℂ).im]
  have hρ_norm1 : 1 ≤ ‖(ρ : ℂ)‖ := by linarith [Complex.abs_im_le_norm (ρ : ℂ)]
  have hρ_sq_le : ‖(ρ : ℂ)‖ ^ 2 ≤ 2 * (ρ : ℂ).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
  have hkern : ‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ ≤ C / ‖(ρ : ℂ)‖ ^ 2 := by
    by_cases hsmall : (ρ : ℂ).im ^ 2 ≤ 2 * (w ^ 2 + 1)
    · have hnorm_sq : ‖(ρ : ℂ)‖ ^ 2 ≤ 1 + 2 * (w ^ 2 + 1) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
      have hnorm_le : ‖(ρ : ℂ)‖ ≤ 1 + 2 * (w ^ 2 + 1) := by nlinarith
      calc ‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖
          ≤ 1 / ‖(ρ : ℂ)‖ :=
            div_le_div_of_nonneg_right (norm_hannKernel_le_one hh hρ.1.le) (norm_nonneg _)
        _ = ‖(ρ : ℂ)‖ / ‖(ρ : ℂ)‖ ^ 2 := by
          field_simp [(by linarith : 0 < ‖(ρ : ℂ)‖).ne']
        _ ≤ (1 + 2 * (w ^ 2 + 1)) / ‖(ρ : ℂ)‖ ^ 2 :=
            div_le_div_of_nonneg_right hnorm_le (sq_nonneg _)
        _ ≤ C / ‖(ρ : ℂ)‖ ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · push Not at hsmall
      have hbd := norm_hannKernel_div_le_of_im_gt hh hρ.1.le hρ.2.le (by linarith)
      have hden_ge : ‖(ρ : ℂ)‖ ^ 2 / 4 ≤
          (ρ : ℂ).im ^ 2 * ((ρ : ℂ).im ^ 2 - w ^ 2 - 1) := by
        have h1 : (ρ : ℂ).im ^ 2 / 2 ≤ (ρ : ℂ).im ^ 2 - w ^ 2 - 1 := by linarith
        have h2 : ‖(ρ : ℂ)‖ ^ 2 / 2 ≤ (ρ : ℂ).im ^ 2 := by linarith
        nlinarith [sq_nonneg (ρ : ℂ).im]
      calc ‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖
          ≤ (w ^ 3 / Real.pi) / ((ρ : ℂ).im ^ 2 * ((ρ : ℂ).im ^ 2 - w ^ 2 - 1)) := hbd
        _ ≤ (w ^ 3 / Real.pi) / (‖(ρ : ℂ)‖ ^ 2 / 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = (4 * w ^ 3 / Real.pi) / ‖(ρ : ℂ)‖ ^ 2 := by ring
        _ ≤ C / ‖(ρ : ℂ)‖ ^ 2 :=
          div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hx_le : x ^ (ρ : ℂ).re ≤ x := by
    calc x ^ (ρ : ℂ).re ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hρ.2.le
      _ = x := Real.rpow_one x
  set m : ℕ := (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat
  calc (m : ℝ) * x ^ (ρ : ℂ).re *
        (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)
      ≤ (m : ℝ) * x * (C / ‖(ρ : ℂ)‖ ^ 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hx_le (Nat.cast_nonneg _)) hkern
          (by positivity) (by positivity)
    _ = x * ((m : ℝ) / ‖(ρ : ℂ)‖ ^ 2) * C := by ring

private lemma integral_zero_sum {x h : ℝ} (hh : 0 < h) (hx : Real.exp h < x) :
    let Z : zetaZeroSupport → ℝ → ℂ := fun ρ t ↦
      -(1 / 2 : ℂ) *
        ((MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat : ℂ) *
        ((((2 : ℂ) + (t : ℂ) * I - (ρ : ℂ))⁻¹ +
          ((2 : ℂ) + (t : ℂ) * I - (1 - (ρ : ℂ)))⁻¹) *
          (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
          (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)))
    Integrable (fun t : ℝ ↦ ∑' ρ : zetaZeroSupport, Z ρ t) ∧
    -(∑' ρ : zetaZeroSupport,
        ((MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
          x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)) ≤
      (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, ∑' ρ : zetaZeroSupport, Z ρ t).re := by
  intro Z
  let m : ℂ → ℕ := fun ρ ↦
    (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat
  have hx0 : 0 < x := lt_trans (Real.exp_pos h) hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp hh.le) hx.le
  obtain ⟨C, hC0, hC⟩ := exists_bound_hannKernel_div_two hh
  have hZ_bound : ∀ (ρ : zetaZeroSupport) (t : ℝ),
      ‖Z ρ t‖ ≤
        (5 * x ^ (2 : ℝ) * C * ((m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) / (1 + t ^ 2) := by
    intro ρ t
    dsimp [Z]
    set s : ℂ := (2 : ℂ) + (t : ℂ) * I
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hsre : s.re = 2 := by simp [s]
    rw [hsre]
    have hpair := bound_paired_inv_on_two ρ t
    have h1 : ‖(s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹‖ *
        x ^ (2 : ℝ) * ‖hannKernel h s / s‖ ≤
        (10 * (1 + t ^ 2) / ‖(ρ : ℂ)‖ ^ 2) * x ^ (2 : ℝ) * (C / (1 + t ^ 2) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpair (by positivity)) (hC t) (norm_nonneg _)
        (by positivity)
    calc (1 / 2 : ℝ) * (m ρ : ℝ) *
            (‖(s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹‖ *
              x ^ (2 : ℝ) * ‖hannKernel h s / s‖)
        ≤ (1 / 2 : ℝ) * (m ρ : ℝ) *
            ((10 * (1 + t ^ 2) / ‖(ρ : ℂ)‖ ^ 2) * x ^ (2 : ℝ) * (C / (1 + t ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (5 * x ^ (2 : ℝ) * C * ((m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) / (1 + t ^ 2) := by
          field_simp [(by positivity : (0 : ℝ) < 1 + t ^ 2).ne']; ring
  have hZ_cont : ∀ ρ : zetaZeroSupport, Continuous (Z ρ) := by
    intro ρ
    have hρ := Set.mem_Ioo.mp
      (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
        (mem_zetaZeroSupport_iff.mp ρ.property))
    dsimp [Z]
    refine Continuous.mul continuous_const (Continuous.mul (Continuous.mul ?_ ?_) ?_)
    · refine (Continuous.inv₀ (by fun_prop) fun t ↦ ?_).add
        (Continuous.inv₀ (by fun_prop) fun t ↦ ?_)
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
      · intro h0; have := congrArg Complex.re h0; simp at this; linarith
    · exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
    · refine Continuous.div (continuous_hannKernel_two h) (by fun_prop) fun t ↦ ?_
      intro h0; have := congrArg Complex.re h0; simp at this
  have hZ_int : ∀ ρ : zetaZeroSupport, Integrable (Z ρ) := by
    intro ρ
    have hbase : Integrable (fun t : ℝ ↦
        (5 * x ^ (2 : ℝ) * C * ((m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) / (1 + t ^ 2)) := by
      convert integrable_inv_one_add_sq.const_mul
        (5 * x ^ (2 : ℝ) * C * ((m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) using 1
      ext t; ring
    exact hbase.mono' (hZ_cont ρ).aestronglyMeasurable (Eventually.of_forall fun t ↦ hZ_bound ρ t)
  have hsum_norm : Summable (fun ρ : zetaZeroSupport ↦ ∫ t : ℝ, ‖Z ρ t‖) := by
    set K0 : ℝ := 5 * x ^ (2 : ℝ) * C * ∫ t : ℝ, (1 + t ^ 2)⁻¹
    refine Summable.of_nonneg_of_le
      (fun ρ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun ρ ↦ ?_)
      (summable_zetaZeroMult_div_norm_sq.mul_left K0)
    have hbase : Integrable (fun t : ℝ ↦
        (5 * x ^ (2 : ℝ) * C * ((m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) / (1 + t ^ 2)) := by
      convert integrable_inv_one_add_sq.const_mul
        (5 * x ^ (2 : ℝ) * C * ((m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) using 1
      ext t; ring
    have hle := integral_mono (hZ_int ρ).norm hbase (hZ_bound ρ)
    calc ∫ t : ℝ, ‖Z ρ t‖
        ≤ ∫ t : ℝ,
            (5 * x ^ (2 : ℝ) * C * ((m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) / (1 + t ^ 2) := hle
      _ = K0 * ((m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
          simp_rw [div_eq_mul_inv, MeasureTheory.integral_const_mul]
          dsimp [K0]; ring
  have : Countable zetaZeroSupport := countable_zetaZeroSupport.to_subtype
  have hcoeff_Z : Summable (fun ρ : zetaZeroSupport ↦
      5 * x ^ (2 : ℝ) * C * ((m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) :=
    summable_zetaZeroMult_div_norm_sq.mul_left _
  have hint_tsum : Integrable (fun t : ℝ ↦ ∑' ρ : zetaZeroSupport, Z ρ t) := by
    have hcont_tsum : Continuous (fun t : ℝ ↦ ∑' ρ : zetaZeroSupport, Z ρ t) := by
      refine continuous_tsum hZ_cont hcoeff_Z fun ρ t ↦ ?_
      calc ‖Z ρ t‖
          ≤ (5 * x ^ (2 : ℝ) * C * ((m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) / (1 + t ^ 2) := hZ_bound ρ t
        _ ≤ 5 * x ^ (2 : ℝ) * C * ((m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) :=
            _root_.div_le_self (by positivity) (by nlinarith [sq_nonneg t])
    set M0 : ℝ := ∑' ρ : zetaZeroSupport,
      5 * x ^ (2 : ℝ) * C * ((m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
    refine (integrable_inv_one_add_sq.const_mul M0).mono' hcont_tsum.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    have hnorm_sum : Summable (fun ρ : zetaZeroSupport ↦ ‖Z ρ t‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun ρ ↦ (hZ_bound ρ t).trans
          (_root_.div_le_self (by positivity) (by nlinarith [sq_nonneg t])))
        hcoeff_Z
    calc ‖∑' ρ : zetaZeroSupport, Z ρ t‖ ≤ ∑' ρ : zetaZeroSupport, ‖Z ρ t‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' ρ : zetaZeroSupport,
            (5 * x ^ (2 : ℝ) * C * ((m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) * (1 + t ^ 2)⁻¹ :=
          Summable.tsum_le_tsum (fun ρ ↦ by simpa [div_eq_mul_inv] using hZ_bound ρ t) hnorm_sum
            (hcoeff_Z.mul_right _)
      _ = M0 * (1 + t ^ 2)⁻¹ := by rw [tsum_mul_right]
  refine ⟨hint_tsum, ?_⟩
  have hhas := (MeasureTheory.hasSum_integral_of_summable_integral_norm hZ_int hsum_norm).mul_left
    ((2 * Real.pi : ℝ)⁻¹ : ℂ)
  set A : zetaZeroSupport → ℂ := fun ρ ↦
    -(1 / 2 : ℂ) * (m ρ : ℂ) *
      ((x : ℂ) ^ (ρ : ℂ) * hannKernel h (ρ : ℂ) / (ρ : ℂ) +
        (x : ℂ) ^ (1 - (ρ : ℂ)) * hannKernel h (1 - (ρ : ℂ)) / (1 - (ρ : ℂ)))
  set B : zetaZeroSupport → ℂ := fun ρ ↦
    (1 / 2 : ℂ) * (m ρ : ℂ) * ((ρ : ℂ)⁻¹ + (1 - (ρ : ℂ))⁻¹)
  have hterm_eval : ∀ ρ : zetaZeroSupport,
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, Z ρ t = A ρ + B ρ := by
    intro ρ
    have hρ := Set.mem_Ioo.mp
      (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
        (mem_zetaZeroSupport_iff.mp ρ.property))
    have hρ0 : (ρ : ℂ) ≠ 0 := by intro h0; rw [h0] at hρ; simp at hρ
    have h1ρ0 : 1 - (ρ : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hp1 := mellinInv_kernel_pole hh hx (α := (ρ : ℂ)) (by linarith) hρ0
    have hp2 := mellinInv_kernel_pole hh hx (α := 1 - (ρ : ℂ)) (by simp; linarith) h1ρ0
    have hint1 : Integrable (fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
        (hannKernel h ((2 : ℂ) + (t : ℂ) * I) /
          (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I - (ρ : ℂ))))) := by
      have h1 := integrable_cpow_hannKernel_div hh hx0
      refine h1.norm.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
      · refine Continuous.aestronglyMeasurable ?_
        refine Continuous.mul (Continuous.const_cpow (by fun_prop)
            (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne')))
          (Continuous.div (continuous_hannKernel_two h)
            (Continuous.mul (by fun_prop) (by fun_prop)) fun t ↦
            mul_ne_zero (fun h0 ↦ by have := congrArg Complex.re h0; simp at this)
              (fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith))
      · have hrew : (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
            (hannKernel h ((2 : ℂ) + (t : ℂ) * I) /
              (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I - (ρ : ℂ)))) =
            ((2 : ℂ) + (t : ℂ) * I - (ρ : ℂ))⁻¹ *
              ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
                (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I))) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
        rw [hrew, norm_mul, norm_inv]
        have hge1 : 1 ≤ ‖(2 : ℂ) + (t : ℂ) * I - (ρ : ℂ)‖ := by
          have hre : ((2 : ℂ) + (t : ℂ) * I - (ρ : ℂ)).re = 2 - (ρ : ℂ).re := by simp
          calc (1 : ℝ) ≤ |((2 : ℂ) + (t : ℂ) * I - (ρ : ℂ)).re| := by
                rw [hre, abs_of_nonneg (by linarith)]; linarith
            _ ≤ _ := Complex.abs_re_le_norm _
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hge1)
    have hint2 : Integrable (fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
        (hannKernel h ((2 : ℂ) + (t : ℂ) * I) /
          (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I - (1 - (ρ : ℂ)))))) := by
      have h1 := integrable_cpow_hannKernel_div hh hx0
      refine h1.norm.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
      · refine Continuous.aestronglyMeasurable ?_
        refine Continuous.mul (Continuous.const_cpow (by fun_prop)
            (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne')))
          (Continuous.div (continuous_hannKernel_two h)
            (Continuous.mul (by fun_prop) (by fun_prop)) fun t ↦
            mul_ne_zero (fun h0 ↦ by have := congrArg Complex.re h0; simp at this)
              (fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith))
      · have hrew : (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
            (hannKernel h ((2 : ℂ) + (t : ℂ) * I) /
              (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I - (1 - (ρ : ℂ))))) =
            ((2 : ℂ) + (t : ℂ) * I - (1 - (ρ : ℂ)))⁻¹ *
              ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
                (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I))) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
        rw [hrew, norm_mul, norm_inv]
        have hge1 : 1 ≤ ‖(2 : ℂ) + (t : ℂ) * I - (1 - (ρ : ℂ))‖ := by
          have hre : ((2 : ℂ) + (t : ℂ) * I - (1 - (ρ : ℂ))).re = 1 + (ρ : ℂ).re := by
            simp; ring
          calc (1 : ℝ) ≤ |((2 : ℂ) + (t : ℂ) * I - (1 - (ρ : ℂ))).re| := by
                rw [hre, abs_of_nonneg (by linarith)]; linarith
            _ ≤ _ := Complex.abs_re_le_norm _
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hge1)
    have hZ_rew : Z ρ = fun t : ℝ ↦ (-(1 / 2 : ℂ) * (m ρ : ℂ)) *
        ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
          (hannKernel h ((2 : ℂ) + (t : ℂ) * I) /
            (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I - (ρ : ℂ)))) +
          (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
            (hannKernel h ((2 : ℂ) + (t : ℂ) * I) /
              (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I - (1 - (ρ : ℂ)))))) := by
      ext t; dsimp [Z]; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hZ_rew, MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint1 hint2,
      ← mul_assoc, mul_comm ((2 * Real.pi : ℝ)⁻¹ : ℂ), mul_assoc, mul_add, hp1, hp2]
    dsimp [A, B]
    field_simp [hρ0, h1ρ0]
    ring
  have hsum_eq := hhas.tsum_eq.symm
  simp_rw [hterm_eval] at hsum_eq
  rw [hsum_eq]
  set reflEquiv : zetaZeroSupport ≃ zetaZeroSupport :=
    { toFun := fun ρ ↦ ⟨1 - (ρ : ℂ), mem_zetaZeroSupport_iff.mpr (by
        rw [TauCeti.LFunctions.zetaEntireCompletion_one_sub]
        exact mem_zetaZeroSupport_iff.mp ρ.property)⟩
      invFun := fun ρ ↦ ⟨1 - (ρ : ℂ), mem_zetaZeroSupport_iff.mpr (by
        rw [TauCeti.LFunctions.zetaEntireCompletion_one_sub]
        exact mem_zetaZeroSupport_iff.mp ρ.property)⟩
      left_inv := fun ρ ↦ Subtype.ext (by simp)
      right_inv := fun ρ ↦ Subtype.ext (by simp) }
  have hsum_M : Summable (fun ρ : zetaZeroSupport ↦
      (m ρ : ℝ) * x ^ (ρ : ℂ).re *
          (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)) :=
    summable_hannKernel_div_zero hh hx1
  have hsum_M_refl : Summable (fun ρ : zetaZeroSupport ↦
      (m ρ : ℝ) * x ^ (1 - (ρ : ℂ)).re *
        (‖hannKernel h (1 - (ρ : ℂ))‖ / ‖1 - (ρ : ℂ)‖)) := by
    refine (hsum_M.comp_injective reflEquiv.injective).congr fun ρ ↦ ?_
    simp [reflEquiv, m, toNat_divisor_zetaEntireCompletion_one_sub]
  have hnorm_A : ∀ ρ : zetaZeroSupport, ‖A ρ‖ ≤ (1 / 2 : ℝ) *
      ((m ρ : ℝ) * x ^ (ρ : ℂ).re *
        (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) +
        (m ρ : ℝ) * x ^ (1 - (ρ : ℂ)).re *
          (‖hannKernel h (1 - (ρ : ℂ))‖ / ‖1 - (ρ : ℂ)‖)) := by
    intro ρ
    dsimp [A]
    rw [norm_mul, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
      Complex.norm_natCast]
    have htri := norm_add_le
      ((x : ℂ) ^ (ρ : ℂ) * hannKernel h (ρ : ℂ) / (ρ : ℂ))
      ((x : ℂ) ^ (1 - (ρ : ℂ)) * hannKernel h (1 - (ρ : ℂ)) / (1 - (ρ : ℂ)))
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0] at htri
    calc (1 / 2 : ℝ) * (m ρ : ℝ) *
            ‖(x : ℂ) ^ (ρ : ℂ) * hannKernel h (ρ : ℂ) / (ρ : ℂ) +
              (x : ℂ) ^ (1 - (ρ : ℂ)) * hannKernel h (1 - (ρ : ℂ)) / (1 - (ρ : ℂ))‖
        ≤ (1 / 2 : ℝ) * (m ρ : ℝ) *
            (x ^ (ρ : ℂ).re * ‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ +
              x ^ (1 - (ρ : ℂ)).re *
            ‖hannKernel h (1 - (ρ : ℂ))‖ / ‖1 - (ρ : ℂ)‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = _ := by simp only [Complex.sub_re, Complex.one_re]; ring
  have hsum_A : Summable A :=
    Summable.of_norm_bounded ((hsum_M.add hsum_M_refl).mul_left _) hnorm_A
  have hsum_B : Summable B := by
    refine Summable.of_norm_bounded (g := fun ρ ↦ (m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
      summable_zetaZeroMult_div_norm_sq fun ρ ↦ ?_
    have hρ := Set.mem_Ioo.mp
      (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
        (mem_zetaZeroSupport_iff.mp ρ.property))
    have him_gt : (27 / 2 : ℝ) < |(ρ : ℂ).im| := abs_im_gt_of_zetaZeroSupport ρ
    have hρ0 : (ρ : ℂ) ≠ 0 := by intro h0; rw [h0] at hρ; simp at hρ
    have h1ρ0 : 1 - (ρ : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    dsimp [B]
    have hinv_add : (ρ : ℂ)⁻¹ + (1 - (ρ : ℂ))⁻¹ =
        ((ρ : ℂ) * (1 - (ρ : ℂ)))⁻¹ := by
      field_simp [hρ0, h1ρ0]; ring
    rw [hinv_add, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
      Complex.norm_natCast, norm_inv, norm_mul]
    have hnorm_1m : ‖(ρ : ℂ)‖ / 2 ≤ ‖1 - (ρ : ℂ)‖ := by
      have hsq : ‖(ρ : ℂ)‖ ^ 2 ≤ 2 * (ρ : ℂ).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hγ1 : 1 ≤ (ρ : ℂ).im ^ 2 := by
          have : (1 : ℝ) ≤ |(ρ : ℂ).im| := by linarith
          nlinarith [sq_abs (ρ : ℂ).im]
        nlinarith
      have h1m_sq : (ρ : ℂ).im ^ 2 ≤ ‖1 - (ρ : ℂ)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
      nlinarith [norm_nonneg (ρ : ℂ), norm_nonneg (1 - (ρ : ℂ))]
    have hden_ge : ‖(ρ : ℂ)‖ ^ 2 / 2 ≤ ‖(ρ : ℂ)‖ * ‖1 - (ρ : ℂ)‖ := by
      calc ‖(ρ : ℂ)‖ ^ 2 / 2 = ‖(ρ : ℂ)‖ * (‖(ρ : ℂ)‖ / 2) := by ring
        _ ≤ ‖(ρ : ℂ)‖ * ‖1 - (ρ : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hnorm_1m (norm_nonneg _)
    have hinv_le : (‖(ρ : ℂ)‖ * ‖1 - (ρ : ℂ)‖)⁻¹ ≤ 2 / ‖(ρ : ℂ)‖ ^ 2 := by
      have hρp : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ0
      calc (‖(ρ : ℂ)‖ * ‖1 - (ρ : ℂ)‖)⁻¹ ≤ (‖(ρ : ℂ)‖ ^ 2 / 2)⁻¹ :=
            inv_anti₀ (by positivity) hden_ge
        _ = 2 / ‖(ρ : ℂ)‖ ^ 2 := by rw [inv_div]
    calc (1 / 2 : ℝ) * (m ρ : ℝ) * (‖(ρ : ℂ)‖ * ‖1 - (ρ : ℂ)‖)⁻¹
        ≤ (1 / 2 : ℝ) * (m ρ : ℝ) * (2 / ‖(ρ : ℂ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (m ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := by ring
  rw [hsum_A.tsum_add hsum_B, Complex.add_re]
  have hB_nonneg : 0 ≤ (∑' ρ : zetaZeroSupport, B ρ).re := by
    have hmap := Complex.reCLM.map_tsum hsum_B
    simp only [Complex.reCLM_apply] at hmap
    rw [hmap]
    refine tsum_nonneg fun ρ ↦ ?_
    have hρ := Set.mem_Ioo.mp
      (TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero
        (mem_zetaZeroSupport_iff.mp ρ.property))
    have h1 : 0 ≤ ((ρ : ℂ)⁻¹).re := by
      rw [Complex.inv_re]; exact div_nonneg hρ.1.le (Complex.normSq_nonneg _)
    have h2 : 0 ≤ ((1 - (ρ : ℂ))⁻¹).re := by
      rw [Complex.inv_re]; simp only [sub_re, one_re]
      exact div_nonneg (by linarith) (Complex.normSq_nonneg _)
    dsimp [B]
    have hre_eq : ((1 / 2 : ℂ) * (m ρ : ℂ) *
        ((ρ : ℂ)⁻¹ + (1 - (ρ : ℂ))⁻¹)).re =
        (1 / 2 : ℝ) * (m ρ : ℝ) *
          (((ρ : ℂ)⁻¹).re + ((1 - (ρ : ℂ))⁻¹).re) := by
      simp [mul_re]
    rw [hre_eq]; positivity
  have hA_ge : -(∑' ρ : zetaZeroSupport,
      (m ρ : ℝ) * x ^ (ρ : ℂ).re *
          (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)) ≤
      (∑' ρ : zetaZeroSupport, A ρ).re := by
    have hmap := Complex.reCLM.map_tsum hsum_A
    simp only [Complex.reCLM_apply] at hmap
    rw [hmap]
    have hre_sum : Summable (fun ρ : zetaZeroSupport ↦ (A ρ).re) :=
      Complex.reCLM.summable hsum_A
    have hrefl_eq : ∑' ρ : zetaZeroSupport,
        (m ρ : ℝ) * x ^ (1 - (ρ : ℂ)).re *
          (‖hannKernel h (1 - (ρ : ℂ))‖ / ‖1 - (ρ : ℂ)‖) =
        ∑' ρ : zetaZeroSupport,
          (m ρ : ℝ) * x ^ (ρ : ℂ).re *
          (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) := by
      rw [← reflEquiv.tsum_eq]
      congr 1; funext ρ
      simp [reflEquiv, m, toNat_divisor_zetaEntireCompletion_one_sub]
    have hneg_le : ∑' ρ : zetaZeroSupport,
        (-((1 / 2 : ℝ) *
          ((m ρ : ℝ) * x ^ (ρ : ℂ).re *
          (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖) +
            (m ρ : ℝ) * x ^ (1 - (ρ : ℂ)).re *
              (‖hannKernel h (1 - (ρ : ℂ))‖ / ‖1 - (ρ : ℂ)‖)))) ≤
        ∑' ρ : zetaZeroSupport, (A ρ).re := by
      refine Summable.tsum_le_tsum (fun ρ ↦ ?_)
        (((hsum_M.add hsum_M_refl).mul_left _).neg) hre_sum
      have h1 : -(‖A ρ‖) ≤ (A ρ).re := by
        linarith [Complex.abs_re_le_norm (A ρ), neg_abs_le (A ρ).re]
      linarith [hnorm_A ρ]
    rw [tsum_neg, tsum_mul_left, hsum_M.tsum_add hsum_M_refl, hrefl_eq] at hneg_le
    linarith
  linarith

/-! ### Main Windowed Explicit Formula Lower Bound -/

public section

/-- **Windowed explicit formula lower bound for Chebyshev's $\psi(x)$**:
for every $h \in (0, 1]$ and $x > e^h$,
$$\psi(x) \ge x\left(1 - \frac{h}{2}\right)
  - \sum_{\rho} m(\rho)\, x^{\mathrm{Re}\,\rho} \frac{\|M_h(\rho)\|}{\|\rho\|} - 3.$$ -/
theorem psi_ge_of_hannKernel {x h : ℝ} (hh0 : 0 < h) (hx : Real.exp h < x) :
    x * (1 - h / 2) -
      (∑' ρ : zetaZeroSupport,
        ((MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
          x ^ (ρ : ℂ).re * (‖hannKernel h (ρ : ℂ)‖ / ‖(ρ : ℂ)‖)) - 3 ≤
      Chebyshev.psi x := by
  let m : ℂ → ℕ := fun ρ ↦
    (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ).toNat
  have hx0 : 0 < x := lt_trans (Real.exp_pos h) hx
  have hpsi_ge : ∑ n ∈ Ioc 0 ⌊x⌋₊,
      Λ n * hannWeight h ((n : ℝ) / x) ≤ Chebyshev.psi x := by
    rw [Chebyshev.psi]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hannWeight_le_one hh0 _)
  rw [smoothed_vonMangoldt_eq_integral hh0 hx0] at hpsi_ge
  set c0 : ℝ := 1 / 2 - Real.eulerMascheroniConstant / 2 - Real.log Real.pi / 2
  set F1 : ℝ → ℂ := fun t ↦
    ((2 : ℂ) + (t : ℂ) * I - 1)⁻¹ * (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
      (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I))
  set F2 : ℝ → ℂ := fun t ↦
    (c0 : ℂ) * ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
      (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)))
  set G : ℕ → ℝ → ℂ := fun k t ↦
    ((((2 * (k + 2) : ℕ) : ℂ)⁻¹ -
      ((2 : ℂ) + (t : ℂ) * I + ((2 * (k + 1) : ℕ) : ℂ))⁻¹) *
      (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
      (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)))
  set Z : zetaZeroSupport → ℝ → ℂ := fun ρ t ↦
    -(1 / 2 : ℂ) * (m ρ : ℂ) *
      ((((2 : ℂ) + (t : ℂ) * I - (ρ : ℂ))⁻¹ +
        ((2 : ℂ) + (t : ℂ) * I - (1 - (ρ : ℂ)))⁻¹) *
        (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
        (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)))
  have hpointwise : ∀ t : ℝ,
      (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
        (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
        (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)) =
      F1 t + F2 t + (∑' k : ℕ, G k t) + (∑' ρ : zetaZeroSupport, Z ρ t) := by
    intro t
    set s : ℂ := (2 : ℂ) + (t : ℂ) * I
    have hs_re : 1 < s.re := by simp [s]
    have hs1 : s ≠ 1 := by intro h0; have := congrArg Complex.re h0; simp [s] at this
    have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
    have hpf := logDeriv_riemannZeta_eq_of_re_pos (by linarith) hs1 hζ_ne
    have hgauss : Complex.digamma (s / 2) / 2 =
        -(Real.eulerMascheroniConstant : ℂ) / 2 + (1 / 2 : ℂ) - s⁻¹ +
          ∑' k : ℕ,
            (((2 * (k + 2) : ℕ) : ℂ)⁻¹ - (s + ((2 * (k + 1) : ℕ) : ℂ))⁻¹) := by
      have hne_neg : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
        intro m h0; have := congrArg Complex.re h0; simp [s] at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [Complex.digamma_eq_gaussSeries hne_neg]
      have hsum_g := Complex.summable_gaussSeries (s / 2)
      rw [hsum_g.tsum_eq_zero_add]
      have hterm_div : ∀ k : ℕ,
          (1 / (((k + 1 : ℕ) : ℂ) + 1) - 1 / (s / 2 + ((k + 1 : ℕ) : ℂ))) / 2 =
          ((2 * (k + 2) : ℕ) : ℂ)⁻¹ - (s + ((2 * (k + 1) : ℕ) : ℂ))⁻¹ := by
        intro k
        have h1 : (((k + 1 : ℕ) : ℂ) + 1) ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have h2 : s / 2 + ((k + 1 : ℕ) : ℂ) ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp [s] at this
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have h3 : ((2 * (k + 2) : ℕ) : ℂ) = 2 * (((k + 1 : ℕ) : ℂ) + 1) := by
          push_cast; ring
        have h4 : s + ((2 * (k + 1) : ℕ) : ℂ) = 2 * (s / 2 + ((k + 1 : ℕ) : ℂ)) := by
          push_cast; ring
        rw [h3, h4]; field_simp [h1, h2]
      rw [add_div, add_div, ← tsum_div_const]
      simp_rw [hterm_div]
      have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs_re; simp at hs_re; linarith
      simp only [Nat.cast_zero, zero_add, add_zero, div_one]
      field_simp [hs0]
      ring
    have hneg_ld : -logDeriv riemannZeta s =
        (s - 1)⁻¹ + (c0 : ℂ) +
          (∑' k : ℕ,
            (((2 * (k + 2) : ℕ) : ℂ)⁻¹ - (s + ((2 * (k + 1) : ℕ) : ℂ))⁻¹)) -
          (1 / 2 : ℂ) * ∑' ρ : zetaZeroSupport,
            (m ρ : ℂ) * ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹) := by
      rw [hpf, hgauss]
      dsimp [c0]
      push_cast
      ring
    rw [hneg_ld]
    have hK_mul : ∀ a : ℂ, a * (x : ℂ) ^ s * (hannKernel h s / s) =
        a * ((x : ℂ) ^ s * (hannKernel h s / s)) := fun _ ↦ by ring
    set Kx : ℂ := (x : ℂ) ^ s * (hannKernel h s / s)
    have hG_tsum : (∑' k : ℕ, G k t) =
        (∑' k : ℕ,
          (((2 * (k + 2) : ℕ) : ℂ)⁻¹ - (s + ((2 * (k + 1) : ℕ) : ℂ))⁻¹)) * Kx := by
      rw [← tsum_mul_right]
      congr 1; funext k; dsimp [G, Kx, s]; ring
    have hZ_tsum : (∑' ρ : zetaZeroSupport, Z ρ t) =
        (-(1 / 2 : ℂ) * ∑' ρ : zetaZeroSupport,
          (m ρ : ℂ) *
            ((s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹)) * Kx := by
      rw [← tsum_mul_left, ← tsum_mul_right]
      congr 1; funext ρ; dsimp [Z, Kx, s]; ring
    rw [hG_tsum, hZ_tsum]
    dsimp [F1, F2, Kx, s]
    ring
  have hbase_int := integrable_cpow_hannKernel_div hh0 hx0
  have hF1_int : Integrable F1 := by
    refine hbase_int.norm.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      dsimp [F1]
      refine Continuous.mul (Continuous.mul (Continuous.inv₀ (by fun_prop) fun t ↦ ?_)
        (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))))
        (Continuous.div (continuous_hannKernel_two h) (by fun_prop) fun t ↦ ?_)
      · intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this
      · intro h0; have := congrArg Complex.re h0; simp at this
    · dsimp [F1]
      rw [mul_assoc, norm_mul, norm_inv]
      have hge1 : 1 ≤ ‖(2 : ℂ) + (t : ℂ) * I - 1‖ := by
        calc (1 : ℝ) ≤ |((2 : ℂ) + (t : ℂ) * I - 1).re| := by simp; norm_num
          _ ≤ _ := Complex.abs_re_le_norm _
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hge1)
  have hF2_int : Integrable F2 := hbase_int.const_mul (c0 : ℂ)
  have ⟨hG_int, hG_re⟩ := integral_digamma_tail hh0 hx
  have ⟨hZ_int, hZ_re⟩ := integral_zero_sum hh0 hx
  have hG_int' : Integrable (fun t : ℝ ↦ ∑' k : ℕ, G k t) := hG_int
  have hZ_int' : Integrable (fun t : ℝ ↦ ∑' ρ : zetaZeroSupport, Z ρ t) := hZ_int
  have hcongr_full : (∫ t : ℝ, (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) *
        (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
        (hannKernel h ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I))) =
      (∫ t : ℝ, F1 t) + (∫ t : ℝ, F2 t) + (∫ t : ℝ, ∑' k : ℕ, G k t) +
        (∫ t : ℝ, ∑' ρ : zetaZeroSupport, Z ρ t) := by
    rw [integral_congr_ae (Eventually.of_forall hpointwise),
      MeasureTheory.integral_add (f := fun t ↦ F1 t + F2 t + ∑' k : ℕ, G k t)
        (g := fun t ↦ ∑' ρ : zetaZeroSupport, Z ρ t) ((hF1_int.add hF2_int).add hG_int') hZ_int',
      MeasureTheory.integral_add (f := fun t ↦ F1 t + F2 t)
        (g := fun t ↦ ∑' k : ℕ, G k t) (hF1_int.add hF2_int) hG_int',
      MeasureTheory.integral_add hF1_int hF2_int]
  rw [hcongr_full, mul_add, mul_add, mul_add,
    Complex.add_re, Complex.add_re, Complex.add_re] at hpsi_ge
  have hI1 : ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, F1 t =
      (x : ℂ) * hannKernel h 1 - 1 := by
    have hp := mellinInv_kernel_pole hh0 hx (α := (1 : ℂ)) (by norm_num) one_ne_zero
    simp only [Complex.cpow_one, div_one] at hp
    rw [← hp]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp [F1]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hI2 : ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, F2 t = (c0 : ℂ) := by
    dsimp [F2]
    rw [MeasureTheory.integral_const_mul, ← mul_assoc, mul_comm ((2 * Real.pi : ℝ)⁻¹ : ℂ),
      mul_assoc, mellinInv_kernel_one hh0 hx, mul_one]
  rw [hI1, hI2, Complex.ofReal_re] at hpsi_ge
  have hI1_re : x * (1 - h / 2) - 1 ≤ ((x : ℂ) * hannKernel h 1 - 1).re := by
    have hre : ((x : ℂ) * hannKernel h 1 - 1).re = x * (hannKernel h 1).re - 1 := by
      simp [mul_re]
    rw [hre]
    linarith [mul_le_mul_of_nonneg_left (re_hannKernel_one_ge hh0) hx0.le]
  have hc0_ge : -(3 / 2 : ℝ) ≤ c0 := by
    dsimp [c0]
    have hγ := Real.eulerMascheroniConstant_lt_two_thirds
    have hlogpi : Real.log Real.pi ≤ 3 := by
      calc Real.log Real.pi ≤ Real.pi - 1 := Real.log_le_sub_one_of_pos Real.pi_pos
        _ ≤ 3 := by linarith [Real.pi_lt_d2]
    linarith
  linarith

end

end Nat.ExplicitPrimeAbundancy

