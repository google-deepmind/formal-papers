module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroDetection
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletPower
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.LSeries.SmoothedSum.Basic
import TauCeti.NumberTheory.LSeries.SmoothedSum.Contour
import TauCeti.NumberTheory.LSeries.SmoothedSum.ContourEstimate
import TauCeti.NumberTheory.LSeries.SmoothedSum.MoebiusMollifier
import TauCeti.NumberTheory.LSeries.SmoothedSum.Prefix
import TauCeti.NumberTheory.LSeries.SmoothedSum.ZeroFreeRegion

/-!
# Mollified Mellin Zero-Detection Dichotomy and Fourth-Moment Bounds

This module provides the Carlson–Ingham mollified Mellin zero-detection dichotomy at scale
`X = T^((1 - σ)/(2 - σ))` together with the fourth-power mean-value bound for the truncated
Möbius mollifier on `Re s = 1/2`:

- `RiemannZeta.carlson_scale_bounds`: basic scale inequalities for `X = T^((1 - σ)/(2 - σ))`,
  `X₀ = ⌊X⌋₊`, and `U = ⌈X (log T)^2⌉₊`.
- `RiemannZeta.integral_norm_mollifierDirichlet_pow_four_le`: fourth-moment bound
  `∫_{-T}^T ‖M_{X₀}(1/2 + it)‖^4 dt ≤ 10 * (T + X₀^2) * (1 + log(X₀^2))^4`.
- `RiemannZeta.exists_carlson_zero_detection`: every zero `ρ` of `riemannZeta` with `Re ρ ≥ σ`
  and `(log T)^2 ≤ |Im ρ| ≤ T` satisfies either a Type I lower bound on the mollified Dirichlet
  polynomial over `(X₀, U]` or a Type II lower bound on the shifted critical-line integral.

## References

* Juan Manzur, Waleed Noor, *A Hardy-space operator acting on $ζ$-zeros*, arXiv:2610.03568
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Real Topology ArithmeticFunction ArithmeticFunction.Moebius
open Complex Filter MeasureTheory Set Finset

namespace RiemannZeta

/-- Shared scale estimates for `X = T^((1 - σ)/(2 - σ))`, `X₀ = ⌊X⌋₊`, and `U = ⌈X (log T)^2⌉₊`
in the interior regime `T ≥ exp 200` and `1/2 + 1 / log T < σ < 1 - 10 / log T`. -/
theorem carlson_scale_bounds {T σ : ℝ} (hT : Real.exp 200 ≤ T)
    (hσ_lo : 1 / 2 + 1 / Real.log T < σ) (hσ_hi : σ < 1 - 10 / Real.log T) :
    let X : ℝ := T ^ ((1 - σ) / (2 - σ))
    let X₀ : ℕ := Nat.floor X
    let U : ℕ := Nat.ceil (X * (Real.log T) ^ 2)
    0 < X ∧ 16 ≤ X ∧ X ≤ T ^ (1 / 3 : ℝ) ∧ X ≤ T ∧
    1 ≤ X₀ ∧ X / 2 ≤ (X₀ : ℝ) ∧ (X₀ : ℝ) ≤ T ^ (1 / 3 : ℝ) ∧ (X₀ : ℝ) ≤ T ∧
    X₀ ≤ U ∧ (U : ℝ) ≤ T := by
  intro X X₀ U
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 200) hT
  have hT_ge1 : (1 : ℝ) ≤ T := by linarith [Real.add_one_le_exp 200]
  have hlogT_ge : 200 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT; rwa [Real.log_exp] at this
  have hlogT_pos : 0 < Real.log T := by linarith
  have hinv_log : 0 < 1 / Real.log T := div_pos zero_lt_one hlogT_pos
  have h2σ_pos : 0 < 2 - σ := by
    have h1 : 10 / Real.log T < 1 - σ := by linarith
    have h2 : 0 < 10 / Real.log T := div_pos (by norm_num) hlogT_pos
    linarith
  have hexp_lo : 5 / Real.log T < (1 - σ) / (2 - σ) := by
    rw [lt_div_iff₀ h2σ_pos]
    have h1 : 10 / Real.log T < 1 - σ := by linarith
    have h2 : 2 - σ < 2 := by linarith
    have h3 : (5 / Real.log T) * 2 = 10 / Real.log T := by ring
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 5) hlogT_pos]
  have hexp_hi : (1 - σ) / (2 - σ) < 1 / 3 := by
    rw [div_lt_div_iff₀ h2σ_pos (by norm_num)]; linarith
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hT_pos _
  have hX_ge_e5 : Real.exp 5 ≤ X := by
    dsimp only [X]; rw [Real.rpow_def_of_pos hT_pos]
    refine Real.exp_le_exp.mpr ?_
    have := (div_lt_iff₀ hlogT_pos).mp hexp_lo; linarith
  have hX_ge16 : (16 : ℝ) ≤ X := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hX_T13 : X ≤ T ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT_ge1 hexp_hi.le
  have hX_T : X ≤ T :=
    (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith : (1 - σ) / (2 - σ) ≤ 1)).trans_eq
      (Real.rpow_one T)
  have hX₀1 : 1 ≤ X₀ := Nat.le_floor (by norm_num; linarith)
  have hX₀_half : X / 2 ≤ (X₀ : ℝ) := by have := Nat.sub_one_lt_floor X; linarith
  have hX₀_T13 : (X₀ : ℝ) ≤ T ^ (1 / 3 : ℝ) := (Nat.floor_le hX_pos.le).trans hX_T13
  have hX₀_T : (X₀ : ℝ) ≤ T := (Nat.floor_le hX_pos.le).trans hX_T
  have hX₀_U : X₀ ≤ U := by
    have hlog2 : (1 : ℝ) ≤ (Real.log T) ^ 2 := by nlinarith
    exact Nat.cast_le.mp ((Nat.floor_le hX_pos.le).trans
      ((by nlinarith : X ≤ X * (Real.log T) ^ 2).trans (Nat.le_ceil _)))
  have hU_T : (U : ℝ) ≤ T := by
    have hlog2_le : (Real.log T) ^ 2 ≤ T ^ (1 / 3 : ℝ) := by
      have hstep : Real.log T / 18 ≤ Real.exp (Real.log T / 18) := by
        linarith [Real.add_one_le_exp (Real.log T / 18)]
      have hpow6 : (Real.log T / 18) ^ 6 ≤ T ^ (1 / 3 : ℝ) := by
        have h1 := pow_le_pow_left₀ (by positivity) hstep 6
        have h2 : (Real.exp (Real.log T / 18)) ^ 6 = T ^ (1 / 3 : ℝ) := by
          rw [← Real.exp_natCast_mul, Real.rpow_def_of_pos hT_pos]; congr 1; push_cast; ring
        linarith
      have hL4 : (18 : ℝ) ^ 6 ≤ (Real.log T) ^ 4 := by
        have h1 : (200 : ℝ) ^ 4 ≤ (Real.log T) ^ 4 := pow_le_pow_left₀ (by norm_num) hlogT_ge 4
        norm_num at h1 ⊢; linarith
      have hmul := mul_le_mul_of_nonneg_right hL4 (sq_nonneg (Real.log T))
      have hdiv : (Real.log T / 18) ^ 6 = (Real.log T) ^ 4 * (Real.log T) ^ 2 / (18 : ℝ) ^ 6 := by
        ring
      have h6 : (Real.log T) ^ 2 ≤ (Real.log T / 18) ^ 6 := by
        rw [hdiv, le_div_iff₀ (by norm_num : (0 : ℝ) < (18 : ℝ) ^ 6)]; linarith
      linarith
    have hU_lt : (U : ℝ) < X * (Real.log T) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : X * (Real.log T) ^ 2 ≤ T ^ (2 / 3 : ℝ) := by
      calc X * (Real.log T) ^ 2 ≤ T ^ (1 / 3 : ℝ) * T ^ (1 / 3 : ℝ) := by gcongr
        _ = T ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hT_pos]; congr 1; norm_num
    have hT23 : T ^ (2 / 3 : ℝ) + 1 ≤ T := by
      have h2' : (2 : ℝ) ≤ T ^ (1 / 3 : ℝ) := by
        have : Real.exp 60 ≤ T ^ (1 / 3 : ℝ) := by
          rw [Real.rpow_def_of_pos hT_pos]; exact Real.exp_le_exp.mpr (by linarith)
        linarith [Real.add_one_le_exp 60]
      have h3' : T ^ (2 / 3 : ℝ) * 2 ≤ T := by
        calc T ^ (2 / 3 : ℝ) * 2 ≤ T ^ (2 / 3 : ℝ) * T ^ (1 / 3 : ℝ) := by gcongr
          _ = T := by rw [← Real.rpow_add hT_pos, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num,
              Real.rpow_one]
      have hT4 : 4 ≤ T := by linarith [Real.add_one_le_exp 200]
      linarith
    linarith
  exact ⟨hX_pos, hX_ge16, hX_T13, hX_T, hX₀1, hX₀_half, hX₀_T13, hX₀_T, hX₀_U, hU_T⟩

/-! ### Section 2: Fourth-Moment Bound for the Truncated Möbius Mollifier -/

private lemma mollifierDirichlet_eq_sum (X₀ : ℕ) (s : ℂ) :
    mollifierDirichlet X₀ s = ∑ n ∈ Finset.Icc 1 X₀, (μ n : ℂ) * (n : ℂ) ^ (-s) := rfl

/-- Expansion of `M_{X₀}(s)^2` as a Dirichlet polynomial of length `X₀^2`. -/
private lemma mollifierDirichlet_sq_eq (X₀ : ℕ) (s : ℂ) :
    (mollifierDirichlet X₀ s) ^ 2 =
      ∑ n ∈ Finset.Icc 1 (X₀ ^ 2),
        (∑ d ∈ n.divisors,
          if 1 ≤ d ∧ d ≤ X₀ ∧ 1 ≤ n / d ∧ n / d ≤ X₀ then
            (μ d : ℂ) * (μ (n / d) : ℂ)
          else 0) * (n : ℂ) ^ (-s) := by
  rw [sq, mollifierDirichlet_eq_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ p ∈ Finset.Icc 1 X₀ ×ˢ Finset.Icc 1 X₀, p.1 * p.2 ∈ Finset.Icc 1 (X₀ ^ 2) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc, sq]
    exact ⟨Nat.mul_pos hp.1.1 hp.2.1, Nat.mul_le_mul hp.1.2 hp.2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hn0 : n ≠ 0 := by omega
  rw [← Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_nbij
    (s := (Finset.Icc 1 X₀ ×ˢ Finset.Icc 1 X₀).filter fun p : ℕ × ℕ ↦ p.1 * p.2 = n)
    (t := n.divisors.filter fun d ↦ 1 ≤ d ∧ d ≤ X₀ ∧ 1 ≤ n / d ∧ n / d ≤ X₀)
    (fun p : ℕ × ℕ ↦ p.1)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun d hd ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hp1_pos : 0 < p.1 := hp.1.1.1
    have hdiv : n / p.1 = p.2 := by rw [← hp.2]; exact Nat.mul_div_cancel_left p.2 hp1_pos
    refine ⟨⟨⟨p.2, hp.2.symm⟩, hn0⟩, hp.1.1.1, hp.1.1.2, ?_, ?_⟩ <;> rw [hdiv]
    · exact hp.1.2.1
    · exact hp.1.2.2
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
    have ha0 : p₁.1 ≠ 0 := fun h ↦ by rw [h, zero_mul] at hp₁; exact hn0 hp₁.2.symm
    have hfst : p₁.1 = p₂.1 := heq
    exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0)
      (hp₁.2.trans (by rw [hfst]; exact hp₂.2.symm)))
  · simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    refine ⟨(d, n / d), ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hd.2.1, hd.2.2.1⟩, ⟨hd.2.2.2.1, hd.2.2.2.2⟩⟩, Nat.mul_div_cancel' hd.1.1⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hp1_pos : 0 < p.1 := hp.1.1.1
    have hdiv : n / p.1 = p.2 := by rw [← hp.2]; exact Nat.mul_div_cancel_left p.2 hp1_pos
    have hn_eq : (n : ℂ) ^ (-s) = ((p.1 : ℝ) : ℂ) ^ (-s) * ((p.2 : ℝ) : ℂ) ^ (-s) := by
      rw [← hp.2, Nat.cast_mul, ← Complex.ofReal_natCast p.1, ← Complex.ofReal_natCast p.2,
        ← Complex.ofReal_mul_cpow (Nat.cast_nonneg p.1)]
    rw [hdiv, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, hn_eq]
    ring

/-- Pointwise divisor bound `‖a_n‖ ≤ d(n)` on the coefficients of `M_{X₀}(s)^2`. -/
private lemma norm_mollifierSqCoeff_le (X₀ n : ℕ) :
    ‖∑ d ∈ n.divisors,
      if 1 ≤ d ∧ d ≤ X₀ ∧ 1 ≤ n / d ∧ n / d ≤ X₀ then
        (μ d : ℂ) * (μ (n / d) : ℂ)
      else 0‖ ≤ (iterDivCount 2 n : ℝ) := by
  calc ‖∑ d ∈ n.divisors, _‖
      ≤ ∑ d ∈ n.divisors,
          ‖if 1 ≤ d ∧ d ≤ X₀ ∧ 1 ≤ n / d ∧ n / d ≤ X₀ then
            (μ d : ℂ) * (μ (n / d) : ℂ)
          else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        split_ifs
        · rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
          have h1 : (|(μ d : ℤ)| : ℝ) ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have h2 : (|(μ (n / d) : ℤ)| : ℝ) ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          nlinarith [abs_nonneg (μ d : ℝ), abs_nonneg (μ (n / d) : ℝ)]
        · simp
    _ = (iterDivCount 2 n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, iterDivCount_two_eq_card_divisors]

/-- Logarithmic harmonic sum bound `∑_{1 ≤ n ≤ N} d_4(n) / n ≤ (1 + log N)^4`. -/
private lemma sum_iterDivCount_four_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (iterDivCount 4 n : ℝ) / (n : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 4 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlogN_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.log_nonneg this]
  have hinv_decomp : ∀ n ∈ Finset.Icc 1 N,
      (1 : ℝ) / (n : ℝ) =
        (1 : ℝ) / (N : ℝ) + ∑ k ∈ Finset.Ico n N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hstep : ∀ m : ℕ, n ≤ m →
        (1 : ℝ) / (n : ℝ) =
          (1 : ℝ) / (m : ℝ) + ∑ k ∈ Finset.Ico n m, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih]
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hm0, hm1]; ring
    exact hstep N hn.2
  have hdecomp : ∑ n ∈ Finset.Icc 1 N, (iterDivCount 4 n : ℝ) / (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 N, (iterDivCount 4 n : ℝ)) / (N : ℝ) +
        ∑ k ∈ Finset.Ico 1 N,
          (∑ n ∈ Finset.Icc 1 k, (iterDivCount 4 n : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) := by
    calc ∑ n ∈ Finset.Icc 1 N, (iterDivCount 4 n : ℝ) / (n : ℝ)
        = ∑ n ∈ Finset.Icc 1 N,
            ((iterDivCount 4 n : ℝ) / (N : ℝ) +
              ∑ k ∈ Finset.Ico n N, (iterDivCount 4 n : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [← mul_one_div, hinv_decomp n hn, mul_add, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (∑ n ∈ Finset.Icc 1 N, (iterDivCount 4 n : ℝ)) / (N : ℝ) +
            ∑ k ∈ Finset.Ico 1 N,
              (∑ n ∈ Finset.Icc 1 k, (iterDivCount 4 n : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div]
          congr 1
          simp_rw [Finset.sum_div]
          have hsig1 : ∑ n ∈ Finset.Icc 1 N,
              ∑ k ∈ Finset.Ico n N, (iterDivCount 4 n : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) =
              ∑ p ∈ (Finset.Icc 1 N).sigma (fun n ↦ Finset.Ico n N),
                (iterDivCount 4 p.1 : ℝ) / ((p.2 : ℝ) * ((p.2 : ℝ) + 1)) := by
            rw [Finset.sum_sigma]
          have hsig2 : ∑ k ∈ Finset.Ico 1 N,
              ∑ n ∈ Finset.Icc 1 k, (iterDivCount 4 n : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) =
              ∑ p ∈ (Finset.Ico 1 N).sigma (fun k ↦ Finset.Icc 1 k),
                (iterDivCount 4 p.2 : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) + 1)) := by
            rw [Finset.sum_sigma]
          rw [hsig1, hsig2]
          refine Finset.sum_nbij (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
            (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
          · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hp ⊢
            omega
          · cases p₁; cases p₂; cases h; rfl
          · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Icc] at hq
            refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico]
            omega
  have hS_N : (∑ n ∈ Finset.Icc 1 N, (iterDivCount 4 n : ℝ)) / (N : ℝ) ≤
      (1 + Real.log (N : ℝ)) ^ 3 := by
    have h1 := sum_iterDivCount_le 4 (by norm_num) N hN
    norm_num at h1
    rw [div_le_iff₀ hN_pos]
    nlinarith
  have hS_k : ∑ k ∈ Finset.Ico 1 N,
      (∑ n ∈ Finset.Icc 1 k, (iterDivCount 4 n : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
      (1 + Real.log (N : ℝ)) ^ 3 * ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := sum_iterDivCount_le 4 (by norm_num) k (by omega)
    norm_num at h1
    have hlog_le : 1 + Real.log (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      gcongr; exact_mod_cast hk.2.le
    have hpow : (1 + Real.log (k : ℝ)) ^ 3 ≤ (1 + Real.log (N : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        linarith [Real.log_nonneg this]) hlog_le 3
    calc (∑ n ∈ Finset.Icc 1 k, (iterDivCount 4 n : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1))
        ≤ ((k : ℝ) * (1 + Real.log (k : ℝ)) ^ 3) / ((k : ℝ) * ((k : ℝ) + 1)) := by gcongr
      _ = (1 + Real.log (k : ℝ)) ^ 3 * ((1 : ℝ) / ((k : ℝ) + 1)) := by field_simp [hk_pos.ne']
      _ ≤ (1 + Real.log (N : ℝ)) ^ 3 * ((1 : ℝ) / ((k : ℝ) + 1)) := by gcongr
  have hharm : (1 : ℝ) + ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + 1) ≤
      1 + Real.log (N : ℝ) := by
    have hsum_eq : ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) =
        (1 : ℝ) + ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + 1) := by
      have h1 : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [h1, Finset.sum_insert (by simp), Nat.cast_one, div_one]
      congr 1
      refine Finset.sum_nbij (fun m ↦ m - 1)
        (fun m hm ↦ by simp only [Finset.mem_Ioc, Finset.mem_Ico] at hm ⊢; omega)
        (fun m₁ hm₁ m₂ hm₂ h ↦ by
          rw [Finset.mem_coe, Finset.mem_Ioc] at hm₁ hm₂; dsimp only at h; omega)
        (fun k hk ↦ by
          rw [Finset.mem_coe, Finset.mem_Ico] at hk
          refine ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩), ?_⟩
          dsimp only; omega)
        (fun m hm ↦ by
          rw [Finset.mem_Ioc] at hm
          have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          rw [hsub]; ring)
    rw [← hsum_eq]
    exact harmonic_sum_le_one_add_log N hN
  calc ∑ n ∈ Finset.Icc 1 N, (iterDivCount 4 n : ℝ) / (n : ℝ)
      ≤ (1 + Real.log (N : ℝ)) ^ 3 +
          (1 + Real.log (N : ℝ)) ^ 3 * ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + 1) := by linarith
    _ = (1 + Real.log (N : ℝ)) ^ 3 * (1 + ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + 1)) := by ring
    _ ≤ (1 + Real.log (N : ℝ)) ^ 3 * (1 + Real.log (N : ℝ)) := by gcongr
    _ = (1 + Real.log (N : ℝ)) ^ 4 := by ring

/-- Fourth-moment bound for the truncated Möbius mollifier on `Re s = 1/2`. -/
theorem integral_norm_mollifierDirichlet_pow_four_le {X₀ : ℕ} (hX : 1 ≤ X₀)
    {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 4 ≤
      10 * (T + (X₀ : ℝ) ^ 2) * (1 + Real.log ((X₀ : ℝ) ^ 2)) ^ 4 := by
  let a : ℕ → ℂ := fun n ↦
    (∑ d ∈ n.divisors,
      if 1 ≤ d ∧ d ≤ X₀ ∧ 1 ≤ n / d ∧ n / d ≤ X₀ then
        (μ d : ℂ) * (μ (n / d) : ℂ)
      else 0) * (n : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)
  have hfun : (fun t : ℝ ↦ ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ^ 4) =
      fun t : ℝ ↦ ‖∑ n ∈ Finset.Icc 1 (X₀ ^ 2), a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
    ext t
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← norm_pow,
      mollifierDirichlet_sq_eq X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)]
    congr 2
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [a]
    rw [mul_assoc, ← Complex.cpow_add _ _ hn0]
    congr 2; push_cast; ring
  have hsum_coeff : ∑ n ∈ Finset.Icc 1 (X₀ ^ 2), ‖a n‖ ^ 2 ≤
      (1 + Real.log ((X₀ : ℝ) ^ 2)) ^ 4 := by
    have h1 : ∑ n ∈ Finset.Icc 1 (X₀ ^ 2), ‖a n‖ ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 (X₀ ^ 2), (iterDivCount 4 n : ℝ) / (n : ℝ) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [a]
      rw [norm_mul, mul_pow, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : (-(1 / 2 : ℝ) : ℂ).re = -(1 / 2 : ℝ) := by simp
      rw [hre, sq ((n : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_add hn_pos,
        show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, ← div_eq_mul_inv]
      have hsq : ‖∑ d ∈ n.divisors,
          if 1 ≤ d ∧ d ≤ X₀ ∧ 1 ≤ n / d ∧ n / d ≤ X₀ then
            (μ d : ℂ) * (μ (n / d) : ℂ)
          else 0‖ ^ 2 ≤ (iterDivCount 4 n : ℝ) := by
        have hc := pow_le_pow_left₀ (norm_nonneg _) (norm_mollifierSqCoeff_le X₀ n) 2
        have hmul : (iterDivCount 2 n : ℝ) ^ 2 ≤ (iterDivCount 4 n : ℝ) := by
          rw [sq]; exact_mod_cast iterDivCount_mul_iterDivCount_le 2 2 n
        linarith
      exact div_le_div_of_nonneg_right hsq hn_pos.le
    have h2 := sum_iterDivCount_four_div_le (X₀ ^ 2) (Nat.one_le_pow 2 X₀ hX)
    push_cast at h2
    exact h1.trans h2
  rw [hfun]
  have hmv := integral_norm_dirichletSum_sq_le (X₀ ^ 2) a hT
  push_cast at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left hsum_coeff (by positivity))

/-! ### Section 3: Mellin–Mollifier Contour Shift and Type I / Type II Bounds -/

/-- Uniform exponential decay `‖Gamma w‖ ≤ C * ‖w‖⁻¹ * exp(-|Im w|)` on `-1/2 ≤ Re w ≤ 2`. -/
private lemma exists_norm_Gamma_strip_div_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, (-1 / 2 : ℝ) ≤ w.re → w.re ≤ 2 → w ≠ 0 →
      ‖Complex.Gamma w‖ ≤ C * ‖w‖⁻¹ * Real.exp (-|w.im|) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := exists_stirling_bounds_on_strip (B := 3) (by norm_num)
  have hpi_sub : 0 < π / 2 - 1 := by linarith [Real.pi_gt_three]
  set c₀ : ℝ := π / 2 - 1
  have hpoly : ∀ y : ℝ, 0 ≤ y → (1 + y) ^ (3 : ℕ) * Real.exp (-c₀ * y) ≤
      8 * (6 / c₀ ^ 3 + 1) := by
    intro y hy
    have hexp_ge : 1 + (c₀ * y) ^ 3 / 6 ≤ Real.exp (c₀ * y) := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c₀ * y) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
        show Nat.factorial 3 = 6 by decide] at h
      have h1 : 0 ≤ c₀ * y := by positivity
      have h2 : 0 ≤ (c₀ * y) ^ 2 / 2 := by positivity
      linarith
    have hcub : (1 + y) ^ (3 : ℕ) ≤ 8 * (1 + y ^ 3) := by
      rcases le_or_gt y 1 with hy1 | hy1
      · have h1 : (1 + y) ^ (3 : ℕ) ≤ 8 := by
          calc (1 + y) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) :=
                pow_le_pow_left₀ (by linarith) (by linarith) 3
            _ = 8 := by norm_num
        nlinarith [pow_nonneg hy 3]
      · have h1 : 1 + y ≤ 2 * y := by linarith
        have h2 : (1 + y) ^ (3 : ℕ) ≤ (2 * y) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith) h1 3
        nlinarith
    have hrat : (1 + y ^ 3) / Real.exp (c₀ * y) ≤ 6 / c₀ ^ 3 + 1 := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      have h1 : (1 : ℝ) ≤ Real.exp (c₀ * y) := Real.one_le_exp (by positivity)
      have h2 : y ^ 3 ≤ (6 / c₀ ^ 3) * Real.exp (c₀ * y) := by
        have h4 : y ^ 3 = (6 / c₀ ^ 3) * ((c₀ * y) ^ 3 / 6) := by
          rw [mul_pow]; field_simp [hpi_sub.ne']
        rw [h4]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    rw [show -c₀ * y = -(c₀ * y) by ring, Real.exp_neg, ← div_eq_mul_inv]
    calc (1 + y) ^ 3 / Real.exp (c₀ * y)
        ≤ (8 * (1 + y ^ 3)) / Real.exp (c₀ * y) := by gcongr
      _ = 8 * ((1 + y ^ 3) / Real.exp (c₀ * y)) := by ring
      _ ≤ 8 * (6 / c₀ ^ 3 + 1) := by gcongr
  refine ⟨c₂ * (8 * (6 / c₀ ^ 3 + 1)), by positivity, fun w hlo hhi hw0 ↦ ?_⟩
  have hG : Complex.Gamma w = Complex.Gamma (w + 1) / w := by
    rw [Complex.Gamma_add_one w hw0, mul_div_cancel_left₀ _ hw0]
  have hst1 := (hst (w + 1) (by simp; linarith) (by simp; linarith)).2
  have him1 : (w + 1).im = w.im := by simp
  have hpow_le : (1 + |w.im|) ^ ((w + 1).re - 1 / 2) ≤ (1 + |w.im|) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im]) (by norm_num; linarith)
  have hexp_split : Real.exp (-π * |w.im| / 2) = Real.exp (-c₀ * |w.im|) * Real.exp (-|w.im|) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c₀]; ring
  rw [him1] at hst1
  rw [hG, norm_div, div_eq_mul_inv]
  have hnum : ‖Complex.Gamma (w + 1)‖ ≤ (c₂ * (8 * (6 / c₀ ^ 3 + 1))) * Real.exp (-|w.im|) := by
    calc ‖Complex.Gamma (w + 1)‖
        ≤ c₂ * (1 + |w.im|) ^ ((w + 1).re - 1 / 2) * Real.exp (-π * |w.im| / 2) := hst1
      _ = c₂ * ((1 + |w.im|) ^ ((w + 1).re - 1 / 2) * Real.exp (-c₀ * |w.im|)) *
            Real.exp (-|w.im|) := by rw [hexp_split]; ring
      _ ≤ c₂ * ((1 + |w.im|) ^ (3 : ℕ) * Real.exp (-c₀ * |w.im|)) * Real.exp (-|w.im|) := by gcongr
      _ ≤ c₂ * (8 * (6 / c₀ ^ 3 + 1)) * Real.exp (-|w.im|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hpoly |w.im| (abs_nonneg _)) hc₂.le)
            (Real.exp_pos _).le
  calc ‖Complex.Gamma (w + 1)‖ * ‖w‖⁻¹
      ≤ ((c₂ * (8 * (6 / c₀ ^ 3 + 1))) * Real.exp (-|w.im|)) * ‖w‖⁻¹ := by gcongr
    _ = c₂ * (8 * (6 / c₀ ^ 3 + 1)) * ‖w‖⁻¹ * Real.exp (-|w.im|) := by ring

/-- Residue computation for `Y^w * Gamma w * riemannZeta (w + ρ) * M_{X₀}(w + ρ)` at `w = 0`
and `w = 1 - ρ` when `riemannZeta ρ = 0` and `1/2 < ρ.re < 1`. -/
private lemma residues_mellin_mollifier_general {X₀ : ℕ} {Y : ℝ} (hY : 0 < Y) {ρ : ℂ}
    (hζρ : riemannZeta ρ = 0) (hρ1 : ρ ≠ 1) (hρre : ρ.re < 1) :
    let G : ℂ → ℂ := fun w ↦
      (Y : ℂ) ^ w * Complex.Gamma w * riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ)
    MeromorphicAt G 0 ∧ TauCeti.Contour.residue G 0 = 0 ∧
    MeromorphicAt G (1 - ρ) ∧
      TauCeti.Contour.residue G (1 - ρ) =
        (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1 := by
  intro G
  have hY0 : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hY.ne'
  have hpow_an : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ (Y : ℂ) ^ w) z := fun z ↦
    (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ)) (Or.inl hY0)).analyticAt z
  have hM_an : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ mollifierDirichlet X₀ (w + ρ)) z := fun z ↦ by
    refine Differentiable.analyticAt (Differentiable.fun_sum fun m hm ↦ ?_) z
    rw [Finset.mem_Icc] at hm
    exact (Differentiable.const_cpow (differentiable_id.add_const ρ).neg
      (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).const_mul _
  have hζ_an0 : AnalyticAt ℂ (fun w : ℂ ↦ riemannZeta (w + ρ)) 0 := by
    have h : AnalyticAt ℂ riemannZeta ((0 : ℂ) + ρ) := by
      simpa only [zero_add] using analyticOn_riemannZeta ρ hρ1
    exact AnalyticAt.comp (g := riemannZeta) (f := fun w : ℂ ↦ w + ρ) h
      (analyticAt_id.add analyticAt_const)
  have hGamma_an_pos : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ Complex.Gamma z := by
    intro z hz
    refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
    have hopen : IsOpen {u : ℂ | (0 : ℝ) < u.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hz] with u hu
    exact Complex.differentiableAt_Gamma u fun m hm ↦ by
      have := congrArg Complex.re hm; simp at this
      linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
  have hG1_an0 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + 1)) 0 := by
    have h : AnalyticAt ℂ Complex.Gamma ((0 : ℂ) + 1) := by
      simpa only [zero_add] using hGamma_an_pos 1 (by simp)
    exact AnalyticAt.comp (g := Complex.Gamma) (f := fun w : ℂ ↦ w + 1) h
      (analyticAt_id.add analyticAt_const)
  have hmero0 : MeromorphicAt G 0 := by
    have heq : G =ᶠ[𝓝[≠] 0] fun w ↦
        (w - 0)⁻¹ * ((Y : ℂ) ^ w * Complex.Gamma (w + 1) *
          riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ)) := by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      dsimp only [G]; rw [sub_zero, Complex.Gamma_add_one w hw]; field_simp [hw]
    exact ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv.mul
      ((((hpow_an 0).mul hG1_an0).mul hζ_an0).mul (hM_an 0)).meromorphicAt).congr heq.symm
  have hres0 : TauCeti.Contour.residue G 0 = 0 := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero0 ?_
    have hlim : Tendsto (fun w : ℂ ↦
        (Y : ℂ) ^ w * Complex.Gamma (w + 1) * riemannZeta (w + ρ) *
          mollifierDirichlet X₀ (w + ρ)) (𝓝[≠] 0) (𝓝 0) := by
      have h : Tendsto (fun w : ℂ ↦
          (Y : ℂ) ^ w * Complex.Gamma (w + 1) * riemannZeta (w + ρ) *
            mollifierDirichlet X₀ (w + ρ)) (𝓝[≠] 0)
          (𝓝 ((Y : ℂ) ^ (0 : ℂ) * Complex.Gamma ((0 : ℂ) + 1) *
            riemannZeta ((0 : ℂ) + ρ) * mollifierDirichlet X₀ ((0 : ℂ) + ρ))) :=
        ((((hpow_an 0).mul hG1_an0).mul hζ_an0).mul
          (hM_an 0)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa only [zero_add, hζρ, mul_zero, zero_mul] using h
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    dsimp only [G]; rw [sub_zero, Complex.Gamma_add_one w hw]; ring
  have h1ρ_re : 0 < (1 - ρ).re := by simp [hρre]
  have hcomp_z1 : AnalyticAt ℂ (fun w : ℂ ↦ riemannZeta₁ (w + ρ)) (1 - ρ) := by
    have h : AnalyticAt ℂ riemannZeta₁ ((1 - ρ) + ρ) := by
      simpa only [sub_add_cancel] using analyticAt_riemannZeta₁ 1
    exact AnalyticAt.comp (g := riemannZeta₁) (f := fun w : ℂ ↦ w + ρ) h
      (analyticAt_id.add analyticAt_const)
  have hnum_an : AnalyticAt ℂ (fun w : ℂ ↦
      (Y : ℂ) ^ w * Complex.Gamma w * riemannZeta₁ (w + ρ) *
        mollifierDirichlet X₀ (w + ρ)) (1 - ρ) :=
    (((hpow_an (1 - ρ)).mul (hGamma_an_pos (1 - ρ) h1ρ_re)).mul hcomp_z1).mul (hM_an (1 - ρ))
  have hmero1 : MeromorphicAt G (1 - ρ) := by
    have heq : G =ᶠ[𝓝[≠] (1 - ρ)] fun w ↦
        (w - (1 - ρ))⁻¹ * ((Y : ℂ) ^ w * Complex.Gamma w * riemannZeta₁ (w + ρ) *
          mollifierDirichlet X₀ (w + ρ)) := by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 1 - ρ)
      have hne1 : w + ρ ≠ 1 := fun h ↦ hw (by linear_combination h)
      have hsub : w + ρ - 1 = w - (1 - ρ) := by ring
      dsimp only [G]; rw [riemannZeta_eq_inv_sub_mul hne1, hsub]; ring
    exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
      hnum_an.meromorphicAt).congr heq.symm
  have hres1 : TauCeti.Contour.residue G (1 - ρ) =
      (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1 := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero1 ?_
    have hlim : Tendsto (fun w : ℂ ↦
        (Y : ℂ) ^ w * Complex.Gamma w * riemannZeta₁ (w + ρ) *
          mollifierDirichlet X₀ (w + ρ)) (𝓝[≠] (1 - ρ))
        (𝓝 ((Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1)) := by
      have h := hnum_an.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {1 - ρ}ᶜ))
      simpa [sub_add_cancel, riemannZeta₁_one] using h
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 1 - ρ)
    have hne1 : w + ρ ≠ 1 := fun h ↦ hw (by linear_combination h)
    have hsub : w + ρ - 1 = w - (1 - ρ) := by ring
    have hsub0 : w - (1 - ρ) ≠ 0 := sub_ne_zero.mpr hw
    dsimp only [G]; rw [riemannZeta_eq_inv_sub_mul hne1, hsub]; field_simp [hsub0]
  exact ⟨hmero0, hres0, hmero1, hres1⟩

private lemma rpow_mul_exp_neg_le_general (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 ≤ y → (1 + y) ^ A * Real.exp (-y) ≤ C * Real.exp (-y / 2) := by
  set k : ℕ := Nat.ceil A
  refine ⟨(4 : ℝ) ^ k * (1 + (k.factorial : ℝ)), by positivity, fun y hy ↦ ?_⟩
  set u : ℝ := y / 2
  have hu : 0 ≤ u := by positivity
  have h1 : (1 + y) ^ A ≤ (1 + y) ^ k := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil A)
  have h2 : (1 + y) ^ k ≤ 2 ^ k * (1 + u) ^ k := by
    have : 1 + y ≤ 2 * (1 + u) := by dsimp only [u]; linarith
    calc (1 + y) ^ k ≤ (2 * (1 + u)) ^ k := pow_le_pow_left₀ (by linarith) this k
      _ = 2 ^ k * (1 + u) ^ k := mul_pow _ _ _
  have h3 : (1 + u) ^ k ≤ 2 ^ k * (1 + u ^ k) := by
    rcases le_or_gt u 1 with hu1 | hu1
    · calc (1 + u) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ ≤ 2 ^ k * (1 + u ^ k) := by
          nlinarith [pow_nonneg hu k, pow_pos (by norm_num : (0 : ℝ) < 2) k]
    · calc (1 + u) ^ k ≤ (2 * u) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ = 2 ^ k * u ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (1 + u ^ k) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  have h4 : u ^ k ≤ (k.factorial : ℝ) * Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu (k + 1)
    have hterm : u ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), u ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    exact (div_le_iff₀ hfac).mp (hterm.trans hsum) |>.trans_eq (mul_comm _ _)
  have h5 : 1 + u ^ k ≤ (1 + (k.factorial : ℝ)) * Real.exp u := by
    have h1e : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu
    nlinarith
  have hexp_split : Real.exp (-y) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
  have hcancel : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4pow : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  calc (1 + y) ^ A * Real.exp (-y)
      ≤ (1 + y) ^ k * Real.exp (-y) := by gcongr
    _ ≤ (2 ^ k * (2 ^ k * ((1 + (k.factorial : ℝ)) * Real.exp u))) * Real.exp (-y) := by
        gcongr; exact h2.trans (by gcongr; exact h3.trans (by gcongr))
    _ = (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * (Real.exp u * Real.exp (-u)) * Real.exp (-u) := by
        rw [hexp_split, ← h4pow]; ring
    _ = (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * Real.exp (-y / 2) := by
        rw [hcancel, mul_one]; congr 2; dsimp only [u]; ring

/-- Mellin contour shift for the truncated Möbius mollifier at any zero `ρ` with `1/2 < ρ.re`. -/
private lemma mellin_mollifier_contour_shift_general {X₀ : ℕ} {Y : ℝ} (hY : 0 < Y) {ρ : ℂ}
    (hζρ : riemannZeta ρ = 0) (hρ_lo : (1 / 2 : ℝ) < ρ.re) :
    let G : ℂ → ℂ := fun w ↦
      (Y : ℂ) ^ w * Complex.Gamma w * riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ)
    HasSum (fun n : ℕ ↦ mollifierConv X₀ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ))
      ((Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1 +
        ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, G (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I)) := by
  intro G
  have hρ_lt1 : ρ.re < 1 := by
    by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζρ
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hρ_lt1; linarith
  set u₀ : ℝ := 1 / 2 - ρ.re
  have hu₀_lo : (-1 / 2 : ℝ) < u₀ := by dsimp only [u₀]; linarith
  have hu₀_hi : u₀ < 0 := by dsimp only [u₀]; linarith
  have hu₀_abs : 0 < |u₀| := abs_pos.mpr hu₀_hi.ne
  set f : ℕ → ℂ := fun n ↦ mollifierConv X₀ n * (n : ℂ) ^ (-ρ)
  have hterm_eq : ∀ (w : ℂ) (n : ℕ),
      LSeries.term f w n = LSeries.term (mollifierConv X₀) (w + ρ) n := by
    intro w n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [LSeries.term, hn, ↓reduceIte, f, Complex.cpow_add _ _ hn0, Complex.cpow_neg]
      field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)]
  have hL_sum : LSeriesSummable f (2 : ℂ) :=
    ((LSeries_mollifierConv_eq (X₀ := X₀) (s := (2 : ℂ) + ρ) (by simp; linarith)).1).congr
      (fun n ↦ (hterm_eq 2 n).symm)
  have hhasSum := TauCeti.LSeries.hasSum_mellinInv_Gamma_mul_LSeries (f := f)
    (by simp [f]) (by norm_num : (0 : ℝ) < 2) hL_sum (inv_pos.mpr hY)
  have hmel_eq : mellinInv 2 (fun w ↦ Complex.Gamma w * LSeries f w) Y⁻¹ =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I) := by
    rw [mellinInv, Complex.real_smul, one_div, ofReal_inv]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hw_re : (1 : ℝ) < ((2 : ℂ) + (v : ℂ) * I + ρ).re := by simp; linarith
    have hLw : LSeries f ((2 : ℂ) + (v : ℂ) * I) =
        riemannZeta ((2 : ℂ) + (v : ℂ) * I + ρ) *
          mollifierDirichlet X₀ ((2 : ℂ) + (v : ℂ) * I + ρ) := by
      have hL_eq : LSeries f ((2 : ℂ) + (v : ℂ) * I) =
          LSeries (mollifierConv X₀) ((2 : ℂ) + (v : ℂ) * I + ρ) := by
        unfold LSeries
        exact tsum_congr (hterm_eq ((2 : ℂ) + (v : ℂ) * I))
      rw [hL_eq, (LSeries_mollifierConv_eq X₀ hw_re).2]
    have hpow : ((Y⁻¹ : ℝ) : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) =
        (Y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) := by
      have hY0 : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hY.ne'
      have hYi0 : ((Y⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (inv_pos.mpr hY).ne'
      rw [Complex.cpow_def_of_ne_zero hYi0, Complex.cpow_def_of_ne_zero hY0,
        ← Complex.ofReal_log (inv_pos.mpr hY).le, ← Complex.ofReal_log hY.le, Real.log_inv]
      push_cast; ring_nf
    simp only [smul_eq_mul, G]
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, hpow, hLw]; ring
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_Gamma_strip_div_norm_le
  have hG_cont_line : ∀ u : ℝ, (-1 / 2 : ℝ) < u → u ≠ 0 → u ≠ 1 - ρ.re →
      Continuous fun v : ℝ ↦ G ((u : ℂ) + (v : ℂ) * I) := by
    intro u hu0 hu_nz hu1
    refine continuous_iff_continuousAt.mpr fun v ↦ ?_
    set w : ℂ := (u : ℂ) + (v : ℂ) * I
    have hw_ne0 : w ≠ 0 := fun h ↦ hu_nz (by simpa [w] using congrArg Complex.re h)
    have hGm : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ by
      have hre : u = -(m : ℝ) := by
        simpa only [w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, neg_re, natCast_re] using congrArg Complex.re h
      rcases m with _ | m
      · rw [Nat.cast_zero, neg_zero] at hre; exact hu_nz hre
      · have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith
    have hw_ne1 : w + ρ ≠ 1 := fun h ↦ hu1 (by
      have := congrArg Complex.re h; simp [w] at this; linarith)
    have hpow_d : DifferentiableAt ℂ (fun z : ℂ ↦ (Y : ℂ) ^ z) w :=
      (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hY.ne'))) w
    have hM_d : DifferentiableAt ℂ (fun z : ℂ ↦ mollifierDirichlet X₀ (z + ρ)) w :=
      (Differentiable.fun_sum fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        exact (Differentiable.const_cpow (differentiable_id.add_const ρ).neg
          (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).const_mul _) w
    have hG_d : DifferentiableAt ℂ G w :=
      ((hpow_d.mul (Complex.differentiableAt_Gamma w hGm)).mul
        ((differentiableAt_riemannZeta hw_ne1).comp w (differentiableAt_id.add_const ρ))).mul hM_d
    exact hG_d.continuousAt.comp (f := fun v : ℝ ↦ (u : ℂ) + (v : ℂ) * I)
      (by fun_prop : Continuous fun v : ℝ ↦ (u : ℂ) + (v : ℂ) * I).continuousAt
  have hInt_right : Integrable fun v : ℝ ↦ G ((2 : ℂ) + (v : ℂ) * I) := by
    have hcont : Continuous fun v : ℝ ↦ G ((2 : ℂ) + (v : ℂ) * I) := by
      simpa using hG_cont_line 2 (by norm_num) (by norm_num) (by linarith)
    refine ((integrable_exp_neg_abs_mul zero_lt_one).const_mul
      (Y ^ (2 : ℝ) * CΓ * 2 * (2 * Real.sqrt (X₀ : ℝ)))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    set w : ℂ := (2 : ℂ) + (v : ℂ) * I
    have hw0 : w ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [w] at this
    have hnorm_w : (1 : ℝ) ≤ ‖w‖ := by
      have := Complex.abs_re_le_norm w; simp [w] at this; linarith
    have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-|v|) := by
      have h1 := hΓ w (by simp [w]; norm_num) (by simp [w]) hw0
      have hinv : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnorm_w
      have him : |w.im| = |v| := by simp [w]
      rw [him] at h1
      calc ‖Complex.Gamma w‖ ≤ CΓ * ‖w‖⁻¹ * Real.exp (-|v|) := h1
        _ ≤ CΓ * 1 * Real.exp (-|v|) := by gcongr
        _ = CΓ * Real.exp (-|v|) := by ring
    have hζ_bd : ‖riemannZeta (w + ρ)‖ ≤ 2 := by
      have hre : (1 : ℝ) < (w + ρ).re := by simp [w]; linarith
      have h1 := norm_riemannZeta_le_one_add_inv hre
      have h2 : 1 / ((w + ρ).re - 1) ≤ 1 := by rw [div_le_one (by linarith)]; simp [w]; linarith
      linarith
    have hM_bd : ‖mollifierDirichlet X₀ (w + ρ)‖ ≤ 2 * Real.sqrt (X₀ : ℝ) :=
      norm_mollifierDirichlet_le_two_sqrt (by simp [w]; linarith)
    have hpow_bd : ‖(Y : ℂ) ^ w‖ = Y ^ (2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp [w]
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, hpow_bd, show -(1 : ℝ) * |v| = -|v| by ring]
    calc Y ^ (2 : ℝ) * ‖Complex.Gamma w‖ * ‖riemannZeta (w + ρ)‖ * ‖mollifierDirichlet X₀ (w + ρ)‖
        ≤ Y ^ (2 : ℝ) * (CΓ * Real.exp (-|v|)) * 2 * (2 * Real.sqrt (X₀ : ℝ)) := by gcongr
      _ = Y ^ (2 : ℝ) * CΓ * 2 * (2 * Real.sqrt (X₀ : ℝ)) * Real.exp (-|v|) := by ring
  have hInt_left : Integrable fun v : ℝ ↦ G ((u₀ : ℂ) + (v : ℂ) * I) := by
    have hcont := hG_cont_line u₀ hu₀_lo (by linarith) (by dsimp only [u₀]; linarith)
    refine ((integrable_norm_riemannZeta_half_mul_exp ρ.im).const_mul
      (Y ^ u₀ * (CΓ * |u₀|⁻¹) * (2 * Real.sqrt (X₀ : ℝ)))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    set w : ℂ := (u₀ : ℂ) + (v : ℂ) * I
    have hw0 : w ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [w] at this; linarith
    have hnorm_w : |u₀| ≤ ‖w‖ := by
      have hre_w : w.re = u₀ := by simp [w]
      have := Complex.abs_re_le_norm w; rwa [hre_w] at this
    have hG_bd : ‖Complex.Gamma w‖ ≤ (CΓ * |u₀|⁻¹) * Real.exp (-|v|) := by
      have h1 := hΓ w (by simp [w]; linarith) (by simp [w]; linarith) hw0
      have hinv : ‖w‖⁻¹ ≤ |u₀|⁻¹ := inv_anti₀ hu₀_abs hnorm_w
      have him : |w.im| = |v| := by simp [w]
      rw [him] at h1
      calc ‖Complex.Gamma w‖ ≤ CΓ * ‖w‖⁻¹ * Real.exp (-|v|) := h1
        _ ≤ CΓ * |u₀|⁻¹ * Real.exp (-|v|) := by gcongr
    have hwρ_eq : w + ρ = ((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [w, u₀]; ring
    have hM_bd : ‖mollifierDirichlet X₀ (w + ρ)‖ ≤ 2 * Real.sqrt (X₀ : ℝ) :=
      norm_mollifierDirichlet_le_two_sqrt (by rw [hwρ_eq]; simp)
    rw [hwρ_eq] at hM_bd
    have hpow_bd : ‖(Y : ℂ) ^ w‖ = Y ^ u₀ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp [w]
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, hpow_bd, hwρ_eq]
    calc Y ^ u₀ * ‖Complex.Gamma w‖ * ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
          ‖mollifierDirichlet X₀ (((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I)‖
        ≤ Y ^ u₀ * ((CΓ * |u₀|⁻¹) * Real.exp (-|v|)) *
          ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * (2 * Real.sqrt (X₀ : ℝ)) := by
            gcongr
      _ = Y ^ u₀ * (CΓ * |u₀|⁻¹) * (2 * Real.sqrt (X₀ : ℝ)) *
          (‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|)) := by ring
  set res : ℂ := (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1
  obtain ⟨hmero0, hres0, hmero1, hres1⟩ :=
    residues_mellin_mollifier_general (X₀ := X₀) hY hζρ hρ1 hρ_lt1
  have hrect_eq : ∀ R : ℝ, |ρ.im| + 2 ≤ R →
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)) -
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)) -
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)) -
          (∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I))) = res := by
    intro R hR
    set z_bl : ℂ := (u₀ : ℂ) + ((-R : ℝ) : ℂ) * I
    set w_tr : ℂ := (2 : ℂ) + (R : ℂ) * I
    have hz_re : z_bl.re = u₀ := by simp [z_bl]
    have hw_re : w_tr.re = 2 := by simp [w_tr]
    have hz_im : z_bl.im = -R := by simp [z_bl]
    have hw_im : w_tr.im = R := by simp [w_tr]
    set U : Set ℂ := {w : ℂ | (-3 / 4 : ℝ) < w.re ∧ w.re < 3}
    set S_sing : Finset ℂ := {0, 1 - ρ}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := by
      intro w hw
      rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, Set.uIcc_of_le (by linarith)] at hw
      exact ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have hG_diff : DifferentiableOn ℂ G (U \ (S_sing : Set ℂ)) := by
      intro w ⟨hwU, hwS⟩
      have hw0 : w ≠ 0 := fun h ↦ hwS (Finset.mem_coe.mpr (by rw [h]; simp [S_sing]))
      have hw1ρ : w ≠ 1 - ρ := fun h ↦ hwS (Finset.mem_coe.mpr (by rw [h]; simp [S_sing]))
      have hw_ne1 : w + ρ ≠ 1 := fun h ↦ hw1ρ (by linear_combination h)
      have hGm : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ by
        have hre : w.re = -(m : ℝ) := by
          simpa only [neg_re, natCast_re] using congrArg Complex.re h
        rcases m with _ | m
        · exact hw0 (by simpa only [Nat.cast_zero, neg_zero] using h)
        · have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          linarith [hwU.1]
      have hpow_d : DifferentiableAt ℂ (fun z : ℂ ↦ (Y : ℂ) ^ z) w :=
        (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
          (Or.inl (ofReal_ne_zero.mpr hY.ne'))) w
      have hM_d : DifferentiableAt ℂ (fun z : ℂ ↦ mollifierDirichlet X₀ (z + ρ)) w :=
        (Differentiable.fun_sum fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          exact (Differentiable.const_cpow (differentiable_id.add_const ρ).neg
            (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).const_mul _) w
      exact (((hpow_d.mul (Complex.differentiableAt_Gamma w hGm)).mul
        ((differentiableAt_riemannZeta hw_ne1).comp w (differentiableAt_id.add_const ρ))).mul
        hM_d).differentiableWithinAt
    have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_sing : Set ℂ) := by
      intro s hs hmem
      rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hw_re, hz_im, hw_im] at hs
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
          zero_re, zero_im] at hs
        rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith [abs_nonneg ρ.im]
      · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
          sub_re, one_re, sub_im, one_im, zero_sub] at hs
        have hρim := abs_lt.mp (by linarith : |ρ.im| < R)
        rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hG_diff
      (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
      (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
      (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
    have h0_ne : (0 : ℂ) ≠ 1 - ρ := fun h ↦ hρ1 (by linear_combination h)
    have hρim_lt : -R < -ρ.im ∧ -ρ.im < R := by
      have := abs_lt.mp (by linarith : |ρ.im| < R); exact ⟨by linarith, by linarith⟩
    have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 0 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        simp only [zero_re, zero_im]
        exact ⟨⟨by linarith, by norm_num⟩,
          ⟨by linarith [abs_nonneg ρ.im], by linarith [abs_nonneg ρ.im]⟩⟩)
    have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 (1 - ρ) = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using hρim_lt⟩)
    have hsum_res : ∑ s ∈ S_sing,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s •
          TauCeti.Contour.residue G s = res := by
      simp only [S_sing, Finset.sum_pair h0_ne, hw0, hw1, one_smul]
      dsimp only [G, res]; rw [hres0, hres1, zero_add]
    have hG_cont_fr : ContinuousOn G (frontier (Complex.Rectangle z_bl w_tr)) :=
      hG_diff.continuousOn.mono fun s hs ↦
        ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩
    have hrect_int := Complex.integral_rectBoundary hG_cont_fr
    rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
    rw [hsum_res] at hres_thm
    rw [hrect_int] at hres_thm
    simp only [ofReal_ofNat, smul_eq_mul] at hres_thm
    have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) hres_thm
    rw [← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
    rw [← hmul]
    simp only [ofReal_mul, ofReal_ofNat]
    have hpiC : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpiC, Complex.I_ne_zero]
    simp_rw [mul_comm I (_ : ℂ)]
    ring
  obtain ⟨Cζ, A, hCζ, hA, hζ_st⟩ := exists_norm_riemannZeta_le_on_strip (1 / 2) 3
  obtain ⟨Ce, hCe, he_rpow⟩ := rpow_mul_exp_neg_le_general A
  have hhor_zero : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ u in u₀..2, G ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    intro sgn hsgn
    set K_h : ℝ :=
      max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * Cζ * (2 * Real.sqrt (X₀ : ℝ)) * (2 : ℝ) ^ A * Ce
    have hbd : ∀ᶠ R : ℝ in atTop,
        ‖∫ u in u₀..2, G ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤
          ((2 - u₀) * K_h) * Real.exp (-R / 2) := by
      filter_upwards [Filter.eventually_ge_atTop (2 * |ρ.im| + 4)] with R hR
      have hR_pos : 0 < R := by linarith [abs_nonneg ρ.im]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K_h * Real.exp (-R / 2))
        (fun u hu ↦ ?_)).trans ?_
      · rw [Set.uIoc_of_le (by linarith)] at hu
        set w : ℂ := (u : ℂ) + ((sgn * R : ℝ) : ℂ) * I
        have hw_im : |w.im| = R := by simp [w, abs_mul, hsgn, abs_of_pos hR_pos]
        have hw0 : w ≠ 0 := fun h ↦ by
          rw [h, zero_im, abs_zero] at hw_im; linarith
        have hnorm_w : (1 : ℝ) ≤ ‖w‖ := by
          have := Complex.abs_im_le_norm w; rw [hw_im] at this; linarith [abs_nonneg ρ.im]
        have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-R) := by
          have hre_w : w.re = u := by simp [w]
          have h1 := hΓ w (by linarith [hu.1]) (by linarith [hu.2]) hw0
          have hinv : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnorm_w
          rw [hw_im] at h1
          calc ‖Complex.Gamma w‖ ≤ CΓ * ‖w‖⁻¹ * Real.exp (-R) := h1
            _ ≤ CΓ * 1 * Real.exp (-R) := by gcongr
            _ = CΓ * Real.exp (-R) := by ring
        have hwρ_im_ge : 1 ≤ |(w + ρ).im| := by
          have h1 : |(w + ρ).im| = |sgn * R + ρ.im| := by simp [w]
          rw [h1]
          have h2 := abs_sub_abs_le_abs_sub (sgn * R) (-ρ.im)
          rw [sub_neg_eq_add, abs_neg, abs_mul, hsgn, one_mul, abs_of_pos hR_pos] at h2; linarith
        have hwρ_im_le : 1 + |(w + ρ).im| ≤ 2 * (1 + R) := by
          have h1 : |(w + ρ).im| = |sgn * R + ρ.im| := by simp [w]
          rw [h1]
          have h2 : |sgn * R + ρ.im| ≤ R + |ρ.im| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, hsgn, one_mul, abs_of_pos hR_pos])
          linarith [abs_nonneg ρ.im]
        have hwρ_re_ge : (1 / 2 : ℝ) ≤ (w + ρ).re := by
          have : (w + ρ).re = u + ρ.re := by simp [w]
          dsimp only [u₀] at hu; linarith [hu.1]
        have hζ_bd : ‖riemannZeta (w + ρ)‖ ≤ Cζ * ((2 : ℝ) ^ A * (1 + R) ^ A) := by
          have h1 := hζ_st (w + ρ) hwρ_re_ge (by simp [w]; linarith [hu.2]) hwρ_im_ge
          have h2 : (1 + |(w + ρ).im|) ^ A ≤ (2 * (1 + R)) ^ A :=
            Real.rpow_le_rpow (by positivity) hwρ_im_le hA
          rw [Real.mul_rpow (by norm_num) (by linarith)] at h2
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hCζ.le)
        have hM_bd : ‖mollifierDirichlet X₀ (w + ρ)‖ ≤ 2 * Real.sqrt (X₀ : ℝ) :=
          norm_mollifierDirichlet_le_two_sqrt hwρ_re_ge
        have hpow_bd : ‖(Y : ℂ) ^ w‖ ≤ max (Y ^ u₀) (Y ^ (2 : ℝ)) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp only [w, add_re, ofReal_re, mul_re,
            I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
          rcases le_or_gt 1 Y with hY1 | hY1
          · exact (Real.rpow_le_rpow_of_exponent_le hY1 hu.2).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_exponent_ge hY hY1.le hu.1.le).trans (le_max_left _ _)
        dsimp only [G, K_h]; rw [norm_mul, norm_mul, norm_mul]
        calc ‖(Y : ℂ) ^ w‖ * ‖Complex.Gamma w‖ * ‖riemannZeta (w + ρ)‖ *
              ‖mollifierDirichlet X₀ (w + ρ)‖
            ≤ max (Y ^ u₀) (Y ^ (2 : ℝ)) * (CΓ * Real.exp (-R)) *
              (Cζ * ((2 : ℝ) ^ A * (1 + R) ^ A)) * (2 * Real.sqrt (X₀ : ℝ)) := by gcongr
          _ = max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * Cζ * (2 * Real.sqrt (X₀ : ℝ)) * (2 : ℝ) ^ A *
              ((1 + R) ^ A * Real.exp (-R)) := by ring
          _ ≤ max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * Cζ * (2 * Real.sqrt (X₀ : ℝ)) * (2 : ℝ) ^ A *
              (Ce * Real.exp (-R / 2)) :=
              mul_le_mul_of_nonneg_left (he_rpow R hR_pos.le) (by positivity)
          _ = _ := by ring
      · rw [abs_of_nonneg (by linarith)]; ring_nf; exact le_rfl
    have hlim_exp : Tendsto (fun R : ℝ ↦ ((2 - u₀) * K_h) * Real.exp (-R / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ -R / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ((2 - u₀) * K_h)
    exact squeeze_zero_norm' hbd hlim_exp
  have hlim_top := hhor_zero 1 (by norm_num)
  have hlim_bot := hhor_zero (-1) (by norm_num)
  have hlim_right := MeasureTheory.intervalIntegral_tendsto_integral hInt_right
    tendsto_neg_atTop_atBot tendsto_id
  have hlim_left := MeasureTheory.intervalIntegral_tendsto_integral hInt_left
    tendsto_neg_atTop_atBot tendsto_id
  have hlim_lhs := ((hlim_right.const_mul (((2 * π : ℝ) : ℂ)⁻¹)).sub
    (hlim_left.const_mul (((2 * π : ℝ) : ℂ)⁻¹))).sub
    ((hlim_top.sub hlim_bot).const_mul ((2 * (π : ℂ) * I)⁻¹))
  simp only [id_eq, one_mul, neg_one_mul] at hlim_lhs
  have hlim_const : Tendsto (fun R : ℝ ↦
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)) -
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)) -
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)) -
          (∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I)))) atTop (𝓝 res) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_ge_atTop (|ρ.im| + 2)] with R hR
      exact (hrect_eq R hR).symm)
  have hshift_eq : ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I)) =
      res + ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, G ((u₀ : ℂ) + (v : ℂ) * I)) := by
    have h := tendsto_nhds_unique hlim_lhs hlim_const
    simp only [sub_zero, mul_zero] at h
    linear_combination h
  rw [hmel_eq, hshift_eq] at hhasSum
  exact hhasSum.congr_fun fun n ↦ by dsimp only [f]; rw [div_eq_mul_inv]

/-- Tail bound `‖∑' k, mollifierConv X₀ (U + 1 + k) * (U + 1 + k)^(-ρ) * exp(-(U + 1 + k)/X)‖ ≤ 1/8`
-/
private lemma carlson_mellin_tail_le {T X : ℝ} {X₀ : ℕ} {ρ : ℂ}
    (hT : Real.exp 200 ≤ T) (hX16 : 16 ≤ X) (hXT : X ≤ T) (hρ : 0 ≤ ρ.re) :
    let U : ℕ := Nat.ceil (X * (Real.log T) ^ 2)
    let term : ℕ → ℂ := fun n ↦
      mollifierConv X₀ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / X) : ℂ)
    ‖∑' k : ℕ, term (U + 1 + k)‖ ≤ 1 / 8 := by
  intro U term
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 200) hT
  have hX_pos : 0 < X := by linarith
  have hlogT_ge : (200 : ℝ) ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT; rwa [Real.log_exp] at this
  set r : ℝ := Real.exp (-(1 : ℝ) / (2 * X))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) (by positivity))
  have h1mr : 1 / (4 * X) ≤ 1 - r := by
    have hinv : r ≤ 1 / (1 + 1 / (2 * X)) := by
      dsimp only [r]
      rw [show -(1 : ℝ) / (2 * X) = -(1 / (2 * X)) by ring, Real.exp_neg, one_div (1 + 1 / (2 * X))]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (2 * X))])
    have h2 : 1 - 1 / (1 + 1 / (2 * X)) = (1 / (2 * X)) / (1 + 1 / (2 * X)) := by
      field_simp [hX_pos.ne']; ring
    have h3 : 1 + 1 / (2 * X) ≤ 2 := by
      have : 1 / (2 * X) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith); linarith
    have h4 : 1 / (4 * X) ≤ (1 / (2 * X)) / (1 + 1 / (2 * X)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [div_mul_cancel₀ (1 : ℝ) (by positivity : (2 * X) ≠ 0)]
    linarith
  have hterm_tail : ∀ k : ℕ, ‖term (U + 1 + k)‖ ≤
      (2 * X * Real.exp (-(U : ℝ) / (2 * X))) * r ^ k := by
    intro k
    set n : ℕ := U + 1 + k
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hconv_le : ‖mollifierConv X₀ n‖ ≤ (n : ℝ) :=
      (norm_mollifierConv_le_iterDivCount X₀ n).trans (by exact_mod_cast iterDivCount_two_le n)
    have hnpow : ‖(n : ℂ) ^ (-ρ)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    have hue : (n : ℝ) * Real.exp (-(n : ℝ) / (2 * X)) ≤ 2 * X := by
      have h1 : (n : ℝ) / (2 * X) ≤ Real.exp ((n : ℝ) / (2 * X)) := by
        linarith [Real.add_one_le_exp ((n : ℝ) / (2 * X))]
      have h2 : (n : ℝ) / (2 * X) * Real.exp (-((n : ℝ) / (2 * X))) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h1
      have h3 : (n : ℝ) * Real.exp (-(n : ℝ) / (2 * X)) =
          (2 * X) * ((n : ℝ) / (2 * X) * Real.exp (-((n : ℝ) / (2 * X)))) := by
        rw [show -(n : ℝ) / (2 * X) = -((n : ℝ) / (2 * X)) by ring]; field_simp [hX_pos.ne']
      rw [h3]; nlinarith
    have hexp_n : Real.exp (-(n : ℝ) / X) =
        Real.exp (-(n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrk : Real.exp (-(n : ℝ) / (2 * X)) ≤ Real.exp (-(U : ℝ) / (2 * X)) * r ^ k := by
      have hpow : r ^ k = Real.exp (-(k : ℝ) / (2 * X)) := by
        dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [hpow, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hn_cast : (n : ℝ) = (U : ℝ) + 1 + (k : ℝ) := by dsimp only [n]; push_cast; ring
      rw [hn_cast]
      have : -((U : ℝ) + 1 + (k : ℝ)) / (2 * X) =
          -(U : ℝ) / (2 * X) + -(k : ℝ) / (2 * X) - 1 / (2 * X) := by ring
      rw [this]; linarith [div_pos one_pos (by positivity : (0 : ℝ) < 2 * X)]
    dsimp only [term]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_n]
    calc ‖mollifierConv X₀ n‖ * ‖(n : ℂ) ^ (-ρ)‖ *
          (Real.exp (-(n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X)))
        ≤ (n : ℝ) * 1 * (Real.exp (-(n : ℝ) / (2 * X)) * Real.exp (-(n : ℝ) / (2 * X))) := by gcongr
      _ = ((n : ℝ) * Real.exp (-(n : ℝ) / (2 * X))) * Real.exp (-(n : ℝ) / (2 * X)) := by ring
      _ ≤ (2 * X) * (Real.exp (-(U : ℝ) / (2 * X)) * r ^ k) := by gcongr
      _ = (2 * X * Real.exp (-(U : ℝ) / (2 * X))) * r ^ k := by ring
  have hgeom : HasSum (fun k : ℕ ↦ (2 * X * Real.exp (-(U : ℝ) / (2 * X))) * r ^ k)
      ((2 * X * Real.exp (-(U : ℝ) / (2 * X))) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖term (U + 1 + k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_tail hgeom.summable
  have hU_div : (Real.log T) ^ 2 / 2 ≤ (U : ℝ) / (2 * X) := by
    have hU_ge : X * (Real.log T) ^ 2 ≤ (U : ℝ) := Nat.le_ceil _
    rw [div_le_div_iff₀ two_pos (by positivity)]; nlinarith
  calc ‖∑' k : ℕ, term (U + 1 + k)‖
      ≤ ∑' k : ℕ, ‖term (U + 1 + k)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (2 * X * Real.exp (-(U : ℝ) / (2 * X))) * r ^ k :=
        hnorm_sum.tsum_le_tsum hterm_tail hgeom.summable
    _ = (2 * X * Real.exp (-(U : ℝ) / (2 * X))) / (1 - r) := by rw [hgeom.tsum_eq, ← div_eq_mul_inv]
    _ ≤ (2 * X * Real.exp (-(Real.log T) ^ 2 / 2)) / (1 / (4 * X)) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) h1mr
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [neg_div, neg_div]; linarith
    _ = 8 * X ^ (2 : ℕ) * Real.exp (-(Real.log T) ^ 2 / 2) := by field_simp [hX_pos.ne']; ring
    _ ≤ 8 * T ^ (2 : ℕ) * Real.exp (-(Real.log T) ^ 2 / 2) := by gcongr
    _ ≤ 1 / 8 := by
        have hT2 : T ^ (2 : ℕ) = Real.exp (2 * Real.log T) := by
          rw [show (2 : ℝ) * Real.log T = Real.log (T ^ (2 : ℕ)) by
                rw [Real.log_pow]; push_cast; rfl, Real.exp_log (by positivity)]
        rw [hT2, mul_assoc, ← Real.exp_add]
        have hexp_sm : Real.exp (2 * Real.log T + -(Real.log T) ^ 2 / 2) ≤ Real.exp (-64) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h64 : Real.exp (-64) ≤ 1 / 64 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 64) (by norm_num), one_div, inv_inv]
          linarith [Real.add_one_le_exp 64]
        linarith

/-- Carlson–Ingham zero-detection dichotomy at scale `X = T^((1 - σ)/(2 - σ))`. -/
theorem exists_carlson_zero_detection :
    ∃ T₀ C_II : ℝ, Real.exp 200 ≤ T₀ ∧ 0 < C_II ∧
      ∀ T σ : ℝ, T₀ ≤ T →
        (1 / 2 + 1 / Real.log T : ℝ) < σ → σ < 1 - 10 / Real.log T →
        let X : ℝ := T ^ ((1 - σ) / (2 - σ))
        let X₀ : ℕ := Nat.floor X
        let U : ℕ := Nat.ceil (X * (Real.log T) ^ 2)
        ∀ ρ : ℂ, riemannZeta ρ = 0 → σ ≤ ρ.re →
          (Real.log T) ^ 2 ≤ |ρ.im| → |ρ.im| ≤ T →
          (1 / 4 : ℝ) ≤
            ‖∑ n ∈ Finset.Ioc X₀ U,
              (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / X) : ℂ)) * (n : ℂ) ^ (-ρ)‖ ∨
          (1 / 4 : ℝ) ≤
            C_II * Real.log T * X ^ (1 / 2 - ρ.re) *
              ∫ v : ℝ,
                ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I) *
                  mollifierDirichlet X₀ ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
                Real.exp (-|v|) := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_Gamma_strip_div_norm_le
  refine ⟨max (Real.exp 200) (4 * CΓ + 1), CΓ / (2 * π), le_max_left _ _, by positivity, ?_⟩
  intro T σ hT hσ_lo hσ_hi X X₀ U ρ hζρ hρ_re him_lo _
  have hT_exp : Real.exp 200 ≤ T := (le_max_left _ _).trans hT
  have hT_CΓ : 4 * CΓ + 1 ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 200) hT_exp
  have hlogT_ge : (200 : ℝ) ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT_exp; rwa [Real.log_exp] at this
  have hlogT_pos : 0 < Real.log T := by linarith
  have hinv_log : 0 < 1 / Real.log T := div_pos zero_lt_one hlogT_pos
  have hρ_lt1 : ρ.re < 1 := by
    by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζρ
  obtain ⟨hX_pos, hX_ge16, _, hX_le_T, hX₀_ge1, _, _, hX₀_le_T, hX₀_le_U, _⟩ :=
    carlson_scale_bounds hT_exp hσ_lo hσ_hi
  set term : ℕ → ℂ := fun n ↦
    mollifierConv X₀ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / X) : ℂ)
  set res : ℂ := (X : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1
  set u₀ : ℝ := 1 / 2 - ρ.re
  set left_int : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
    ∫ v : ℝ, (X : ℂ) ^ ((u₀ : ℂ) + (v : ℂ) * I) * Complex.Gamma ((u₀ : ℂ) + (v : ℂ) * I) *
      riemannZeta (((u₀ : ℂ) + (v : ℂ) * I) + ρ) *
      mollifierDirichlet X₀ (((u₀ : ℂ) + (v : ℂ) * I) + ρ)
  have hshift := mellin_mollifier_contour_shift_general (X₀ := X₀) hX_pos hζρ (by linarith)
  have hres_bd : ‖res‖ ≤ 1 / 4 := by
    have h1ρ_ne0 : 1 - ρ ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have h1ρ_norm : (1 : ℝ) ≤ ‖1 - ρ‖ := by
      have h := Complex.abs_im_le_norm (1 - ρ)
      have him : |(1 - ρ).im| = |ρ.im| := by simp
      rw [him] at h; nlinarith
    have hG_bd : ‖Complex.Gamma (1 - ρ)‖ ≤ CΓ * Real.exp (-|ρ.im|) := by
      have h1 := hΓ (1 - ρ) (by simp; linarith) (by simp; linarith) h1ρ_ne0
      have hinv : ‖1 - ρ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1ρ_norm
      have him : |(1 - ρ).im| = |ρ.im| := by simp
      rw [him] at h1
      calc ‖Complex.Gamma (1 - ρ)‖ ≤ CΓ * ‖1 - ρ‖⁻¹ * Real.exp (-|ρ.im|) := h1
        _ ≤ CΓ * 1 * Real.exp (-|ρ.im|) := by gcongr
        _ = CΓ * Real.exp (-|ρ.im|) := by ring
    have hexp_im : Real.exp (-|ρ.im|) ≤ Real.exp (-(Real.log T) ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpow_bd : ‖(X : ℂ) ^ (1 - ρ)‖ ≤ T := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
      have hre1 : (1 - ρ).re ≤ 1 := by simp; linarith
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hre1).trans
        (by rw [Real.rpow_one]; exact hX_le_T)
    have hM1_bd : ‖mollifierDirichlet X₀ 1‖ ≤ T := by
      have h1 := norm_mollifierDirichlet_one_le hX₀_ge1
      have h3 : Real.log (X₀ : ℝ) ≤ Real.log T :=
        Real.log_le_log (Nat.cast_pos.mpr hX₀_ge1) hX₀_le_T
      have h4 : 1 + Real.log T ≤ T := by
        have := Real.add_one_le_exp (Real.log T); rw [Real.exp_log hT_pos] at this; linarith
      linarith
    have hT3_exp : T ^ (3 : ℕ) * Real.exp (-(Real.log T) ^ 2) ≤ 1 := by
      have hT3 : T ^ (3 : ℕ) = Real.exp (3 * Real.log T) := by
        rw [show (3 : ℝ) * Real.log T = Real.log (T ^ (3 : ℕ)) by
              rw [Real.log_pow]; push_cast; rfl, Real.exp_log (by positivity)]
      rw [hT3, ← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp only [res]; rw [norm_mul, norm_mul]
    calc ‖(X : ℂ) ^ (1 - ρ)‖ * ‖Complex.Gamma (1 - ρ)‖ * ‖mollifierDirichlet X₀ 1‖
        ≤ T * (CΓ * Real.exp (-(Real.log T) ^ 2)) * T := by
          gcongr; exact hG_bd.trans (mul_le_mul_of_nonneg_left hexp_im hCΓ.le)
      _ = (CΓ / T) * (T ^ (3 : ℕ) * Real.exp (-(Real.log T) ^ 2)) := by field_simp [hT_pos.ne']
      _ ≤ (1 / 4 : ℝ) * 1 := by
          refine mul_le_mul ?_ hT3_exp (by positivity) (by norm_num)
          rw [div_le_iff₀ hT_pos]; linarith
      _ = 1 / 4 := mul_one _
  have hleft_bd : ‖left_int‖ ≤ (CΓ / (2 * π)) * Real.log T * X ^ (1 / 2 - ρ.re) *
      ∫ v : ℝ,
        ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I) *
          mollifierDirichlet X₀ ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
        Real.exp (-|v|) := by
    dsimp only [left_int]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle :
        ‖∫ v : ℝ, (X : ℂ) ^ ((u₀ : ℂ) + (v : ℂ) * I) *
          Complex.Gamma ((u₀ : ℂ) + (v : ℂ) * I) *
          riemannZeta (((u₀ : ℂ) + (v : ℂ) * I) + ρ) *
          mollifierDirichlet X₀ (((u₀ : ℂ) + (v : ℂ) * I) + ρ)‖ ≤
        ∫ v : ℝ, ‖(X : ℂ) ^ ((u₀ : ℂ) + (v : ℂ) * I) *
          Complex.Gamma ((u₀ : ℂ) + (v : ℂ) * I) *
          riemannZeta (((u₀ : ℂ) + (v : ℂ) * I) + ρ) *
          mollifierDirichlet X₀ (((u₀ : ℂ) + (v : ℂ) * I) + ρ)‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    have hu₀_inv : |u₀|⁻¹ ≤ Real.log T := by
      have hu₀_ge : (Real.log T)⁻¹ ≤ |u₀| := by
        rw [abs_of_neg (by dsimp only [u₀]; linarith)]
        dsimp only [u₀]; rw [← one_div]; linarith
      exact (inv_anti₀ (inv_pos.mpr hlogT_pos) hu₀_ge).trans_eq (inv_inv _)
    have hpt : ∀ v : ℝ,
        ‖(X : ℂ) ^ ((u₀ : ℂ) + (v : ℂ) * I) * Complex.Gamma ((u₀ : ℂ) + (v : ℂ) * I) *
          riemannZeta (((u₀ : ℂ) + (v : ℂ) * I) + ρ) *
          mollifierDirichlet X₀ (((u₀ : ℂ) + (v : ℂ) * I) + ρ)‖ ≤
        (CΓ * Real.log T * X ^ (1 / 2 - ρ.re)) *
          (‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I) *
            mollifierDirichlet X₀ ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
            Real.exp (-|v|)) := by
      intro v
      set w : ℂ := (u₀ : ℂ) + (v : ℂ) * I
      have hw0 : w ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp [w, u₀] at this; linarith
      have hnorm_w : |u₀| ≤ ‖w‖ := by
        have := Complex.abs_re_le_norm w
        simp only [w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero] at this
        exact this
      have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ * Real.log T * Real.exp (-|v|) := by
        have h1 := hΓ w (by simp [w, u₀]; linarith) (by simp [w, u₀]; linarith) hw0
        have hinv : ‖w‖⁻¹ ≤ Real.log T :=
          (inv_anti₀ (abs_pos.mpr (by dsimp only [u₀]; linarith)) hnorm_w).trans hu₀_inv
        have him : |w.im| = |v| := by simp [w]
        rw [him] at h1
        calc ‖Complex.Gamma w‖ ≤ CΓ * ‖w‖⁻¹ * Real.exp (-|v|) := h1
          _ ≤ CΓ * Real.log T * Real.exp (-|v|) := by gcongr
      have hwρ_eq : w + ρ = ((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [w, u₀]; ring
      have hpow_bd : ‖(X : ℂ) ^ w‖ = X ^ (1 / 2 - ρ.re) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos]
        dsimp only [X, w, u₀]
        simp
      simp only [norm_mul, hpow_bd, hwρ_eq]
      calc X ^ (1 / 2 - ρ.re) * ‖Complex.Gamma w‖ *
            ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
              ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖
          ≤ X ^ (1 / 2 - ρ.re) * (CΓ * Real.log T * Real.exp (-|v|)) *
            ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
              ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ := by gcongr
        _ = _ := by ring
    have hint_dom : Integrable fun v : ℝ ↦
        ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I) *
          mollifierDirichlet X₀ ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
        Real.exp (-|v|) := by
      refine ((integrable_norm_riemannZeta_half_mul_exp ρ.im).const_mul
        (2 * Real.sqrt (X₀ : ℝ))).mono' ?_ (Eventually.of_forall fun v ↦ ?_)
      · refine (Continuous.mul (Continuous.norm ?_) (by fun_prop)).aestronglyMeasurable
        have hcont_z : Continuous fun v : ℝ ↦
            riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I) := by
          refine continuous_iff_continuousAt.mpr fun v ↦ ?_
          have hne : ((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I ≠ 1 := fun h ↦ by
            have := congrArg Complex.re h; simp at this
          exact (differentiableAt_riemannZeta hne).continuousAt.comp
            (f := fun v : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I)
            (by fun_prop : Continuous fun v : ℝ ↦
              ((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I).continuousAt
        refine hcont_z.mul ?_
        simp_rw [mollifierDirichlet_eq_sum]
        suffices hgen : ∀ S : Finset ℕ, (∀ m ∈ S, 1 ≤ m) →
            Continuous fun v : ℝ ↦
              ∑ m ∈ S, (μ m : ℂ) * (m : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I)) from
          hgen (Finset.Icc 1 X₀) fun m hm ↦ (Finset.mem_Icc.mp hm).1
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simpa using continuous_const
        | insert m S hmS ih =>
          intro hpos
          simp_rw [Finset.sum_insert hmS]
          refine Continuous.add (Continuous.mul continuous_const ?_)
            (ih fun k hk ↦ hpos k (Finset.mem_insert_of_mem hk))
          have hm1 : 1 ≤ m := hpos m (Finset.mem_insert_self m S)
          have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact Continuous.const_cpow (by fun_prop) (Or.inl hm0)
      · rw [Real.norm_of_nonneg (by positivity), norm_mul]
        have hM := norm_mollifierDirichlet_le_two_sqrt (X₀ := X₀)
          (s := ((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I) (by simp)
        calc ‖riemannZeta _‖ * ‖mollifierDirichlet X₀ _‖ * Real.exp (-|v|)
            ≤ ‖riemannZeta _‖ * (2 * Real.sqrt (X₀ : ℝ)) * Real.exp (-|v|) := by gcongr
          _ = 2 * Real.sqrt (X₀ : ℝ) * (‖riemannZeta _‖ * Real.exp (-|v|)) := by ring
    have hint_mono : ∫ v : ℝ,
        ‖(X : ℂ) ^ ((u₀ : ℂ) + (v : ℂ) * I) * Complex.Gamma ((u₀ : ℂ) + (v : ℂ) * I) *
          riemannZeta (((u₀ : ℂ) + (v : ℂ) * I) + ρ) *
          mollifierDirichlet X₀ (((u₀ : ℂ) + (v : ℂ) * I) + ρ)‖ ≤
        (CΓ * Real.log T * X ^ (1 / 2 - ρ.re)) *
          ∫ v : ℝ,
            ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I) *
              mollifierDirichlet X₀ ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
            Real.exp (-|v|) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hint_dom.const_mul _) (Eventually.of_forall hpt)
    calc (2 * π)⁻¹ * ‖∫ v : ℝ, _‖
        ≤ (2 * π)⁻¹ * ((CΓ * Real.log T * X ^ (1 / 2 - ρ.re)) * _) :=
          mul_le_mul_of_nonneg_left (hle.trans hint_mono) (by positivity)
      _ = _ := by ring
  have htail_hasSum : HasSum (fun k : ℕ ↦ term (U + 1 + k))
      (res + left_int - ∑ n ∈ Finset.range (U + 1), term n) :=
    ((hasSum_nat_add_iff' (U + 1)).mpr hshift).congr_fun
      (fun k ↦ by dsimp only [term]; rw [add_comm (U + 1) k])
  have htail_bd : ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ ≤ 1 / 8 := by
    rw [← htail_hasSum.tsum_eq]
    exact carlson_mellin_tail_le hT_exp hX_ge16 hX_le_T (by linarith)
  have hfin_split : ∑ n ∈ Finset.range (U + 1), term n =
      term 1 + ∑ n ∈ Finset.Ioc X₀ U, term n := by
    have hsub : Finset.Ioc X₀ U ⊆ Finset.range (U + 1) := fun n hn ↦
      Finset.mem_range.mpr (by rw [Finset.mem_Ioc] at hn; omega)
    have hU_ge1 : 1 ≤ U := Nat.le_trans hX₀_ge1 hX₀_le_U
    have h1_mem : (1 : ℕ) ∈ Finset.range (U + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hU_ge1)
    have h1_not : (1 : ℕ) ∉ Finset.Ioc X₀ U := fun h ↦ by
      rw [Finset.mem_Ioc] at h; exact Nat.not_lt_of_ge hX₀_ge1 h.1
    rw [← Finset.sum_insert h1_not]
    refine (Finset.sum_subset (Finset.insert_subset_iff.mpr ⟨h1_mem, hsub⟩) fun n hn hnot ↦ ?_).symm
    rw [Finset.mem_range] at hn; rw [Finset.mem_insert, Finset.mem_Ioc] at hnot; push Not at hnot
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [term]
    · have h2 : 2 ≤ n := by omega
      have hle : n ≤ X₀ := by by_contra hgt; have := hnot.2 (by omega); omega
      simp [term, mollifierConv_eq_zero_of_le h2 hle]
  have hterm1 : (7 / 8 : ℝ) ≤ ‖term 1‖ := by
    have h1 : term 1 = (Real.exp (-1 / X) : ℂ) := by
      dsimp only [term]; rw [mollifierConv_one (X₀ := X₀) hX₀_ge1]; simp
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2 : 1 - 1 / X ≤ Real.exp (-1 / X) := by
      rw [neg_div]; linarith [Real.add_one_le_exp (-(1 / X))]
    have h3 : 1 / X ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hX_ge16
    linarith
  set sumI : ℂ := ∑ n ∈ Finset.Ioc X₀ U,
    (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / X) : ℂ)) * (n : ℂ) ^ (-ρ)
  have hsumI_eq : ∑ n ∈ Finset.Ioc X₀ U, term n = sumI :=
    Finset.sum_congr rfl fun n _ ↦ by dsimp only [term]; ring
  have htri : ‖term 1‖ ≤ ‖res‖ + ‖left_int‖ + ‖sumI‖ +
      ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ := by
    have hid : term 1 = res + left_int - sumI -
        (res + left_int - ∑ n ∈ Finset.range (U + 1), term n) := by rw [hfin_split, hsumI_eq]; ring
    calc ‖term 1‖ = ‖res + left_int - sumI -
          (res + left_int - ∑ n ∈ Finset.range (U + 1), term n)‖ := by rw [hid]
      _ ≤ ‖res + left_int - sumI‖ +
          ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ := norm_sub_le _ _
      _ ≤ (‖res + left_int‖ + ‖sumI‖) +
          ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ (‖res‖ + ‖left_int‖ + ‖sumI‖) +
          ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ := by gcongr; exact norm_add_le _ _
  have hhalf : (1 / 2 : ℝ) ≤ ‖sumI‖ + ‖left_int‖ := by linarith
  rcases le_or_gt (1 / 4 : ℝ) ‖sumI‖ with hI | hI
  · exact Or.inl hI
  · exact Or.inr (by linarith)

end RiemannZeta
