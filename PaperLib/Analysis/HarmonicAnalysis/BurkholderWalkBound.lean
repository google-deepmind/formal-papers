/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BurkholderRegularizedHessian
public import PaperLib.Analysis.HarmonicAnalysis.RademacherWalk
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Discrete Burkholder $L^p$ Inequality for Rademacher Walks

This file proves discrete Burkholder $L^p$ ($2 \le p$) inequalities for subordinate vector-valued
Rademacher walks with zero-conditional-mean Taylor remainders, together with their integrated form
over a spatial measure space $(\alpha, \mu)$.

## Main results

* `PaperLib.HarmonicAnalysis.rademacher_burkholderPotentialReg_step_expectation_le_of`:
  single-step expectation inequality for `burkholderPotentialReg` along a Rademacher walk,
  parameterized by an explicit Taylor-step constant.
* `PaperLib.HarmonicAnalysis.rademacher_burkholderPotentialReg_step_expectation_le`:
  single-step expectation inequality for `burkholderPotentialReg` along a Rademacher walk with
  explicit constant `burkholderPotentialRegStepConst p ε`.
* `PaperLib.HarmonicAnalysis.burkholder_rademacherWalk_le_of`:
  telescoped $L^p$ Burkholder inequality for a Rademacher walk ($2 \le p$) parameterized by an
  explicit Taylor-step constant (uniform in the number of steps $N$).
* `PaperLib.HarmonicAnalysis.burkholder_rademacherWalk_le`:
  telescoped $L^p$ Burkholder inequality for a Rademacher walk ($2 \le p$) with explicit constant
  `burkholderPotentialRegStepConst p ε`.
* `PaperLib.HarmonicAnalysis.integral_burkholder_rademacherWalk_le_of`:
  telescoped $L^p$ Burkholder inequality over $(\alpha, \mu)$ for $2 \le p$ with an explicit
  Taylor-step constant (uniform in the number of steps $N$).
* `PaperLib.HarmonicAnalysis.integral_burkholder_rademacherWalk_le`:
  telescoped $L^p$ Burkholder inequality over $(\alpha, \mu)$ for $2 \le p$ with explicit constant
  `burkholderPotentialRegStepConst p ε`.

## References

* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale transforms*,
  Ann. Probab. **12** (1984), 647–702.
* R. Bañuelos and G. Wang, *Sharp inequalities for martingales with applications to the
  Beurling–Ahlfors and Riesz transforms*, Duke Math. J. **80** (1995), 575–600.

All results are verified under standard Lean axioms.
* M. A. Perelmuter, *A short note on Meyers' theorem*, arXiv:2608.07030 (2026) (source licensed
  under CC BY 4.0).
-/

noncomputable section

public section

namespace PaperLib.HarmonicAnalysis

open MeasureTheory

private lemma integral_mul_rademacherSign_eq_zero {N d k : ℕ}
    {f : RademacherSpace N d → ℝ}
    (hf : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → f ω₁ = f ω₂) (m : Fin d) :
    ∫ ω, f ω * rademacherSign k m ω ∂(rademacherMeasure N d) = 0 := by
  let a : ℕ → RademacherSpace N d → Fin d → ℝ :=
    fun j ω m' ↦ if j = k ∧ m' = m then f ω else 0
  have ha : ∀ j m' ω₁ ω₂, rademacherPrefixEq j ω₁ ω₂ → a j ω₁ m' = a j ω₂ m' := by
    intro j m' ω₁ ω₂ hω
    dsimp [a]
    split_ifs with h
    · exact hf ω₁ ω₂ (h.1 ▸ hω)
    · rfl
  have hmart := martingale_rademacher_sum (0 : ℝ) a ha
  have hint := hmart.setIntegral_eq (Nat.le_succ k) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hint
  have hSk : (fun ω ↦ (0 : ℝ) + ∑ j ∈ Finset.range k, ∑ m' : Fin d,
      rademacherSign j m' ω • a j ω m') = 0 := by
    ext ω
    simp only [Pi.zero_apply, zero_add, smul_eq_mul]
    refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun m' _ ↦ ?_
    have hjk : j ≠ k := ne_of_lt (Finset.mem_range.mp hj)
    simp [a, hjk]
  have hSk1 : (fun ω ↦ (0 : ℝ) + ∑ j ∈ Finset.range (k + 1), ∑ m' : Fin d,
      rademacherSign j m' ω • a j ω m') = fun ω ↦ f ω * rademacherSign k m ω := by
    ext ω
    rw [zero_add, Finset.sum_range_succ]
    have hprev : ∑ j ∈ Finset.range k, ∑ m' : Fin d,
        rademacherSign j m' ω • a j ω m' = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun m' _ ↦ ?_
      have hjk : j ≠ k := ne_of_lt (Finset.mem_range.mp hj)
      simp [a, hjk]
    rw [hprev, zero_add]
    simp [a, smul_eq_mul, mul_comm]
  rw [hSk1, hSk] at hint
  simpa using hint.symm

private lemma integral_inner_rademacher_sum_eq_zero {N d k : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : RademacherSpace N d → E) (c : RademacherSpace N d → Fin d → E)
    (hg : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → g ω₁ = g ω₂)
    (hc : ∀ m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → c ω₁ m = c ω₂ m) :
    ∫ ω, inner ℝ (g ω) (∑ m : Fin d, rademacherSign k m ω • c ω m)
      ∂(rademacherMeasure N d) = 0 := by
  have hrew : (fun ω ↦ inner ℝ (g ω) (∑ m : Fin d, rademacherSign k m ω • c ω m)) =
      fun ω ↦ ∑ m : Fin d, inner ℝ (g ω) (c ω m) * rademacherSign k m ω := by
    ext ω
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_right, mul_comm]
  rw [hrew, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  exact integral_mul_rademacherSign_eq_zero
    (fun ω₁ ω₂ hω ↦ by rw [hg ω₁ ω₂ hω, hc m ω₁ ω₂ hω]) m

private lemma integral_mul_norm_rademacher_sum_sq {N d k : ℕ} (hk : k < N)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : RademacherSpace N d → ℝ) (c : RademacherSpace N d → Fin d → E)
    (hw : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → w ω₁ = w ω₂)
    (hc : ∀ m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → c ω₁ m = c ω₂ m) :
    ∫ ω, w ω * ‖∑ m : Fin d, rademacherSign k m ω • c ω m‖ ^ 2
        ∂(rademacherMeasure N d) =
      ∫ ω, w ω * ∑ m : Fin d, ‖c ω m‖ ^ 2 ∂(rademacherMeasure N d) := by
  have hL : (fun ω ↦ w ω * ‖∑ m : Fin d, rademacherSign k m ω • c ω m‖ ^ 2) =
      fun ω ↦ ∑ m₁ : Fin d, ∑ m₂ : Fin d,
        (w ω * inner ℝ (c ω m₁) (c ω m₂)) * rademacherSign k m₁ ω *
          ((1 : ℝ) * rademacherSign k m₂ ω) := by
    ext ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    ring
  have hR : (fun ω ↦ w ω * ∑ m : Fin d, ‖c ω m‖ ^ 2) =
      fun ω ↦ ∑ m : Fin d, w ω * inner ℝ (c ω m) (c ω m) := by
    ext ω
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [real_inner_self_eq_norm_sq]
  rw [hL, hR]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hdiag : ∀ m₂ : Fin d,
      ∫ ω, (w ω * inner ℝ (c ω m₁) (c ω m₂)) * rademacherSign k m₁ ω *
          ((1 : ℝ) * rademacherSign k m₂ ω) ∂(rademacherMeasure N d) =
        if m₁ = m₂ then ∫ ω, w ω * inner ℝ (c ω m₁) (c ω m₂) ∂(rademacherMeasure N d)
        else 0 := by
    intro m₂
    have horth := rademacher_sign_orthogonal_expectation (N := N) (d := d)
      (j := k) (k := k) (m₁ := m₁) (m₂ := m₂)
      (a := fun ω ↦ w ω * inner ℝ (c ω m₁) (c ω m₂))
      (b := fun _ ↦ (1 : ℝ))
      (fun ω₁ ω₂ hω ↦ by rw [hw ω₁ ω₂ hω, hc m₁ ω₁ ω₂ hω, hc m₂ ω₁ ω₂ hω])
      (fun _ _ _ ↦ rfl)
    simp only [mul_one, true_and, hk, and_true] at horth
    exact horth
  simp_rw [hdiag]
  simp

/-- Single-step expectation inequality for `burkholderPotentialReg` along a Rademacher walk,
parameterized by an explicit Taylor-step constant `C`. -/
theorem rademacher_burkholderPotentialReg_step_expectation_le_of
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N d : ℕ} {p ε C : ℝ} (hp : 2 ≤ p)
    (hstep : ∀ x y h k : E,
      burkholderPotentialReg p ε (x + h) (y + k) ≤
        burkholderPotentialReg p ε x y +
          inner ℝ (burkholderGradRegX p ε x y) h +
          inner ℝ (burkholderGradRegY p ε x y) k +
          1 / 2 * burkholderAlpha p * p * (p - 1) *
            (regNorm ε x + regNorm ε y) ^ (p - 2) * (‖k‖ ^ 2 - ‖h‖ ^ 2) +
          C * (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ max (p - 3) 0 * (‖h‖ + ‖k‖) ^ 3)
    (M N_proc : ℕ → RademacherSpace N d → E)
    (a b : ℕ → RademacherSpace N d → Fin d → E)
    (rem : ℕ → RademacherSpace N d → E)
    (hM_step : ∀ k < N, ∀ ω,
      M (k + 1) ω = M k ω + (∑ m : Fin d, rademacherSign k m ω • a k ω m) + rem k ω)
    (hN_step : ∀ k < N, ∀ ω,
      N_proc (k + 1) ω = N_proc k ω + ∑ m : Fin d, rademacherSign k m ω • b k ω m)
    (hM_prefix : ∀ k < N, ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → M k ω₁ = M k ω₂)
    (hN_prefix : ∀ k < N, ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → N_proc k ω₁ = N_proc k ω₂)
    (ha_prefix : ∀ k < N, ∀ m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → a k ω₁ m = a k ω₂ m)
    (hb_prefix : ∀ k < N, ∀ m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → b k ω₁ m = b k ω₂ m)
    (hrem_orth : ∀ (k : ℕ) (_ : k < N) (g : RademacherSpace N d → E),
      (∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → g ω₁ = g ω₂) →
      ∫ ω, inner ℝ (g ω) (rem k ω) ∂(rademacherMeasure N d) = 0)
    (hsub : ∀ k < N, ∀ ω,
      ∑ m : Fin d, ‖b k ω m‖ ^ 2 ≤ ∑ m : Fin d, ‖a k ω m‖ ^ 2)
    {k : ℕ} (hk : k < N) :
    ∫ ω, burkholderPotentialReg p ε (M (k + 1) ω) (N_proc (k + 1) ω)
        ∂(rademacherMeasure N d) ≤
      ∫ ω, burkholderPotentialReg p ε (M k ω) (N_proc k ω) ∂(rademacherMeasure N d) +
        (1 / 2) * burkholderAlpha p * p * (p - 1) *
          ∫ ω, (regNorm ε (M k ω) + regNorm ε (N_proc k ω)) ^ (p - 2) *
            (2 * ‖∑ m : Fin d, rademacherSign k m ω • a k ω m‖ * ‖rem k ω‖ +
              ‖rem k ω‖ ^ 2) ∂(rademacherMeasure N d) +
        C * ∫ ω, (1 + ‖M k ω‖ + ‖N_proc k ω‖ +
            ‖M (k + 1) ω - M k ω‖ + ‖N_proc (k + 1) ω - N_proc k ω‖) ^
              max (p - 3) 0 *
            (‖M (k + 1) ω - M k ω‖ + ‖N_proc (k + 1) ω - N_proc k ω‖) ^ 3
            ∂(rademacherMeasure N d) := by
  let ν := rademacherMeasure N d
  let linM : RademacherSpace N d → E :=
    fun ω ↦ ∑ m : Fin d, rademacherSign k m ω • a k ω m
  let ΔM : RademacherSpace N d → E := fun ω ↦ M (k + 1) ω - M k ω
  let ΔN : RademacherSpace N d → E := fun ω ↦ N_proc (k + 1) ω - N_proc k ω
  let c₀ : ℝ := (1 / 2) * burkholderAlpha p * p * (p - 1)
  let w : RademacherSpace N d → ℝ :=
    fun ω ↦ (regNorm ε (M k ω) + regNorm ε (N_proc k ω)) ^ (p - 2)
  have hc₀_nonneg : 0 ≤ c₀ := by
    have hα : 0 ≤ burkholderAlpha p := burkholderAlpha_nonneg (p := p) (by linarith)
    have hp1 : 0 ≤ p - 1 := by linarith
    dsimp [c₀]
    positivity
  have hw_nonneg : ∀ ω, 0 ≤ w ω := fun ω ↦
    Real.rpow_nonneg (add_nonneg (regNorm_nonneg ε _) (regNorm_nonneg ε _)) _
  have hw_prefix : ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → w ω₁ = w ω₂ := fun ω₁ ω₂ hω ↦ by
    dsimp [w]
    rw [hM_prefix k hk ω₁ ω₂ hω, hN_prefix k hk ω₁ ω₂ hω]
  have hΔM_eq : ∀ ω, ΔM ω = linM ω + rem k ω := fun ω ↦ by
    dsimp [ΔM, linM]
    rw [hM_step k hk ω]
    abel
  have hΔN_eq : ∀ ω, ΔN ω = ∑ m : Fin d, rademacherSign k m ω • b k ω m := fun ω ↦ by
    dsimp [ΔN]
    rw [hN_step k hk ω]
    abel
  have hpt : ∀ ω,
      burkholderPotentialReg p ε (M (k + 1) ω) (N_proc (k + 1) ω) ≤
        burkholderPotentialReg p ε (M k ω) (N_proc k ω) +
          inner ℝ (burkholderGradRegX p ε (M k ω) (N_proc k ω)) (linM ω) +
          inner ℝ (burkholderGradRegX p ε (M k ω) (N_proc k ω)) (rem k ω) +
          inner ℝ (burkholderGradRegY p ε (M k ω) (N_proc k ω)) (ΔN ω) +
          c₀ * (w ω * ‖ΔN ω‖ ^ 2 - w ω * ‖linM ω‖ ^ 2) +
          c₀ * (w ω * (2 * ‖linM ω‖ * ‖rem k ω‖ + ‖rem k ω‖ ^ 2)) +
          C * ((1 + ‖M k ω‖ + ‖N_proc k ω‖ + ‖ΔM ω‖ + ‖ΔN ω‖) ^ max (p - 3) 0 *
            (‖ΔM ω‖ + ‖ΔN ω‖) ^ 3) := by
    intro ω
    have hs := hstep (M k ω) (N_proc k ω) (ΔM ω) (ΔN ω)
    have hMadd : M k ω + ΔM ω = M (k + 1) ω := by dsimp [ΔM]; abel
    have hNadd : N_proc k ω + ΔN ω = N_proc (k + 1) ω := by dsimp [ΔN]; abel
    rw [hMadd, hNadd] at hs
    have hlinX :
        inner ℝ (burkholderGradRegX p ε (M k ω) (N_proc k ω)) (ΔM ω) =
          inner ℝ (burkholderGradRegX p ε (M k ω) (N_proc k ω)) (linM ω) +
          inner ℝ (burkholderGradRegX p ε (M k ω) (N_proc k ω)) (rem k ω) := by
      rw [hΔM_eq ω, inner_add_right]
    have hquad_norm :
        ‖ΔN ω‖ ^ 2 - ‖ΔM ω‖ ^ 2 ≤
          (‖ΔN ω‖ ^ 2 - ‖linM ω‖ ^ 2) + (2 * ‖linM ω‖ * ‖rem k ω‖ + ‖rem k ω‖ ^ 2) := by
      rw [hΔM_eq ω, norm_add_sq_real]
      have hcs : -inner ℝ (linM ω) (rem k ω) ≤ ‖linM ω‖ * ‖rem k ω‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hr2 : 0 ≤ ‖rem k ω‖ ^ 2 := sq_nonneg _
      linarith
    have hquad_mul :
        c₀ * w ω * (‖ΔN ω‖ ^ 2 - ‖ΔM ω‖ ^ 2) ≤
          c₀ * (w ω * ‖ΔN ω‖ ^ 2 - w ω * ‖linM ω‖ ^ 2) +
            c₀ * (w ω * (2 * ‖linM ω‖ * ‖rem k ω‖ + ‖rem k ω‖ ^ 2)) := by
      have hcw : 0 ≤ c₀ * w ω := mul_nonneg hc₀_nonneg (hw_nonneg ω)
      nlinarith [mul_le_mul_of_nonneg_left hquad_norm hcw]
    calc
      burkholderPotentialReg p ε (M (k + 1) ω) (N_proc (k + 1) ω)
          ≤ burkholderPotentialReg p ε (M k ω) (N_proc k ω) +
              inner ℝ (burkholderGradRegX p ε (M k ω) (N_proc k ω)) (ΔM ω) +
              inner ℝ (burkholderGradRegY p ε (M k ω) (N_proc k ω)) (ΔN ω) +
              c₀ * w ω * (‖ΔN ω‖ ^ 2 - ‖ΔM ω‖ ^ 2) +
              C * (1 + ‖M k ω‖ + ‖N_proc k ω‖ + ‖ΔM ω‖ + ‖ΔN ω‖) ^ max (p - 3) 0 *
                (‖ΔM ω‖ + ‖ΔN ω‖) ^ 3 := by
            simpa [c₀, w, mul_assoc] using hs
      _ ≤ _ := by
            rw [hlinX]
            linarith [hquad_mul]
  have hint_mono := integral_mono (Integrable.of_finite (μ := ν))
    (Integrable.of_finite (μ := ν)) hpt
  have h1 : ∫ ω, inner ℝ (burkholderGradRegX p ε (M k ω) (N_proc k ω)) (linM ω) ∂ν = 0 :=
    integral_inner_rademacher_sum_eq_zero
      (fun ω ↦ burkholderGradRegX p ε (M k ω) (N_proc k ω))
      (fun ω m ↦ a k ω m)
      (fun ω₁ ω₂ hω ↦ by rw [hM_prefix k hk ω₁ ω₂ hω, hN_prefix k hk ω₁ ω₂ hω])
      (fun m ω₁ ω₂ hω ↦ ha_prefix k hk m ω₁ ω₂ hω)
  have h2 : ∫ ω, inner ℝ (burkholderGradRegX p ε (M k ω) (N_proc k ω)) (rem k ω) ∂ν = 0 :=
    hrem_orth k hk (fun ω ↦ burkholderGradRegX p ε (M k ω) (N_proc k ω))
      (fun ω₁ ω₂ hω ↦ by rw [hM_prefix k hk ω₁ ω₂ hω, hN_prefix k hk ω₁ ω₂ hω])
  have h3 : ∫ ω, inner ℝ (burkholderGradRegY p ε (M k ω) (N_proc k ω)) (ΔN ω) ∂ν = 0 := by
    have hΔN_fun : ΔN = fun ω ↦ ∑ m : Fin d, rademacherSign k m ω • b k ω m :=
      funext hΔN_eq
    rw [hΔN_fun]
    exact integral_inner_rademacher_sum_eq_zero
      (fun ω ↦ burkholderGradRegY p ε (M k ω) (N_proc k ω))
      (fun ω m ↦ b k ω m)
      (fun ω₁ ω₂ hω ↦ by rw [hM_prefix k hk ω₁ ω₂ hω, hN_prefix k hk ω₁ ω₂ hω])
      (fun m ω₁ ω₂ hω ↦ hb_prefix k hk m ω₁ ω₂ hω)
  have h4 : ∫ ω, (w ω * ‖ΔN ω‖ ^ 2 - w ω * ‖linM ω‖ ^ 2) ∂ν ≤ 0 := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite]
    have hΔN_fun : ΔN = fun ω ↦ ∑ m : Fin d, rademacherSign k m ω • b k ω m :=
      funext hΔN_eq
    rw [hΔN_fun]
    have hN_sq := integral_mul_norm_rademacher_sum_sq hk w (fun ω m ↦ b k ω m)
      hw_prefix (fun m ω₁ ω₂ hω ↦ hb_prefix k hk m ω₁ ω₂ hω)
    have hM_sq := integral_mul_norm_rademacher_sum_sq hk w (fun ω m ↦ a k ω m)
      hw_prefix (fun m ω₁ ω₂ hω ↦ ha_prefix k hk m ω₁ ω₂ hω)
    rw [hN_sq, hM_sq, ← integral_sub Integrable.of_finite Integrable.of_finite]
    refine integral_nonpos_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hdiff : ∑ m : Fin d, ‖b k ω m‖ ^ 2 - ∑ m : Fin d, ‖a k ω m‖ ^ 2 ≤ 0 :=
      sub_nonpos.mpr (hsub k hk ω)
    dsimp only
    rw [← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (hw_nonneg ω) hdiff
  calc
    ∫ ω, burkholderPotentialReg p ε (M (k + 1) ω) (N_proc (k + 1) ω) ∂ν
        ≤ ∫ ω, (burkholderPotentialReg p ε (M k ω) (N_proc k ω) +
            inner ℝ (burkholderGradRegX p ε (M k ω) (N_proc k ω)) (linM ω) +
            inner ℝ (burkholderGradRegX p ε (M k ω) (N_proc k ω)) (rem k ω) +
            inner ℝ (burkholderGradRegY p ε (M k ω) (N_proc k ω)) (ΔN ω) +
            c₀ * (w ω * ‖ΔN ω‖ ^ 2 - w ω * ‖linM ω‖ ^ 2) +
            c₀ * (w ω * (2 * ‖linM ω‖ * ‖rem k ω‖ + ‖rem k ω‖ ^ 2)) +
            C * ((1 + ‖M k ω‖ + ‖N_proc k ω‖ + ‖ΔM ω‖ + ‖ΔN ω‖) ^ max (p - 3) 0 *
              (‖ΔM ω‖ + ‖ΔN ω‖) ^ 3)) ∂ν := hint_mono
    _ = ∫ ω, burkholderPotentialReg p ε (M k ω) (N_proc k ω) ∂ν +
          ∫ ω, inner ℝ (burkholderGradRegX p ε (M k ω) (N_proc k ω)) (linM ω) ∂ν +
          ∫ ω, inner ℝ (burkholderGradRegX p ε (M k ω) (N_proc k ω)) (rem k ω) ∂ν +
          ∫ ω, inner ℝ (burkholderGradRegY p ε (M k ω) (N_proc k ω)) (ΔN ω) ∂ν +
          c₀ * ∫ ω, (w ω * ‖ΔN ω‖ ^ 2 - w ω * ‖linM ω‖ ^ 2) ∂ν +
          c₀ * ∫ ω, w ω * (2 * ‖linM ω‖ * ‖rem k ω‖ + ‖rem k ω‖ ^ 2) ∂ν +
          C * ∫ ω, (1 + ‖M k ω‖ + ‖N_proc k ω‖ + ‖ΔM ω‖ + ‖ΔN ω‖) ^ max (p - 3) 0 *
            (‖ΔM ω‖ + ‖ΔN ω‖) ^ 3 ∂ν := by
          repeat' rw [integral_add Integrable.of_finite Integrable.of_finite]
          simp_rw [integral_const_mul]
    _ ≤ ∫ ω, burkholderPotentialReg p ε (M k ω) (N_proc k ω) ∂ν +
          c₀ * ∫ ω, w ω * (2 * ‖linM ω‖ * ‖rem k ω‖ + ‖rem k ω‖ ^ 2) ∂ν +
          C * ∫ ω, (1 + ‖M k ω‖ + ‖N_proc k ω‖ + ‖ΔM ω‖ + ‖ΔN ω‖) ^ max (p - 3) 0 *
            (‖ΔM ω‖ + ‖ΔN ω‖) ^ 3 ∂ν := by
          rw [h1, h2, h3]
          linarith [mul_nonpos_of_nonneg_of_nonpos hc₀_nonneg h4]

/-- Single-step expectation inequality for `burkholderPotentialReg` along a Rademacher walk with
explicit Taylor-step constant `burkholderPotentialRegStepConst p ε`. -/
theorem rademacher_burkholderPotentialReg_step_expectation_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N d : ℕ} {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (M N_proc : ℕ → RademacherSpace N d → E)
    (a b : ℕ → RademacherSpace N d → Fin d → E)
    (rem : ℕ → RademacherSpace N d → E)
    (hM_step : ∀ k < N, ∀ ω,
      M (k + 1) ω = M k ω + (∑ m : Fin d, rademacherSign k m ω • a k ω m) + rem k ω)
    (hN_step : ∀ k < N, ∀ ω,
      N_proc (k + 1) ω = N_proc k ω + ∑ m : Fin d, rademacherSign k m ω • b k ω m)
    (hM_prefix : ∀ k < N, ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → M k ω₁ = M k ω₂)
    (hN_prefix : ∀ k < N, ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → N_proc k ω₁ = N_proc k ω₂)
    (ha_prefix : ∀ k < N, ∀ m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → a k ω₁ m = a k ω₂ m)
    (hb_prefix : ∀ k < N, ∀ m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → b k ω₁ m = b k ω₂ m)
    (hrem_orth : ∀ (k : ℕ) (_ : k < N) (g : RademacherSpace N d → E),
      (∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → g ω₁ = g ω₂) →
      ∫ ω, inner ℝ (g ω) (rem k ω) ∂(rademacherMeasure N d) = 0)
    (hsub : ∀ k < N, ∀ ω,
      ∑ m : Fin d, ‖b k ω m‖ ^ 2 ≤ ∑ m : Fin d, ‖a k ω m‖ ^ 2)
    {k : ℕ} (hk : k < N) :
    ∫ ω, burkholderPotentialReg p ε (M (k + 1) ω) (N_proc (k + 1) ω)
        ∂(rademacherMeasure N d) ≤
      ∫ ω, burkholderPotentialReg p ε (M k ω) (N_proc k ω) ∂(rademacherMeasure N d) +
        (1 / 2) * burkholderAlpha p * p * (p - 1) *
          ∫ ω, (regNorm ε (M k ω) + regNorm ε (N_proc k ω)) ^ (p - 2) *
            (2 * ‖∑ m : Fin d, rademacherSign k m ω • a k ω m‖ * ‖rem k ω‖ +
              ‖rem k ω‖ ^ 2) ∂(rademacherMeasure N d) +
        burkholderPotentialRegStepConst p ε *
          ∫ ω, (1 + ‖M k ω‖ + ‖N_proc k ω‖ +
              ‖M (k + 1) ω - M k ω‖ + ‖N_proc (k + 1) ω - N_proc k ω‖) ^
                max (p - 3) 0 *
            (‖M (k + 1) ω - M k ω‖ + ‖N_proc (k + 1) ω - N_proc k ω‖) ^ 3
            ∂(rademacherMeasure N d) :=
  rademacher_burkholderPotentialReg_step_expectation_le_of hp
    (burkholderPotentialReg_step_le_const hp hε) M N_proc a b rem
    hM_step hN_step hM_prefix hN_prefix ha_prefix hb_prefix hrem_orth hsub hk

/-- Telescoped discrete Burkholder $L^p$ inequality for a subordinate Rademacher walk for
$2 \le p$, parameterized by an explicit Taylor-step constant `C`. -/
theorem burkholder_rademacherWalk_le_of
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N d : ℕ} {p ε C : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hstep : ∀ x y h k : E,
      burkholderPotentialReg p ε (x + h) (y + k) ≤
        burkholderPotentialReg p ε x y +
          inner ℝ (burkholderGradRegX p ε x y) h +
          inner ℝ (burkholderGradRegY p ε x y) k +
          1 / 2 * burkholderAlpha p * p * (p - 1) *
            (regNorm ε x + regNorm ε y) ^ (p - 2) * (‖k‖ ^ 2 - ‖h‖ ^ 2) +
          C * (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ max (p - 3) 0 * (‖h‖ + ‖k‖) ^ 3)
    (M N_proc : ℕ → RademacherSpace N d → E)
    (a b : ℕ → RademacherSpace N d → Fin d → E)
    (rem : ℕ → RademacherSpace N d → E)
    (hN_zero : ∀ ω, N_proc 0 ω = 0)
    (hM_step : ∀ k < N, ∀ ω,
      M (k + 1) ω = M k ω + (∑ m : Fin d, rademacherSign k m ω • a k ω m) + rem k ω)
    (hN_step : ∀ k < N, ∀ ω,
      N_proc (k + 1) ω = N_proc k ω + ∑ m : Fin d, rademacherSign k m ω • b k ω m)
    (hM_prefix : ∀ k < N, ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → M k ω₁ = M k ω₂)
    (hN_prefix : ∀ k < N, ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → N_proc k ω₁ = N_proc k ω₂)
    (ha_prefix : ∀ k < N, ∀ m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → a k ω₁ m = a k ω₂ m)
    (hb_prefix : ∀ k < N, ∀ m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → b k ω₁ m = b k ω₂ m)
    (hrem_orth : ∀ (k : ℕ) (_ : k < N) (g : RademacherSpace N d → E),
      (∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → g ω₁ = g ω₂) →
      ∫ ω, inner ℝ (g ω) (rem k ω) ∂(rademacherMeasure N d) = 0)
    (hsub : ∀ k < N, ∀ ω,
      ∑ m : Fin d, ‖b k ω m‖ ^ 2 ≤ ∑ m : Fin d, ‖a k ω m‖ ^ 2) :
    ∫ ω, ‖N_proc N ω‖ ^ p ∂(rademacherMeasure N d) ≤
      (p - 1) ^ p * ∫ ω, (‖M N ω‖ + ε) ^ p ∂(rademacherMeasure N d) +
        burkholderAlpha p * ε * ∫ ω, (‖M 0 ω‖ + 2 * ε) ^ (p - 1) ∂(rademacherMeasure N d) +
        ∑ k ∈ Finset.range N,
          ((1 / 2) * burkholderAlpha p * p * (p - 1) *
              ∫ ω, (‖M k ω‖ + ‖N_proc k ω‖ + 2 * ε) ^ (p - 2) *
                (2 * ‖∑ m : Fin d, rademacherSign k m ω • a k ω m‖ * ‖rem k ω‖ +
                  ‖rem k ω‖ ^ 2) ∂(rademacherMeasure N d) +
            C * ∫ ω, (1 + ‖M k ω‖ + ‖N_proc k ω‖ +
                ‖M (k + 1) ω - M k ω‖ + ‖N_proc (k + 1) ω - N_proc k ω‖) ^
                  max (p - 3) 0 *
                (‖M (k + 1) ω - M k ω‖ + ‖N_proc (k + 1) ω - N_proc k ω‖) ^ 3
                ∂(rademacherMeasure N d)) := by
  let ν := rademacherMeasure N d
  let V : ℕ → ℝ := fun k ↦ ∫ ω, burkholderPotentialReg p ε (M k ω) (N_proc k ω) ∂ν
  let E_step : ℕ → ℝ := fun k ↦
    (1 / 2) * burkholderAlpha p * p * (p - 1) *
        ∫ ω, (‖M k ω‖ + ‖N_proc k ω‖ + 2 * ε) ^ (p - 2) *
          (2 * ‖∑ m : Fin d, rademacherSign k m ω • a k ω m‖ * ‖rem k ω‖ +
            ‖rem k ω‖ ^ 2) ∂ν +
      C * ∫ ω, (1 + ‖M k ω‖ + ‖N_proc k ω‖ +
          ‖M (k + 1) ω - M k ω‖ + ‖N_proc (k + 1) ω - N_proc k ω‖) ^
            max (p - 3) 0 *
          (‖M (k + 1) ω - M k ω‖ + ‖N_proc (k + 1) ω - N_proc k ω‖) ^ 3 ∂ν
  have hstep_k : ∀ k ∈ Finset.range N, V (k + 1) - V k ≤ E_step k := by
    intro k hk_mem
    have hk : k < N := Finset.mem_range.mp hk_mem
    have hs := rademacher_burkholderPotentialReg_step_expectation_le_of hp hstep
      M N_proc a b rem hM_step hN_step hM_prefix hN_prefix ha_prefix hb_prefix hrem_orth hsub hk
    have hc₀ : 0 ≤ (1 / 2) * burkholderAlpha p * p * (p - 1) := by
      have hα := burkholderAlpha_nonneg (p := p) (by linarith)
      have hp1 : 0 ≤ p - 1 := by linarith
      positivity
    have hreg_mono :
        ∫ ω, (regNorm ε (M k ω) + regNorm ε (N_proc k ω)) ^ (p - 2) *
            (2 * ‖∑ m : Fin d, rademacherSign k m ω • a k ω m‖ * ‖rem k ω‖ +
              ‖rem k ω‖ ^ 2) ∂ν ≤
          ∫ ω, (‖M k ω‖ + ‖N_proc k ω‖ + 2 * ε) ^ (p - 2) *
            (2 * ‖∑ m : Fin d, rademacherSign k m ω • a k ω m‖ * ‖rem k ω‖ +
              ‖rem k ω‖ ^ 2) ∂ν := by
      refine integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine Real.rpow_le_rpow (add_nonneg (regNorm_nonneg ε _) (regNorm_nonneg ε _)) ?_
        (sub_nonneg.mpr hp)
      have h1 := regNorm_le_norm_add hε.le (M k ω)
      have h2 := regNorm_le_norm_add hε.le (N_proc k ω)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hreg_mono hc₀
    change V (k + 1) ≤ V k +
      (1 / 2) * burkholderAlpha p * p * (p - 1) *
        ∫ ω, (regNorm ε (M k ω) + regNorm ε (N_proc k ω)) ^ (p - 2) *
          (2 * ‖∑ m : Fin d, rademacherSign k m ω • a k ω m‖ * ‖rem k ω‖ +
            ‖rem k ω‖ ^ 2) ∂ν +
      C * ∫ ω, (1 + ‖M k ω‖ + ‖N_proc k ω‖ +
          ‖M (k + 1) ω - M k ω‖ + ‖N_proc (k + 1) ω - N_proc k ω‖) ^
            max (p - 3) 0 *
          (‖M (k + 1) ω - M k ω‖ + ‖N_proc (k + 1) ω - N_proc k ω‖) ^ 3 ∂ν at hs
    dsimp [E_step]
    linarith
  have htelescope : V N - V 0 ≤ ∑ k ∈ Finset.range N, E_step k := by
    calc
      V N - V 0 = ∑ k ∈ Finset.range N, (V (k + 1) - V k) :=
        (Finset.sum_range_sub V N).symm
      _ ≤ ∑ k ∈ Finset.range N, E_step k := Finset.sum_le_sum hstep_k
  have hVN_lower :
      ∫ ω, ‖N_proc N ω‖ ^ p ∂ν - (p - 1) ^ p * ∫ ω, (‖M N ω‖ + ε) ^ p ∂ν ≤ V N := by
    rw [← integral_const_mul, ← integral_sub Integrable.of_finite Integrable.of_finite]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_
    exact rpow_sub_le_burkholderPotentialReg hp hε (M N ω) (N_proc N ω)
  have hV0_upper :
      V 0 ≤ burkholderAlpha p * ε * ∫ ω, (‖M 0 ω‖ + 2 * ε) ^ (p - 1) ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_
    calc
      burkholderPotentialReg p ε (M 0 ω) (N_proc 0 ω)
          = burkholderPotentialReg p ε (M 0 ω) 0 := by rw [hN_zero ω]
      _ ≤ burkholderAlpha p * ε * (regNorm ε (M 0 ω) + ε) ^ (p - 1) :=
          burkholderPotentialReg_zero_right hp hε (M 0 ω)
      _ ≤ burkholderAlpha p * ε * (‖M 0 ω‖ + 2 * ε) ^ (p - 1) := by
          have hα := burkholderAlpha_nonneg (p := p) (by linarith)
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hα hε.le)
          refine Real.rpow_le_rpow (add_nonneg (regNorm_nonneg ε _) hε.le) ?_ (by linarith)
          linarith [regNorm_le_norm_add hε.le (M 0 ω)]
  linarith

/-- Telescoped discrete Burkholder $L^p$ inequality for a subordinate Rademacher walk for
$2 \le p$ with explicit Taylor-step constant `burkholderPotentialRegStepConst p ε`. -/
theorem burkholder_rademacherWalk_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N d : ℕ} {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (M N_proc : ℕ → RademacherSpace N d → E)
    (a b : ℕ → RademacherSpace N d → Fin d → E)
    (rem : ℕ → RademacherSpace N d → E)
    (hN_zero : ∀ ω, N_proc 0 ω = 0)
    (hM_step : ∀ k < N, ∀ ω,
      M (k + 1) ω = M k ω + (∑ m : Fin d, rademacherSign k m ω • a k ω m) + rem k ω)
    (hN_step : ∀ k < N, ∀ ω,
      N_proc (k + 1) ω = N_proc k ω + ∑ m : Fin d, rademacherSign k m ω • b k ω m)
    (hM_prefix : ∀ k < N, ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → M k ω₁ = M k ω₂)
    (hN_prefix : ∀ k < N, ∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → N_proc k ω₁ = N_proc k ω₂)
    (ha_prefix : ∀ k < N, ∀ m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → a k ω₁ m = a k ω₂ m)
    (hb_prefix : ∀ k < N, ∀ m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → b k ω₁ m = b k ω₂ m)
    (hrem_orth : ∀ (k : ℕ) (_ : k < N) (g : RademacherSpace N d → E),
      (∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → g ω₁ = g ω₂) →
      ∫ ω, inner ℝ (g ω) (rem k ω) ∂(rademacherMeasure N d) = 0)
    (hsub : ∀ k < N, ∀ ω,
      ∑ m : Fin d, ‖b k ω m‖ ^ 2 ≤ ∑ m : Fin d, ‖a k ω m‖ ^ 2) :
    ∫ ω, ‖N_proc N ω‖ ^ p ∂(rademacherMeasure N d) ≤
      (p - 1) ^ p * ∫ ω, (‖M N ω‖ + ε) ^ p ∂(rademacherMeasure N d) +
        burkholderAlpha p * ε * ∫ ω, (‖M 0 ω‖ + 2 * ε) ^ (p - 1) ∂(rademacherMeasure N d) +
        ∑ k ∈ Finset.range N,
          ((1 / 2) * burkholderAlpha p * p * (p - 1) *
              ∫ ω, (‖M k ω‖ + ‖N_proc k ω‖ + 2 * ε) ^ (p - 2) *
                (2 * ‖∑ m : Fin d, rademacherSign k m ω • a k ω m‖ * ‖rem k ω‖ +
                  ‖rem k ω‖ ^ 2) ∂(rademacherMeasure N d) +
            burkholderPotentialRegStepConst p ε *
              ∫ ω, (1 + ‖M k ω‖ + ‖N_proc k ω‖ +
                  ‖M (k + 1) ω - M k ω‖ + ‖N_proc (k + 1) ω - N_proc k ω‖) ^
                    max (p - 3) 0 *
                (‖M (k + 1) ω - M k ω‖ + ‖N_proc (k + 1) ω - N_proc k ω‖) ^ 3
                ∂(rademacherMeasure N d)) :=
  burkholder_rademacherWalk_le_of hp hε (burkholderPotentialReg_step_le_const hp hε)
    M N_proc a b rem hN_zero hM_step hN_step hM_prefix hN_prefix ha_prefix hb_prefix
    hrem_orth hsub

/-- Telescoped discrete Burkholder $L^p$ inequality over a spatial measure space $(\alpha, \mu)$
for $2 \le p$, parameterized by an explicit Taylor-step constant `C`. -/
theorem integral_burkholder_rademacherWalk_le_of
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N d : ℕ} {p ε C : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hstep : ∀ x y h k : E,
      burkholderPotentialReg p ε (x + h) (y + k) ≤
        burkholderPotentialReg p ε x y +
          inner ℝ (burkholderGradRegX p ε x y) h +
          inner ℝ (burkholderGradRegY p ε x y) k +
          1 / 2 * burkholderAlpha p * p * (p - 1) *
            (regNorm ε x + regNorm ε y) ^ (p - 2) * (‖k‖ ^ 2 - ‖h‖ ^ 2) +
          C * (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ max (p - 3) 0 * (‖h‖ + ‖k‖) ^ 3)
    (M N_proc : ℕ → α → RademacherSpace N d → E)
    (a b : ℕ → α → RademacherSpace N d → Fin d → E)
    (rem : ℕ → α → RademacherSpace N d → E)
    (hN_zero : ∀ x ω, N_proc 0 x ω = 0)
    (hM_step : ∀ k < N, ∀ x ω,
      M (k + 1) x ω = M k x ω + (∑ m : Fin d, rademacherSign k m ω • a k x ω m) + rem k x ω)
    (hN_step : ∀ k < N, ∀ x ω,
      N_proc (k + 1) x ω = N_proc k x ω + ∑ m : Fin d, rademacherSign k m ω • b k x ω m)
    (hM_prefix : ∀ k < N, ∀ x ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → M k x ω₁ = M k x ω₂)
    (hN_prefix : ∀ k < N, ∀ x ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → N_proc k x ω₁ = N_proc k x ω₂)
    (ha_prefix : ∀ k < N, ∀ x m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → a k x ω₁ m = a k x ω₂ m)
    (hb_prefix : ∀ k < N, ∀ x m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → b k x ω₁ m = b k x ω₂ m)
    (hrem_orth : ∀ (k : ℕ) (_ : k < N) (x : α) (g : RademacherSpace N d → E),
      (∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → g ω₁ = g ω₂) →
      ∫ ω, inner ℝ (g ω) (rem k x ω) ∂(rademacherMeasure N d) = 0)
    (hsub : ∀ k < N, ∀ x ω,
      ∑ m : Fin d, ‖b k x ω m‖ ^ 2 ≤ ∑ m : Fin d, ‖a k x ω m‖ ^ 2)
    (hN_int : Integrable (fun x ↦ ∫ ω, ‖N_proc N x ω‖ ^ p ∂(rademacherMeasure N d)) μ)
    (hM_int : Integrable (fun x ↦ ∫ ω, (‖M N x ω‖ + ε) ^ p ∂(rademacherMeasure N d)) μ)
    (hM0_int : Integrable (fun x ↦ ∫ ω, (‖M 0 x ω‖ + 2 * ε) ^ (p - 1) ∂(rademacherMeasure N d)) μ)
    (hquad_int : ∀ k < N, Integrable (fun x ↦
      ∫ ω, (‖M k x ω‖ + ‖N_proc k x ω‖ + 2 * ε) ^ (p - 2) *
        (2 * ‖∑ m : Fin d, rademacherSign k m ω • a k x ω m‖ * ‖rem k x ω‖ + ‖rem k x ω‖ ^ 2)
        ∂(rademacherMeasure N d)) μ)
    (hcubic_int : ∀ k < N, Integrable (fun x ↦
      ∫ ω, (1 + ‖M k x ω‖ + ‖N_proc k x ω‖ +
          ‖M (k + 1) x ω - M k x ω‖ + ‖N_proc (k + 1) x ω - N_proc k x ω‖) ^ max (p - 3) 0 *
        (‖M (k + 1) x ω - M k x ω‖ + ‖N_proc (k + 1) x ω - N_proc k x ω‖) ^ 3
        ∂(rademacherMeasure N d)) μ) :
    ∫ x, ∫ ω, ‖N_proc N x ω‖ ^ p ∂(rademacherMeasure N d) ∂μ ≤
      (p - 1) ^ p * ∫ x, ∫ ω, (‖M N x ω‖ + ε) ^ p ∂(rademacherMeasure N d) ∂μ +
        burkholderAlpha p * ε *
          ∫ x, ∫ ω, (‖M 0 x ω‖ + 2 * ε) ^ (p - 1) ∂(rademacherMeasure N d) ∂μ +
        ∑ k ∈ Finset.range N,
          ((1 / 2) * burkholderAlpha p * p * (p - 1) *
              ∫ x, ∫ ω, (‖M k x ω‖ + ‖N_proc k x ω‖ + 2 * ε) ^ (p - 2) *
                (2 * ‖∑ m : Fin d, rademacherSign k m ω • a k x ω m‖ * ‖rem k x ω‖ +
                  ‖rem k x ω‖ ^ 2) ∂(rademacherMeasure N d) ∂μ +
            C * ∫ x, ∫ ω, (1 + ‖M k x ω‖ + ‖N_proc k x ω‖ +
                ‖M (k + 1) x ω - M k x ω‖ + ‖N_proc (k + 1) x ω - N_proc k x ω‖) ^
                  max (p - 3) 0 *
                (‖M (k + 1) x ω - M k x ω‖ + ‖N_proc (k + 1) x ω - N_proc k x ω‖) ^ 3
                ∂(rademacherMeasure N d) ∂μ) := by
  let ν := rademacherMeasure N d
  let c₀ : ℝ := (1 / 2) * burkholderAlpha p * p * (p - 1)
  let termQuad : ℕ → α → ℝ := fun k x ↦
    c₀ * ∫ ω, (‖M k x ω‖ + ‖N_proc k x ω‖ + 2 * ε) ^ (p - 2) *
      (2 * ‖∑ m : Fin d, rademacherSign k m ω • a k x ω m‖ * ‖rem k x ω‖ +
        ‖rem k x ω‖ ^ 2) ∂ν
  let termCubic : ℕ → α → ℝ := fun k x ↦
    C * ∫ ω, (1 + ‖M k x ω‖ + ‖N_proc k x ω‖ +
        ‖M (k + 1) x ω - M k x ω‖ + ‖N_proc (k + 1) x ω - N_proc k x ω‖) ^
          max (p - 3) 0 *
        (‖M (k + 1) x ω - M k x ω‖ + ‖N_proc (k + 1) x ω - N_proc k x ω‖) ^ 3 ∂ν
  let f1 : α → ℝ := fun x ↦ (p - 1) ^ p * ∫ ω, (‖M N x ω‖ + ε) ^ p ∂ν
  let f2 : α → ℝ := fun x ↦ burkholderAlpha p * ε * ∫ ω, (‖M 0 x ω‖ + 2 * ε) ^ (p - 1) ∂ν
  let f3 : α → ℝ := fun x ↦ ∑ k ∈ Finset.range N, (termQuad k x + termCubic k x)
  have hf1 : Integrable f1 μ := hM_int.const_mul ((p - 1) ^ p)
  have hf2 : Integrable f2 μ := hM0_int.const_mul (burkholderAlpha p * ε)
  have hterm : ∀ k ∈ Finset.range N, Integrable (fun x ↦ termQuad k x + termCubic k x) μ :=
    fun k hk ↦ ((hquad_int k (Finset.mem_range.mp hk)).const_mul c₀).add
      ((hcubic_int k (Finset.mem_range.mp hk)).const_mul C)
  have hf3 : Integrable f3 μ := integrable_finsetSum (Finset.range N) hterm
  have h12 : Integrable (fun x ↦ f1 x + f2 x) μ := hf1.add hf2
  have hRHS_int : Integrable (fun x ↦ f1 x + f2 x + f3 x) μ := h12.add hf3
  have hpt : ∀ x, ∫ ω, ‖N_proc N x ω‖ ^ p ∂ν ≤ f1 x + f2 x + f3 x := fun x ↦
    burkholder_rademacherWalk_le_of hp hε hstep
      (fun k ω ↦ M k x ω) (fun k ω ↦ N_proc k x ω)
      (fun k ω m ↦ a k x ω m) (fun k ω m ↦ b k x ω m) (fun k ω ↦ rem k x ω)
      (fun ω ↦ hN_zero x ω) (fun k hk ω ↦ hM_step k hk x ω) (fun k hk ω ↦ hN_step k hk x ω)
      (fun k hk ω₁ ω₂ hω ↦ hM_prefix k hk x ω₁ ω₂ hω)
      (fun k hk ω₁ ω₂ hω ↦ hN_prefix k hk x ω₁ ω₂ hω)
      (fun k hk m ω₁ ω₂ hω ↦ ha_prefix k hk x m ω₁ ω₂ hω)
      (fun k hk m ω₁ ω₂ hω ↦ hb_prefix k hk x m ω₁ ω₂ hω)
      (fun k hk g hg ↦ hrem_orth k hk x g hg)
      (fun k hk ω ↦ hsub k hk x ω)
  calc
    ∫ x, ∫ ω, ‖N_proc N x ω‖ ^ p ∂ν ∂μ
        ≤ ∫ x, (f1 x + f2 x + f3 x) ∂μ := integral_mono hN_int hRHS_int hpt
    _ = ∫ x, f1 x ∂μ + ∫ x, f2 x ∂μ + ∫ x, f3 x ∂μ := by
          rw [integral_add h12 hf3, integral_add hf1 hf2]
    _ = (p - 1) ^ p * ∫ x, ∫ ω, (‖M N x ω‖ + ε) ^ p ∂ν ∂μ +
          burkholderAlpha p * ε * ∫ x, ∫ ω, (‖M 0 x ω‖ + 2 * ε) ^ (p - 1) ∂ν ∂μ +
          ∑ k ∈ Finset.range N, (∫ x, termQuad k x ∂μ + ∫ x, termCubic k x ∂μ) := by
          dsimp [f1, f2, f3]
          rw [integral_const_mul, integral_const_mul, integral_finsetSum _ hterm]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          exact integral_add ((hquad_int k (Finset.mem_range.mp hk)).const_mul c₀)
            ((hcubic_int k (Finset.mem_range.mp hk)).const_mul C)
    _ = _ := by
          simp_rw [termQuad, termCubic, integral_const_mul]
          rfl

/-- Telescoped discrete Burkholder $L^p$ inequality over a spatial measure space $(\alpha, \mu)$
for $2 \le p$ with explicit Taylor-step constant `burkholderPotentialRegStepConst p ε`. -/
theorem integral_burkholder_rademacherWalk_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N d : ℕ} {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (M N_proc : ℕ → α → RademacherSpace N d → E)
    (a b : ℕ → α → RademacherSpace N d → Fin d → E)
    (rem : ℕ → α → RademacherSpace N d → E)
    (hN_zero : ∀ x ω, N_proc 0 x ω = 0)
    (hM_step : ∀ k < N, ∀ x ω,
      M (k + 1) x ω = M k x ω + (∑ m : Fin d, rademacherSign k m ω • a k x ω m) + rem k x ω)
    (hN_step : ∀ k < N, ∀ x ω,
      N_proc (k + 1) x ω = N_proc k x ω + ∑ m : Fin d, rademacherSign k m ω • b k x ω m)
    (hM_prefix : ∀ k < N, ∀ x ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → M k x ω₁ = M k x ω₂)
    (hN_prefix : ∀ k < N, ∀ x ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → N_proc k x ω₁ = N_proc k x ω₂)
    (ha_prefix : ∀ k < N, ∀ x m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → a k x ω₁ m = a k x ω₂ m)
    (hb_prefix : ∀ k < N, ∀ x m ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → b k x ω₁ m = b k x ω₂ m)
    (hrem_orth : ∀ (k : ℕ) (_ : k < N) (x : α) (g : RademacherSpace N d → E),
      (∀ ω₁ ω₂, rademacherPrefixEq k ω₁ ω₂ → g ω₁ = g ω₂) →
      ∫ ω, inner ℝ (g ω) (rem k x ω) ∂(rademacherMeasure N d) = 0)
    (hsub : ∀ k < N, ∀ x ω,
      ∑ m : Fin d, ‖b k x ω m‖ ^ 2 ≤ ∑ m : Fin d, ‖a k x ω m‖ ^ 2)
    (hN_int : Integrable (fun x ↦ ∫ ω, ‖N_proc N x ω‖ ^ p ∂(rademacherMeasure N d)) μ)
    (hM_int : Integrable (fun x ↦ ∫ ω, (‖M N x ω‖ + ε) ^ p ∂(rademacherMeasure N d)) μ)
    (hM0_int : Integrable (fun x ↦ ∫ ω, (‖M 0 x ω‖ + 2 * ε) ^ (p - 1) ∂(rademacherMeasure N d)) μ)
    (hquad_int : ∀ k < N, Integrable (fun x ↦
      ∫ ω, (‖M k x ω‖ + ‖N_proc k x ω‖ + 2 * ε) ^ (p - 2) *
        (2 * ‖∑ m : Fin d, rademacherSign k m ω • a k x ω m‖ * ‖rem k x ω‖ + ‖rem k x ω‖ ^ 2)
        ∂(rademacherMeasure N d)) μ)
    (hcubic_int : ∀ k < N, Integrable (fun x ↦
      ∫ ω, (1 + ‖M k x ω‖ + ‖N_proc k x ω‖ +
          ‖M (k + 1) x ω - M k x ω‖ + ‖N_proc (k + 1) x ω - N_proc k x ω‖) ^ max (p - 3) 0 *
        (‖M (k + 1) x ω - M k x ω‖ + ‖N_proc (k + 1) x ω - N_proc k x ω‖) ^ 3
        ∂(rademacherMeasure N d)) μ) :
    ∫ x, ∫ ω, ‖N_proc N x ω‖ ^ p ∂(rademacherMeasure N d) ∂μ ≤
      (p - 1) ^ p * ∫ x, ∫ ω, (‖M N x ω‖ + ε) ^ p ∂(rademacherMeasure N d) ∂μ +
        burkholderAlpha p * ε *
          ∫ x, ∫ ω, (‖M 0 x ω‖ + 2 * ε) ^ (p - 1) ∂(rademacherMeasure N d) ∂μ +
        ∑ k ∈ Finset.range N,
          ((1 / 2) * burkholderAlpha p * p * (p - 1) *
              ∫ x, ∫ ω, (‖M k x ω‖ + ‖N_proc k x ω‖ + 2 * ε) ^ (p - 2) *
                (2 * ‖∑ m : Fin d, rademacherSign k m ω • a k x ω m‖ * ‖rem k x ω‖ +
                  ‖rem k x ω‖ ^ 2) ∂(rademacherMeasure N d) ∂μ +
            burkholderPotentialRegStepConst p ε *
              ∫ x, ∫ ω, (1 + ‖M k x ω‖ + ‖N_proc k x ω‖ +
                  ‖M (k + 1) x ω - M k x ω‖ + ‖N_proc (k + 1) x ω - N_proc k x ω‖) ^
                    max (p - 3) 0 *
                (‖M (k + 1) x ω - M k x ω‖ + ‖N_proc (k + 1) x ω - N_proc k x ω‖) ^ 3
                ∂(rademacherMeasure N d) ∂μ) :=
  integral_burkholder_rademacherWalk_le_of hp hε (burkholderPotentialReg_step_le_const hp hε)
    M N_proc a b rem hN_zero hM_step hN_step hM_prefix hN_prefix ha_prefix hb_prefix
    hrem_orth hsub hN_int hM_int hM0_int hquad_int hcubic_int

end PaperLib.HarmonicAnalysis

end
