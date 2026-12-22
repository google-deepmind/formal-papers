/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Complex Oscillatory Bump Norms and Smooth Critical-Point Cluster Cutoffs

Defines the two-dimensional complex oscillatory phase $\mathrm{Re}\,\Phi + \mathrm{Im}\,\Phi$,
the scale-invariant two-dimensional $C^2$ Sobolev bump norm `MeasureTheory.complexBumpNorm`, and
the smooth product cutoff `MeasureTheory.complexClusterCutoff` centered at a finite point cluster
$z : \mathrm{Fin}\,k \to \mathbb{C}$ at scale $M > 0$, together with explicit derivative bounds and
support properties. All results are proved under standard Lean axioms.

## References

* Reuben Wheeler, *Root structures of polynomials with sparse exponents*, arXiv:2204.05046
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Polynomial Set Filter
open scoped ContDiff Real Topology

namespace MeasureTheory

/-! ### Complex oscillatory phase and scale-invariant bump norm -/

section PhaseAndBumpNorm

/-- Two-dimensional complex oscillatory phase $\mathrm{Re}\,\Phi(z) + \mathrm{Im}\,\Phi(z)$
attached to a complex polynomial $\Phi \in \mathbb{C}[X]$. -/
def complexOscPhase (Φ : ℂ[X]) (z : ℂ) : ℝ :=
  (Φ.eval z).re + (Φ.eval z).im

theorem complexOscPhase_def (Φ : ℂ[X]) :
    complexOscPhase Φ = fun z ↦ (Φ.eval z).re + (Φ.eval z).im := by
  rfl

@[simp]
theorem complexOscPhase_apply (Φ : ℂ[X]) (z : ℂ) :
    complexOscPhase Φ z = (Φ.eval z).re + (Φ.eval z).im := by
  rfl

/-- Expresses `complexOscPhase Φ z` as the real part of `(C (1 - Complex.I) * Φ).eval z`. -/
theorem complexOscPhase_eq_re (Φ : ℂ[X]) (z : ℂ) :
    complexOscPhase Φ z = ((C (1 - Complex.I) * Φ).eval z).re := by
  simp only [complexOscPhase_apply, Polynomial.eval_mul, Polynomial.eval_C, Complex.mul_re,
    Complex.sub_re, Complex.one_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.one_im,
    Complex.I_im, zero_sub, one_mul, neg_mul, sub_neg_eq_add]

/-- Scale-invariant two-dimensional $C^2$ Sobolev bump norm
$\|\varphi\|_{\mathrm{Sob}} := \sup_w \|\varphi(w)\| + \|D\varphi\|_{L^2(\mathbb{C})}
+ \|D^2\varphi\|_{L^1(\mathbb{C})}$. -/
def complexBumpNorm (φ : ℂ → ℂ) : ℝ :=
  (⨆ w : ℂ, ‖φ w‖) + Real.sqrt (∫ w : ℂ, ‖fderiv ℝ φ w‖ ^ 2) +
    ∫ w : ℂ, ‖iteratedFDeriv ℝ 2 φ w‖

theorem complexBumpNorm_def (φ : ℂ → ℂ) :
    complexBumpNorm φ =
      (⨆ w : ℂ, ‖φ w‖) + Real.sqrt (∫ w : ℂ, ‖fderiv ℝ φ w‖ ^ 2) +
        ∫ w : ℂ, ‖iteratedFDeriv ℝ 2 φ w‖ := by
  dsimp only [complexBumpNorm]

/-- Nonnegativity of `complexBumpNorm φ`. -/
theorem complexBumpNorm_nonneg (φ : ℂ → ℂ) : 0 ≤ complexBumpNorm φ := by
  rw [complexBumpNorm_def]
  refine add_nonneg (add_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
    (Real.sqrt_nonneg _)) (integral_nonneg fun _ ↦ norm_nonneg _)

/-- Pointwise bound on `‖φ w‖` by `complexBumpNorm φ` for continuous compactly supported `φ`. -/
theorem norm_le_complexBumpNorm {φ : ℂ → ℂ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    (w : ℂ) : ‖φ w‖ ≤ complexBumpNorm φ := by
  have hbdd : BddAbove (Set.range fun u : ℂ ↦ ‖φ u‖) := by
    rcases (tsupport φ).eq_empty_or_nonempty with hemp | _
    · refine ⟨0, ?_⟩
      rintro _ ⟨u, rfl⟩
      have hu : u ∉ Function.support φ := fun hmem ↦ by
        have := subset_tsupport φ hmem
        rw [hemp] at this
        exact Set.notMem_empty u this
      dsimp only
      rw [Function.notMem_support.mp hu, norm_zero]
    · obtain ⟨B, hB⟩ := hsupp.isCompact.bddAbove_image hφ.norm.continuousOn
      refine ⟨max B 0, ?_⟩
      rintro _ ⟨u, rfl⟩
      by_cases hu : u ∈ tsupport φ
      · exact le_max_of_le_left (hB ⟨u, hu, rfl⟩)
      · have h0 : φ u = 0 := Function.notMem_support.mp fun hm ↦ hu (subset_tsupport φ hm)
        dsimp only
        rw [h0, norm_zero]
        exact le_max_right B 0
  have h1 : ‖φ w‖ ≤ ⨆ u : ℂ, ‖φ u‖ := le_ciSup hbdd w
  have h2 : 0 ≤ Real.sqrt (∫ u : ℂ, ‖fderiv ℝ φ u‖ ^ 2) := Real.sqrt_nonneg _
  have h3 : 0 ≤ ∫ u : ℂ, ‖iteratedFDeriv ℝ 2 φ u‖ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [complexBumpNorm_def]
  linarith

/-- Bounds the gradient $L^2$-norm term by `complexBumpNorm φ`. -/
theorem sqrt_integral_sq_fderiv_le_complexBumpNorm (φ : ℂ → ℂ) :
    Real.sqrt (∫ w : ℂ, ‖fderiv ℝ φ w‖ ^ 2) ≤ complexBumpNorm φ := by
  have h1 : 0 ≤ ⨆ w : ℂ, ‖φ w‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have h3 : 0 ≤ ∫ w : ℂ, ‖iteratedFDeriv ℝ 2 φ w‖ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [complexBumpNorm_def]
  linarith

/-- Bounds the second-derivative $L^1$-norm term by `complexBumpNorm φ`. -/
theorem integral_norm_iteratedFDeriv_two_le_complexBumpNorm (φ : ℂ → ℂ) :
    ∫ w : ℂ, ‖iteratedFDeriv ℝ 2 φ w‖ ≤ complexBumpNorm φ := by
  have h1 : 0 ≤ ⨆ w : ℂ, ‖φ w‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have h2 : 0 ≤ Real.sqrt (∫ w : ℂ, ‖fderiv ℝ φ w‖ ^ 2) := Real.sqrt_nonneg _
  rw [complexBumpNorm_def]
  linarith

/-- Upper bound on `complexBumpNorm φ` from uniform, $L^2$-gradient, and $L^1$-Hessian bounds. -/
theorem complexBumpNorm_le_of_bounds {φ : ℂ → ℂ} {B₀ B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁)
    (h0 : ∀ w : ℂ, ‖φ w‖ ≤ B₀) (h1 : ∫ w : ℂ, ‖fderiv ℝ φ w‖ ^ 2 ≤ B₁ ^ 2)
    (h2 : ∫ w : ℂ, ‖iteratedFDeriv ℝ 2 φ w‖ ≤ B₂) :
    complexBumpNorm φ ≤ B₀ + B₁ + B₂ := by
  rw [complexBumpNorm_def]
  have hs0 : (⨆ w : ℂ, ‖φ w‖) ≤ B₀ := ciSup_le h0
  have hs1 : Real.sqrt (∫ w : ℂ, ‖fderiv ℝ φ w‖ ^ 2) ≤ B₁ :=
    (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hB₁)
  linarith

/-- Scale invariance of `complexBumpNorm` under planar dilation $w \mapsto \sigma^{-1} w$
for every $\sigma > 0$. -/
theorem complexBumpNorm_comp_smul_inv (φ : ℂ → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    complexBumpNorm (fun w ↦ φ (σ⁻¹ • w)) = complexBumpNorm φ := by
  have hσi : 0 < σ⁻¹ := inv_pos.mpr hσ
  have hsup : (⨆ w : ℂ, ‖φ (σ⁻¹ • w)‖) = ⨆ w : ℂ, ‖φ w‖ := by
    have hsurj : Function.Surjective (fun w : ℂ ↦ σ⁻¹ • w) := fun u ↦
      ⟨σ • u, by dsimp only; rw [smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]⟩
    exact hsurj.iSup_comp (fun u : ℂ ↦ ‖φ u‖)
  have hgrad : (∫ w : ℂ, ‖fderiv ℝ (fun u ↦ φ (σ⁻¹ • u)) w‖ ^ 2) =
      ∫ w : ℂ, ‖fderiv ℝ φ w‖ ^ 2 := by
    have hpt : (fun w : ℂ ↦ ‖fderiv ℝ (fun u ↦ φ (σ⁻¹ • u)) w‖ ^ 2) =
        fun w : ℂ ↦ (σ⁻¹) ^ 2 * ‖fderiv ℝ φ (σ⁻¹ • w)‖ ^ 2 := by
      ext w
      rw [fderiv_comp_smul (σ⁻¹), norm_smul, Real.norm_of_nonneg hσi.le, mul_pow]
    rw [hpt, integral_const_mul,
      MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
        (fun u : ℂ ↦ ‖fderiv ℝ φ u‖ ^ 2) σ⁻¹ (hR := hσi.le),
      Complex.finrank_real_complex, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hσi.ne'), one_mul]
  have hhess : (∫ w : ℂ, ‖iteratedFDeriv ℝ 2 (fun u ↦ φ (σ⁻¹ • u)) w‖) =
      ∫ w : ℂ, ‖iteratedFDeriv ℝ 2 φ w‖ := by
    have hpt : (fun w : ℂ ↦ ‖iteratedFDeriv ℝ 2 (fun u ↦ φ (σ⁻¹ • u)) w‖) =
        fun w : ℂ ↦ (σ⁻¹) ^ 2 * ‖iteratedFDeriv ℝ 2 φ (σ⁻¹ • w)‖ := by
      ext w
      rw [TauCeti.norm_iteratedFDeriv_comp_const_smul φ σ⁻¹ w 2, Real.norm_of_nonneg hσi.le]
    rw [hpt, integral_const_mul,
      MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
        (fun u : ℂ ↦ ‖iteratedFDeriv ℝ 2 φ u‖) σ⁻¹ (hR := hσi.le),
      Complex.finrank_real_complex, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hσi.ne'), one_mul]
  rw [complexBumpNorm_def, complexBumpNorm_def, hsup, hgrad, hhess]

end PhaseAndBumpNorm

/-! ### Smooth radial cutoff and explicit derivative bounds -/

section SmoothCutoff

private lemma abs_deriv_expNegInvGlue_le (t : ℝ) :
    |(X ^ 2 : ℝ[X]).eval t⁻¹ * expNegInvGlue t| ≤ 2 := by
  rcases le_or_gt t 0 with ht | ht
  · simp [expNegInvGlue.zero_of_nonpos ht]
  · have hu : 0 ≤ t⁻¹ := (inv_pos.mpr ht).le
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have hsq : (t⁻¹) ^ 2 ≤ 2 * Real.exp t⁻¹ := by nlinarith
    have hexp : 0 < Real.exp t⁻¹ := Real.exp_pos _
    have hval : (X ^ 2 : ℝ[X]).eval t⁻¹ * expNegInvGlue t = (t⁻¹) ^ 2 / Real.exp t⁻¹ := by
      simp [expNegInvGlue, not_le.mpr ht, Real.exp_neg, div_eq_mul_inv]
    rw [hval, abs_of_nonneg (div_nonneg (sq_nonneg _) hexp.le)]
    exact (div_le_iff₀ hexp).mpr (by linarith)

private lemma abs_secondDeriv_expNegInvGlue_le (t : ℝ) :
    |(X ^ 2 * (X ^ 2 - derivative (R := ℝ) (X ^ 2)) : ℝ[X]).eval t⁻¹ *
        expNegInvGlue t| ≤ 36 := by
  rcases le_or_gt t 0 with ht | ht
  · simp [expNegInvGlue.zero_of_nonpos ht]
  · have hu : 0 ≤ t⁻¹ := (inv_pos.mpr ht).le
    have hsum := Real.sum_le_exp_of_nonneg hu 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have h3 : Nat.factorial 3 = 6 := by decide
    have h4 : Nat.factorial 4 = 24 := by decide
    rw [h3, h4] at hsum
    have hpow3 : (t⁻¹) ^ 3 ≤ 6 * Real.exp t⁻¹ := by
      have : 0 ≤ 1 + t⁻¹ + (t⁻¹) ^ 2 / 2 + (t⁻¹) ^ 4 / 24 := by positivity
      linarith
    have hpow4 : (t⁻¹) ^ 4 ≤ 24 * Real.exp t⁻¹ := by
      have : 0 ≤ 1 + t⁻¹ + (t⁻¹) ^ 2 / 2 + (t⁻¹) ^ 3 / 6 := by positivity
      linarith
    have hexp : 0 < Real.exp t⁻¹ := Real.exp_pos _
    have hp : (X ^ 2 * (X ^ 2 - derivative (R := ℝ) (X ^ 2)) : ℝ[X]).eval t⁻¹ =
        (t⁻¹) ^ 4 - 2 * (t⁻¹) ^ 3 := by
      simp [derivative_pow, derivative_X]
      ring
    rw [hp, show expNegInvGlue t = (Real.exp t⁻¹)⁻¹ from by
      simp [expNegInvGlue, not_le.mpr ht, Real.exp_neg]]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hexp.le)]
    have habs : |(t⁻¹) ^ 4 - 2 * (t⁻¹) ^ 3| ≤ 36 * Real.exp t⁻¹ :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (pow_nonneg hu 4), abs_of_nonneg (by positivity)]
        linarith)
    calc |(t⁻¹) ^ 4 - 2 * (t⁻¹) ^ 3| * (Real.exp t⁻¹)⁻¹
        ≤ (36 * Real.exp t⁻¹) * (Real.exp t⁻¹)⁻¹ :=
          mul_le_mul_of_nonneg_right habs (inv_nonneg.mpr hexp.le)
      _ = 36 := by field_simp [hexp.ne']

private lemma expNegInvGlue_denom_ge (t : ℝ) :
    (1 / 9 : ℝ) ≤ expNegInvGlue t + expNegInvGlue (1 - t) := by
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp2 : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hhalf : (1 / 9 : ℝ) ≤ expNegInvGlue (1 / 2) := by
    rw [show expNegInvGlue (1 / 2) = 1 / Real.exp 2 by
      simp [expNegInvGlue, Real.exp_neg, one_div]]
    exact one_div_le_one_div_of_le (Real.exp_pos 2) hexp2.le
  rcases le_total (1 / 2 : ℝ) t with ht | ht
  · exact hhalf.trans ((expNegInvGlue.monotone ht).trans
      (le_add_of_nonneg_right (expNegInvGlue.nonneg _)))
  · exact hhalf.trans ((expNegInvGlue.monotone (by linarith)).trans
      (le_add_of_nonneg_left (expNegInvGlue.nonneg _)))

private lemma smoothTransition_deriv_eq_and_bounds (t : ℝ) :
    (t ∉ Set.Ioo 0 1 → deriv Real.smoothTransition t = 0) ∧
    (t ∉ Set.Ioo 0 1 → deriv (deriv Real.smoothTransition) t = 0) ∧
    |deriv Real.smoothTransition t| ≤ 324 ∧
    |deriv (deriv Real.smoothTransition) t| ≤ 128304 := by
  let g := expNegInvGlue
  let g₁ : ℝ → ℝ := fun u ↦ (X ^ 2 : ℝ[X]).eval u⁻¹ * g u
  let g₂ : ℝ → ℝ :=
    fun u ↦ (X ^ 2 * (X ^ 2 - derivative (R := ℝ) (X ^ 2)) : ℝ[X]).eval u⁻¹ * g u
  have hg1 : ∀ u, HasDerivAt g (g₁ u) u := fun u ↦ by
    simpa [g, g₁] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 u
  have hg2 : ∀ u, HasDerivAt g₁ (g₂ u) u := fun u ↦
    expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X ^ 2) u
  have hcomp1 : ∀ {f f' : ℝ → ℝ}, (∀ x, HasDerivAt f (f' x) x) →
      ∀ u, HasDerivAt (fun x ↦ f (1 - x)) (-f' (1 - u)) u := fun hf u ↦ by
    simpa [Function.comp_def] using
      (hf (1 - u)).comp u ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
  let D : ℝ → ℝ := fun u ↦ g u + g (1 - u)
  let D' : ℝ → ℝ := fun u ↦ g₁ u - g₁ (1 - u)
  let N : ℝ → ℝ := fun u ↦ g₁ u * g (1 - u) + g u * g₁ (1 - u)
  let N' : ℝ → ℝ := fun u ↦ g₂ u * g (1 - u) - g u * g₂ (1 - u)
  have hD_pos : ∀ u, 0 < D u := Real.smoothTransition.pos_denom
  have hD_has : ∀ u, HasDerivAt D (D' u) u := fun u ↦ (hg1 u).add (hcomp1 hg1 u)
  have hs_eq : ∀ u, deriv Real.smoothTransition u = N u / D u ^ 2 := fun u ↦ by
    rw [show Real.smoothTransition = fun x ↦ g x / D x from rfl,
      ((hg1 u).fun_div (hD_has u) (hD_pos u).ne').deriv]
    dsimp only [N, D, D']
    ring
  have hN_has : ∀ u, HasDerivAt N (N' u) u := fun u ↦ by
    convert ((hg2 u).mul (hcomp1 hg1 u)).add ((hg1 u).mul (hcomp1 hg2 u)) using 1
    dsimp only [N']
    ring
  have hs2_eq : ∀ u, deriv (deriv Real.smoothTransition) u =
      (N' u * D u - 2 * N u * D' u) / D u ^ 3 := fun u ↦ by
    have hD2 : HasDerivAt (fun x ↦ D x ^ 2) (2 * D u * D' u) u := by
      convert (hD_has u).fun_pow 2 using 1
      ring
    have hq := (hN_has u).fun_div hD2 (pow_ne_zero 2 (hD_pos u).ne')
    rw [show deriv Real.smoothTransition = fun x ↦ N x / D x ^ 2 from funext hs_eq, hq.deriv]
    field_simp [(hD_pos u).ne']
  have hout : t ∉ Set.Ioo 0 1 → g t = 0 ∨ g (1 - t) = 0 := fun ht ↦ by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
    exact ht.imp expNegInvGlue.zero_of_nonpos fun ht1 ↦ expNegInvGlue.zero_of_nonpos (by linarith)
  have h1_out : t ∉ Set.Ioo 0 1 → deriv Real.smoothTransition t = 0 := fun ht ↦ by
    rw [hs_eq]
    rcases hout ht with h0 | h0 <;> simp [N, g₁, h0]
  have h2_out : t ∉ Set.Ioo 0 1 → deriv (deriv Real.smoothTransition) t = 0 := fun ht ↦ by
    rw [hs2_eq]
    rcases hout ht with h0 | h0 <;> simp [N, N', g₁, g₂, h0]
  have hg_b : ∀ u, 0 ≤ g u ∧ g u ≤ 1 := fun u ↦
    ⟨expNegInvGlue.nonneg u, (expNegInvGlue.lt_one u).le⟩
  have hg1_b := abs_deriv_expNegInvGlue_le
  have hg2_b := abs_secondDeriv_expNegInvGlue_le
  have hD_ge : (1 / 9 : ℝ) ≤ D t := expNegInvGlue_denom_ge t
  have hD_le : D t ≤ 2 := by linarith [(hg_b t).2, (hg_b (1 - t)).2]
  have hD'_le : |D' t| ≤ 4 := (abs_sub _ _).trans (by linarith [hg1_b t, hg1_b (1 - t)])
  have hN_le : |N t| ≤ 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (g₁ t), abs_mul (g t), abs_of_nonneg (hg_b (1 - t)).1, abs_of_nonneg (hg_b t).1]
    nlinarith [(hg_b t).2, (hg_b (1 - t)).2, hg1_b t, hg1_b (1 - t), abs_nonneg (g₁ t),
      abs_nonneg (g₁ (1 - t))]
  have hN'_le : |N' t| ≤ 72 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (g₂ t), abs_mul (g t), abs_of_nonneg (hg_b (1 - t)).1, abs_of_nonneg (hg_b t).1]
    nlinarith [(hg_b t).2, (hg_b (1 - t)).2, hg2_b t, hg2_b (1 - t), abs_nonneg (g₂ t),
      abs_nonneg (g₂ (1 - t))]
  have hbd1 : |deriv Real.smoothTransition t| ≤ 324 := by
    rw [hs_eq, abs_div, abs_of_pos (pow_pos (hD_pos t) 2), div_le_iff₀ (pow_pos (hD_pos t) 2)]
    nlinarith [sq_nonneg (D t - 1 / 9)]
  have hbd2 : |deriv (deriv Real.smoothTransition) t| ≤ 128304 := by
    rw [hs2_eq, abs_div, abs_of_pos (pow_pos (hD_pos t) 3), div_le_iff₀ (pow_pos (hD_pos t) 3)]
    have hnum : |N' t * D t - 2 * N t * D' t| ≤ 176 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul (N' t), abs_mul (2 * N t), abs_mul (2 : ℝ), abs_of_pos (hD_pos t),
        abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg (N' t), abs_nonneg (N t), abs_nonneg (D' t)]
    have hD3 : (1 / 729 : ℝ) ≤ D t ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 9) hD_ge 3
      linarith
    linarith
  exact ⟨h1_out, h2_out, hbd1, hbd2⟩

private def unitBump (w : ℂ) : ℝ :=
  Real.smoothTransition ((4 - ‖w‖ ^ 2) / 3)

private lemma unitBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) unitBump := by
  have hns : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ ‖w‖ ^ 2) := by
    have heq : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ inner ℝ w w := by
      ext w
      exact (real_inner_self_eq_norm_sq w).symm
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ (4 - ‖w‖ ^ 2) / 3) :=
    (contDiff_const.sub hns).div_const 3
  exact Real.smoothTransition.contDiff.comp hq

private lemma unitBump_nonneg (w : ℂ) : 0 ≤ unitBump w :=
  Real.smoothTransition.nonneg _

private lemma unitBump_le_one (w : ℂ) : unitBump w ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma unitBump_eq_one_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ 1) : unitBump w = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  linarith

private lemma unitBump_eq_zero_of_norm_ge {w : ℂ} (hw : 2 ≤ ‖w‖) : unitBump w = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : 4 ≤ ‖w‖ ^ 2 := by nlinarith
  linarith

private lemma norm_innerSL_apply_le (w : ℂ) : ‖innerSL ℝ w‖ ≤ ‖w‖ := by
  calc ‖innerSL ℝ w‖ ≤ ‖(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm _ w
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (norm_nonneg w)
    _ = ‖w‖ := one_mul _

private lemma norm_fderiv_unitBump_le (w : ℂ) : ‖fderiv ℝ unitBump w‖ ≤ 432 := by
  let q : ℂ → ℝ := fun u ↦ (4 - ‖u‖ ^ 2) / 3
  have hq_fderiv : ∀ u, HasFDerivAt q ((-(2 / 3 : ℝ)) • innerSL ℝ u) u := fun u ↦ by
    have hns := TauCeti.hasFDerivAt_norm_sq_sub (0 : ℂ) u
    simp only [sub_zero] at hns
    have hdiv := ((hasFDerivAt_const (4 : ℝ) u).sub hns).const_smul (3 : ℝ)⁻¹
    convert hdiv using 1
    · ext x
      simp [q, div_eq_inv_mul]
    · ext v
      simp [div_eq_mul_inv]
      ring
  have hs_at : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (q w)) (q w) :=
    (Real.smoothTransition.contDiffAt (x := q w) (n := 1)).differentiableAt one_ne_zero
      |>.hasDerivAt
  have hcomp : HasFDerivAt unitBump
      (deriv Real.smoothTransition (q w) • ((-(2 / 3 : ℝ)) • innerSL ℝ w)) w :=
    hs_at.comp_hasFDerivAt w (hq_fderiv w)
  rw [hcomp.fderiv]
  by_cases hq_mem : q w ∈ Set.Ioo (0 : ℝ) 1
  · have hnorm_lt : ‖w‖ ≤ 2 := by
      have hsq : ‖w‖ ^ 2 ≤ 4 := by
        dsimp only [q] at hq_mem
        linarith [hq_mem.1]
      nlinarith [norm_nonneg w]
    have hinner : ‖innerSL ℝ w‖ ≤ ‖w‖ := norm_innerSL_apply_le w
    have hsd := (smoothTransition_deriv_eq_and_bounds (q w)).2.2.1
    calc ‖deriv Real.smoothTransition (q w) • ((-(2 / 3 : ℝ)) • innerSL ℝ w)‖
        = |deriv Real.smoothTransition (q w)| * ((2 / 3 : ℝ) * ‖innerSL ℝ w‖) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      _ ≤ 324 * ((2 / 3 : ℝ) * 2) := by
          gcongr
          exact hinner.trans hnorm_lt
      _ = 432 := by norm_num
  · have h0 := (smoothTransition_deriv_eq_and_bounds (q w)).1 hq_mem
    simp [h0]

private lemma norm_iteratedFDeriv_two_unitBump_le (w : ℂ) :
    ‖iteratedFDeriv ℝ 2 unitBump w‖ ≤ 228312 := by
  let q : ℂ → ℝ := fun u ↦ (4 - ‖u‖ ^ 2) / 3
  let innerL : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := innerSL ℝ
  let q' : ℂ → (ℂ →L[ℝ] ℝ) := fun u ↦ (-(2 / 3 : ℝ)) • innerL u
  have hq_fderiv : ∀ u, HasFDerivAt q (q' u) u := fun u ↦ by
    have hns := TauCeti.hasFDerivAt_norm_sq_sub (0 : ℂ) u
    simp only [sub_zero] at hns
    have hdiv := ((hasFDerivAt_const (4 : ℝ) u).sub hns).const_smul (3 : ℝ)⁻¹
    have hfn : (3 : ℝ)⁻¹ • ((fun _ : ℂ ↦ (4 : ℝ)) - fun y : ℂ ↦ ‖y‖ ^ 2) = q := by
      ext x
      simp [q, div_eq_inv_mul]
    have hderiv : (3 : ℝ)⁻¹ • (0 - 2 • innerSL ℝ u) = q' u := by
      ext v
      simp only [q', innerL, smul_apply, sub_apply, zero_apply, smul_eq_mul]
      ring
    rw [hfn, hderiv] at hdiv
    exact hdiv
  have hq'_fderiv : HasFDerivAt q' ((-(2 / 3 : ℝ)) • innerL) w :=
    innerL.hasFDerivAt.const_smul (-(2 / 3 : ℝ))
  have hs'_at : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) (q w)) (q w) := by
    have hcd : ContDiff ℝ 1 (deriv Real.smoothTransition) := by
      have h2 : ContDiff ℝ (1 + 1 : ℕ∞ω) Real.smoothTransition :=
        Real.smoothTransition.contDiff (n := 2)
      exact (contDiff_succ_iff_deriv.mp h2).2.2
    exact (hcd.differentiable one_ne_zero (q w)).hasDerivAt
  have hfd_eq : fderiv ℝ unitBump = (fun u ↦ deriv Real.smoothTransition (q u)) • q' := by
    ext u v
    have hs_at : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (q u)) (q u) :=
      ((Real.smoothTransition.contDiffAt (x := q u) (n := 1)).differentiableAt
        one_ne_zero).hasDerivAt
    have hcomp : HasFDerivAt unitBump (deriv Real.smoothTransition (q u) • q' u) u :=
      hs_at.comp_hasFDerivAt u (hq_fderiv u)
    rw [hcomp.fderiv]
    rfl
  have hs'q : HasFDerivAt (fun u ↦ deriv Real.smoothTransition (q u))
      (deriv (deriv Real.smoothTransition) (q w) • q' w) w :=
    hs'_at.comp_hasFDerivAt w (hq_fderiv w)
  have hD2 : HasFDerivAt (fderiv ℝ unitBump)
      (deriv Real.smoothTransition (q w) • ((-(2 / 3 : ℝ)) • innerL) +
        (deriv (deriv Real.smoothTransition) (q w) • q' w).smulRight (q' w)) w := by
    have h := hs'q.smul hq'_fderiv
    rw [← hfd_eq] at h
    exact h
  refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num) fun m ↦ ?_
  rw [iteratedFDeriv_two_apply, hD2.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, Fin.prod_univ_two]
  by_cases hq_mem : q w ∈ Set.Ioo (0 : ℝ) 1
  · have hnorm_lt : ‖w‖ ≤ 2 := by
      have hsq : ‖w‖ ^ 2 ≤ 4 := by
        dsimp only [q] at hq_mem
        linarith [hq_mem.1]
      nlinarith [norm_nonneg w]
    have hq'_le : ‖q' w‖ ≤ 4 / 3 := by
      dsimp only [q', innerL]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact (mul_le_mul_of_nonneg_left (norm_innerSL_apply_le w |>.trans hnorm_lt)
        (by norm_num)).trans_eq (by norm_num)
    have hb1 := (smoothTransition_deriv_eq_and_bounds (q w)).2.2.1
    have hb2 := (smoothTransition_deriv_eq_and_bounds (q w)).2.2.2
    have ht1 : ‖deriv Real.smoothTransition (q w) •
        (-(2 / 3 : ℝ) • (innerL (m 0)) (m 1))‖ ≤ 216 * (‖m 0‖ * ‖m 1‖) := by
      simp only [innerL, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      calc |deriv Real.smoothTransition (q w)| * ((2 / 3 : ℝ) * |inner ℝ (m 0) (m 1)|)
          ≤ 324 * ((2 / 3 : ℝ) * (‖m 0‖ * ‖m 1‖)) := by
            gcongr
            exact abs_real_inner_le_norm (m 0) (m 1)
        _ = 216 * (‖m 0‖ * ‖m 1‖) := by ring
    have ht2 : ‖(deriv (deriv Real.smoothTransition) (q w) • q' w (m 0)) • q' w (m 1)‖ ≤
        228096 * (‖m 0‖ * ‖m 1‖) := by
      rw [norm_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul, Real.norm_eq_abs]
      have hm0 : |q' w (m 0)| ≤ (4 / 3 : ℝ) * ‖m 0‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hq'_le (norm_nonneg _))
      have hm1 : |q' w (m 1)| ≤ (4 / 3 : ℝ) * ‖m 1‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hq'_le (norm_nonneg _))
      calc |deriv (deriv Real.smoothTransition) (q w)| * |q' w (m 0)| * |q' w (m 1)|
          ≤ 128304 * ((4 / 3 : ℝ) * ‖m 0‖) * ((4 / 3 : ℝ) * ‖m 1‖) := by gcongr
        _ = 228096 * (‖m 0‖ * ‖m 1‖) := by ring
    exact (norm_add_le _ _).trans (by linarith)
  · have h01 := (smoothTransition_deriv_eq_and_bounds (q w)).1 hq_mem
    have h02 := (smoothTransition_deriv_eq_and_bounds (q w)).2.1 hq_mem
    simp [h01, h02, mul_nonneg (norm_nonneg (m 0)) (norm_nonneg (m 1))]

end SmoothCutoff

/-! ### Product cluster cutoff and derivative bounds -/

section ComplexClusterCutoff

private lemma fderiv_mul_complex {f g : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f w)
    (hg : DifferentiableAt ℝ g w) :
    fderiv ℝ (fun u ↦ f u * g u) w = f w • fderiv ℝ g w + g w • fderiv ℝ f w :=
  (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv

private lemma norm_iteratedFDeriv_two_mul_le {f g : ℂ → ℂ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (w : ℂ) :
    ‖iteratedFDeriv ℝ 2 (fun u ↦ f u * g u) w‖ ≤
      ‖f w‖ * ‖iteratedFDeriv ℝ 2 g w‖ + 2 * ‖fderiv ℝ f w‖ * ‖fderiv ℝ g w‖ +
        ‖iteratedFDeriv ℝ 2 f w‖ * ‖g w‖ := by
  have h := norm_iteratedFDeriv_mul_le (N := (2 : ℕ∞ω)) hf hg w le_rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, norm_iteratedFDeriv_zero,
    Nat.choose_one_right, Nat.cast_ofNat, Nat.reduceSub, norm_iteratedFDeriv_one,
    Nat.choose_self] at h
  linarith

private def bumpFactor (c : ℂ) (M : ℝ) (w : ℂ) : ℂ :=
  ((1 - unitBump ((M⁻¹ : ℝ) • (w - c)) : ℝ) : ℂ)

private lemma bumpFactor_contDiff (c : ℂ) (M : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpFactor c M) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ (M⁻¹ : ℝ) • (w - c)) :=
    ((M⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ).contDiff.comp (contDiff_id.sub contDiff_const)
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ 1 - unitBump ((M⁻¹ : ℝ) • (w - c))) :=
    contDiff_const.sub (unitBump_contDiff.comp hlin)
  exact Complex.ofRealCLM.contDiff.comp hsub

private lemma norm_bumpFactor_le_one (c : ℂ) (M : ℝ) (w : ℂ) :
    ‖bumpFactor c M w‖ ≤ 1 := by
  rw [bumpFactor, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (unitBump_le_one _))]
  linarith [unitBump_nonneg ((M⁻¹ : ℝ) • (w - c))]

private lemma norm_iteratedFDeriv_bumpFactor_eq (c : ℂ) {M : ℝ} (hM : 0 < M) (i : ℕ)
    (hi1 : 1 ≤ i) (hi2 : i ≤ 2) (w : ℂ) :
    ‖iteratedFDeriv ℝ i (bumpFactor c M) w‖ =
      (M⁻¹) ^ i * ‖iteratedFDeriv ℝ i unitBump ((M⁻¹ : ℝ) • (w - c))‖ := by
  let g₀ : ℂ → ℝ := fun u ↦ unitBump ((M⁻¹ : ℝ) • u)
  let h : ℂ → ℝ := fun u ↦ 1 - g₀ (u - c)
  have hlin : ContDiff ℝ 2 (fun u : ℂ ↦ (M⁻¹ : ℝ) • (u - c)) :=
    ((M⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ).contDiff.comp (contDiff_id.sub contDiff_const)
  have hh_cd : ContDiff ℝ 2 h :=
    contDiff_const.sub ((unitBump_contDiff.of_le (by simp)).comp hlin)
  have hcomp_eq : bumpFactor c M = Complex.ofRealLI ∘ h := rfl
  have hnorm1 : ‖iteratedFDeriv ℝ i (bumpFactor c M) w‖ = ‖iteratedFDeriv ℝ i h w‖ := by
    rw [hcomp_eq]
    exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left hh_cd.contDiffAt (Nat.cast_le.mpr hi2)
  have hfd_h : fderiv ℝ h = fun u ↦ - fderiv ℝ g₀ (u - c) := by
    ext u v
    rw [fderiv_const_sub, fderiv_comp_sub c]
  have hnorm2 : ‖iteratedFDeriv ℝ i h w‖ = ‖iteratedFDeriv ℝ i g₀ (w - c)‖ := by
    interval_cases i
    · rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, hfd_h, norm_neg]
    · have hfd2_h : fderiv ℝ (fderiv ℝ h) w = - fderiv ℝ (fderiv ℝ g₀) (w - c) := by
        rw [hfd_h, fderiv_fun_neg, fderiv_comp_sub c]
      refine le_antisymm ?_ ?_
      · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
        rw [iteratedFDeriv_two_apply, hfd2_h]
        simp only [neg_apply, norm_neg]
        have hm := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 g₀ (w - c)) m
        rw [iteratedFDeriv_two_apply] at hm
        exact hm
      · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
        have hm := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 h w) m
        rw [iteratedFDeriv_two_apply, hfd2_h] at hm
        simp only [neg_apply, norm_neg] at hm
        rw [iteratedFDeriv_two_apply]
        exact hm
  rw [hnorm1, hnorm2, TauCeti.norm_iteratedFDeriv_comp_const_smul unitBump M⁻¹ (w - c) i,
    Real.norm_of_nonneg (inv_pos.mpr hM).le]

private lemma norm_fderiv_bumpFactor_le (c : ℂ) {M : ℝ} (hM : 0 < M) (w : ℂ) :
    ‖fderiv ℝ (bumpFactor c M) w‖ ≤ 432 / M := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_bumpFactor_eq c hM 1 le_rfl (by norm_num) w,
    pow_one, norm_iteratedFDeriv_one]
  calc M⁻¹ * ‖fderiv ℝ unitBump ((M⁻¹ : ℝ) • (w - c))‖
      ≤ M⁻¹ * 432 := mul_le_mul_of_nonneg_left (norm_fderiv_unitBump_le _) (inv_pos.mpr hM).le
    _ = 432 / M := by ring

private lemma norm_iteratedFDeriv_two_bumpFactor_le (c : ℂ) {M : ℝ} (hM : 0 < M) (w : ℂ) :
    ‖iteratedFDeriv ℝ 2 (bumpFactor c M) w‖ ≤ 228312 / M ^ 2 := by
  rw [norm_iteratedFDeriv_bumpFactor_eq c hM 2 (by norm_num) le_rfl w]
  calc (M⁻¹) ^ 2 * ‖iteratedFDeriv ℝ 2 unitBump ((M⁻¹ : ℝ) • (w - c))‖
      ≤ (M⁻¹) ^ 2 * 228312 :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_two_unitBump_le _) (sq_nonneg _)
    _ = 228312 / M ^ 2 := by ring

private lemma contDiff_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {n : WithTop ℕ∞} (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun u ↦ ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (1 : ℂ)))
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Smooth product cutoff centered at a finite point cluster $z : \mathrm{Fin}\,k \to \mathbb{C}$
at scale $M > 0$, vanishing whenever $\min_l \|w - z_l\| \le M$ and equal to $1$ whenever
$\|w - z_l\| \ge 2M$ for every $l$. -/
def complexClusterCutoff {k : ℕ} (z : Fin k → ℂ) (M : ℝ) (w : ℂ) : ℂ :=
  ∏ l : Fin k, bumpFactor (z l) M w

theorem complexClusterCutoff_def {k : ℕ} (z : Fin k → ℂ) (M : ℝ) :
    complexClusterCutoff z M = fun w ↦
      ∏ l : Fin k,
        ((1 - Real.smoothTransition ((4 - ‖(M⁻¹ : ℝ) • (w - z l)‖ ^ 2) / 3) : ℝ) : ℂ) := by
  ext w
  dsimp only [complexClusterCutoff, bumpFactor, unitBump]

/-- Smoothness of `complexClusterCutoff z M` of order `⊤ : ℕ∞`. -/
theorem complexClusterCutoff_contDiff {k : ℕ} (z : Fin k → ℂ) (M : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (complexClusterCutoff z M) :=
  contDiff_finset_prod Finset.univ (fun l ↦ bumpFactor (z l) M) fun l _ ↦
    bumpFactor_contDiff (z l) M

private lemma clusterCutoff_bounds_aux {k : ℕ} (z : Fin k → ℂ) {M : ℝ} (hM : 0 < M)
    (s : Finset (Fin k)) (w : ℂ) :
    ‖∏ l ∈ s, bumpFactor (z l) M w‖ ≤ 1 ∧
    ‖fderiv ℝ (fun u ↦ ∏ l ∈ s, bumpFactor (z l) M u) w‖ ≤ (s.card : ℝ) * 432 / M ∧
    ‖iteratedFDeriv ℝ 2 (fun u ↦ ∏ l ∈ s, bumpFactor (z l) M u) w‖ ≤
      ((s.card : ℝ) * 228312 + (s.card : ℝ) ^ 2 * 432 ^ 2) / M ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, norm_one, le_refl, Finset.card_empty, Nat.cast_zero,
      zero_mul, zero_div, true_and]
    refine ⟨?_, ?_⟩
    · rw [show (fun _ : ℂ ↦ (1 : ℂ)) = Function.const ℂ (1 : ℂ) from rfl,
        fderiv_const, Pi.zero_apply, norm_zero]
    · rw [iteratedFDeriv_const_of_ne (by norm_num), Pi.zero_apply, norm_zero]
      exact div_nonneg (by positivity) (sq_nonneg M)
  | insert a s ha ih =>
    have hfa_cd : ContDiff ℝ 2 (bumpFactor (z a) M) :=
      (bumpFactor_contDiff (z a) M).of_le (by simp)
    have hps_cd : ContDiff ℝ 2 (fun u ↦ ∏ l ∈ s, bumpFactor (z l) M u) :=
      contDiff_finset_prod s (fun l ↦ bumpFactor (z l) M) fun l _ ↦
        (bumpFactor_contDiff (z l) M).of_le (by simp)
    have hprod_eq : (fun u ↦ ∏ l ∈ insert a s, bumpFactor (z l) M u) =
        fun u ↦ bumpFactor (z a) M u * ∏ l ∈ s, bumpFactor (z l) M u := by
      ext u
      exact Finset.prod_insert ha
    have ha0 := norm_bumpFactor_le_one (z a) M w
    have ha1 := norm_fderiv_bumpFactor_le (z a) hM w
    have ha2 := norm_iteratedFDeriv_two_bumpFactor_le (z a) hM w
    obtain ⟨hs0, hs1, hs2⟩ := ih
    have h0 : ‖∏ l ∈ insert a s, bumpFactor (z l) M w‖ ≤ 1 := by
      rw [Finset.prod_insert ha, norm_mul]
      exact (mul_le_mul ha0 hs0 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h1 : ‖fderiv ℝ (fun u ↦ ∏ l ∈ insert a s, bumpFactor (z l) M u) w‖ ≤
        ((insert a s).card : ℝ) * 432 / M := by
      rw [hprod_eq, fderiv_mul_complex (hfa_cd.differentiable two_ne_zero w)
        (hps_cd.differentiable two_ne_zero w), Finset.card_insert_of_notMem ha, Nat.cast_add,
        Nat.cast_one]
      calc ‖bumpFactor (z a) M w • fderiv ℝ (fun u ↦ ∏ l ∈ s, bumpFactor (z l) M u) w +
            (∏ l ∈ s, bumpFactor (z l) M w) • fderiv ℝ (bumpFactor (z a) M) w‖
          ≤ ‖bumpFactor (z a) M w‖ *
              ‖fderiv ℝ (fun u ↦ ∏ l ∈ s, bumpFactor (z l) M u) w‖ +
            ‖∏ l ∈ s, bumpFactor (z l) M w‖ * ‖fderiv ℝ (bumpFactor (z a) M) w‖ :=
            (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
        _ ≤ 1 * ((s.card : ℝ) * 432 / M) + 1 * (432 / M) := by gcongr
        _ = ((s.card : ℝ) + 1) * 432 / M := by ring
    have h2 : ‖iteratedFDeriv ℝ 2
        (fun u ↦ ∏ l ∈ insert a s, bumpFactor (z l) M u) w‖ ≤
        (((insert a s).card : ℝ) * 228312 + ((insert a s).card : ℝ) ^ 2 * 432 ^ 2) / M ^ 2 := by
      rw [hprod_eq, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      calc ‖iteratedFDeriv ℝ 2 (fun u ↦ bumpFactor (z a) M u * ∏ l ∈ s, bumpFactor (z l) M u) w‖
          ≤ ‖bumpFactor (z a) M w‖ *
              ‖iteratedFDeriv ℝ 2 (fun u ↦ ∏ l ∈ s, bumpFactor (z l) M u) w‖ +
            2 * ‖fderiv ℝ (bumpFactor (z a) M) w‖ *
              ‖fderiv ℝ (fun u ↦ ∏ l ∈ s, bumpFactor (z l) M u) w‖ +
            ‖iteratedFDeriv ℝ 2 (bumpFactor (z a) M) w‖ * ‖∏ l ∈ s, bumpFactor (z l) M w‖ :=
            norm_iteratedFDeriv_two_mul_le hfa_cd hps_cd w
        _ ≤ 1 * (((s.card : ℝ) * 228312 + (s.card : ℝ) ^ 2 * 432 ^ 2) / M ^ 2) +
            2 * (432 / M) * ((s.card : ℝ) * 432 / M) + (228312 / M ^ 2) * 1 := by gcongr
        _ = (((s.card : ℝ) + 1) * 228312 +
              ((s.card : ℝ) ^ 2 + 2 * (s.card : ℝ)) * 432 ^ 2) / M ^ 2 := by ring
        _ ≤ (((s.card : ℝ) + 1) * 228312 +
              ((s.card : ℝ) + 1) ^ 2 * 432 ^ 2) / M ^ 2 := by
            gcongr
            nlinarith
    exact ⟨h0, h1, h2⟩

/-- Pointwise bound `‖complexClusterCutoff z M w‖ ≤ 1`. -/
theorem norm_complexClusterCutoff_le_one {k : ℕ} (z : Fin k → ℂ) (M : ℝ) (w : ℂ) :
    ‖complexClusterCutoff z M w‖ ≤ 1 := by
  have hle : ∀ s : Finset (Fin k), ‖∏ l ∈ s, bumpFactor (z l) M w‖ ≤ 1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, norm_mul]
      exact (mul_le_mul (norm_bumpFactor_le_one (z a) M w) ih (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
  exact hle Finset.univ

/-- Pointwise bound `‖1 - complexClusterCutoff z M w‖ ≤ 1`. -/
theorem norm_one_sub_complexClusterCutoff_le_one {k : ℕ} (z : Fin k → ℂ) (M : ℝ) (w : ℂ) :
    ‖1 - complexClusterCutoff z M w‖ ≤ 1 := by
  have hprod : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ complexClusterCutoff z M w = (r : ℂ) := by
    have hr : ∀ l : Fin k, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ bumpFactor (z l) M w = (r : ℂ) :=
      fun l ↦ ⟨1 - unitBump ((M⁻¹ : ℝ) • (w - z l)),
        sub_nonneg.mpr (unitBump_le_one _),
        by linarith [unitBump_nonneg ((M⁻¹ : ℝ) • (w - z l))], rfl⟩
    choose r hr0 hr1 hreq using hr
    have hprod_bounds : ∀ s : Finset (Fin k),
        0 ≤ (∏ l ∈ s, r l) ∧ (∏ l ∈ s, r l) ≤ 1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact ⟨mul_nonneg (hr0 a) ih.1,
          (mul_le_mul (hr1 a) ih.2 ih.1 zero_le_one).trans_eq (one_mul 1)⟩
    refine ⟨∏ l : Fin k, r l, (hprod_bounds Finset.univ).1,
      (hprod_bounds Finset.univ).2, ?_⟩
    simp [complexClusterCutoff, hreq]
  rcases hprod with ⟨r, hr0, hr1, hr_eq⟩
  rw [hr_eq, show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) from by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

private lemma complexClusterCutoff_eq_prod {k : ℕ} (z : Fin k → ℂ) (M : ℝ) :
    complexClusterCutoff z M = fun u ↦ ∏ l ∈ Finset.univ, bumpFactor (z l) M u :=
  rfl

/-- Gradient bound `‖fderiv ℝ (complexClusterCutoff z M) w‖ ≤ k * 432 / M` for $M > 0$. -/
theorem norm_fderiv_complexClusterCutoff_le {k : ℕ} (z : Fin k → ℂ) {M : ℝ} (hM : 0 < M)
    (w : ℂ) :
    ‖fderiv ℝ (complexClusterCutoff z M) w‖ ≤ (k : ℝ) * 432 / M := by
  rw [complexClusterCutoff_eq_prod]
  simpa using (clusterCutoff_bounds_aux z hM Finset.univ w).2.1

/-- Second-derivative bound on `complexClusterCutoff z M` for $M > 0$. -/
theorem norm_iteratedFDeriv_two_complexClusterCutoff_le {k : ℕ} (z : Fin k → ℂ) {M : ℝ}
    (hM : 0 < M) (w : ℂ) :
    ‖iteratedFDeriv ℝ 2 (complexClusterCutoff z M) w‖ ≤
      ((k : ℝ) * 228312 + (k : ℝ) ^ 2 * 432 ^ 2) / M ^ 2 := by
  rw [complexClusterCutoff_eq_prod]
  simpa using (clusterCutoff_bounds_aux z hM Finset.univ w).2.2

/-- Vanishing of `complexClusterCutoff z M` when $w$ lies within distance $M$ of some $z_l$. -/
theorem complexClusterCutoff_eq_zero_of_exists_norm_le {k : ℕ} (z : Fin k → ℂ) {M : ℝ}
    (hM : 0 < M) {w : ℂ} (hw : ∃ l : Fin k, ‖w - z l‖ ≤ M) :
    complexClusterCutoff z M w = 0 := by
  obtain ⟨l, hl⟩ := hw
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  have hnorm : ‖(M⁻¹ : ℝ) • (w - z l)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hM).le]
    exact (mul_le_mul_of_nonneg_left hl (inv_pos.mpr hM).le).trans_eq (inv_mul_cancel₀ hM.ne')
  rw [bumpFactor, unitBump_eq_one_of_norm_le hnorm]
  simp

/-- Constancy `complexClusterCutoff z M w = 1` when $\|w - z_l\| \ge 2M$ for every $l$. -/
theorem complexClusterCutoff_eq_one_of_forall_norm_ge {k : ℕ} (z : Fin k → ℂ) {M : ℝ}
    (hM : 0 < M) {w : ℂ} (hw : ∀ l : Fin k, 2 * M ≤ ‖w - z l‖) :
    complexClusterCutoff z M w = 1 := by
  refine Finset.prod_eq_one fun l _ ↦ ?_
  have hnorm : 2 ≤ ‖(M⁻¹ : ℝ) • (w - z l)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hM).le]
    calc 2 = M⁻¹ * (2 * M) := by field_simp [hM.ne']
      _ ≤ M⁻¹ * ‖w - z l‖ := mul_le_mul_of_nonneg_left (hw l) (inv_pos.mpr hM).le
  rw [bumpFactor, unitBump_eq_zero_of_norm_ge hnorm]
  simp

/-- Vanishing of the first and second derivatives of `complexClusterCutoff z M` outside the closed
$2M$-neighborhood of $\{z_l\}$. -/
theorem complexClusterCutoff_derivs_zero_of_not_mem {k : ℕ} (z : Fin k → ℂ) {M : ℝ}
    (hM : 0 < M) {w : ℂ} (hw : ∀ l : Fin k, 2 * M < ‖w - z l‖) :
    fderiv ℝ (complexClusterCutoff z M) w = 0 ∧
    iteratedFDeriv ℝ 2 (complexClusterCutoff z M) w = 0 := by
  have hopen : IsOpen {u : ℂ | ∀ l : Fin k, 2 * M < ‖u - z l‖} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l ↦ isOpen_lt continuous_const
      (continuous_norm.comp (continuous_id.sub continuous_const))
  have hev : complexClusterCutoff z M =ᶠ[𝓝 w] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hopen.mem_nhds hw] with u hu
    exact complexClusterCutoff_eq_one_of_forall_norm_ge z hM fun l ↦ (hu l).le
  refine ⟨by simp [hev.fderiv_eq], ?_⟩
  have hfd_ev : fderiv ℝ (complexClusterCutoff z M) =ᶠ[𝓝 w] 0 := by
    filter_upwards [hopen.mem_nhds hw] with u hu
    have hev_u : complexClusterCutoff z M =ᶠ[𝓝 u] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hopen.mem_nhds hu] with v hv
      exact complexClusterCutoff_eq_one_of_forall_norm_ge z hM fun l ↦ (hv l).le
    simp [hev_u.fderiv_eq]
  ext m
  rw [iteratedFDeriv_two_apply, hfd_ev.fderiv_eq]
  simp

end ComplexClusterCutoff

end MeasureTheory
