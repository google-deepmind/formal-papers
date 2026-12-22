module

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Dahlquist
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Backward Differentiation Formulas: Order, $G$-Stability, and Zero-Instability of $\mathrm{BDF}7$

Concrete analysis of the Backward Differentiation Formulas ($\mathrm{BDF}k$) and Forward Euler:
normalized realizations $\mathrm{BDF}1$–$\mathrm{BDF}3$ and $\mathrm{BDF}7$, exact consistency
orders and leading error constants, Dahlquist's Hilbert-space $G$-norm identity and nonlinear
dissipative stability of $\mathrm{BDF}1$ and $\mathrm{BDF}2$, zero-stability and multistep
$A$-stability of $\mathrm{BDF}1$–$\mathrm{BDF}2$, zero-stability and failure of $A$-stability for
$\mathrm{BDF}3$, and zero-instability of $\mathrm{BDF}7$ via Rouché's theorem.

## Main declarations

- `LinearMultistep.bdfUnnormRho`, `LinearMultistep.bdfUnnormRho_def`, `LinearMultistep.bdf1`,
  `LinearMultistep.bdf2`, `LinearMultistep.bdf3`, `LinearMultistep.bdf7`,
  `LinearMultistep.forwardEuler`: unnormalized $\mathrm{BDF}k$ generating polynomials and concrete
  multistep methods.
- `LinearMultistep.isConsistentOfOrder_bdf1`, `LinearMultistep.errorConstant_two_bdf1`,
  `LinearMultistep.isConsistentOfOrder_bdf2`, `LinearMultistep.errorConstant_three_bdf2`,
  `LinearMultistep.isConsistentOfOrder_bdf3`, `LinearMultistep.errorConstant_four_bdf3`:
  order-$k$ consistency and exact leading error constants.
- `LinearMultistep.bdf2GNorm`, `LinearMultistep.bdf2_g_identity`,
  `LinearMultistep.bdf1_dissipative_contractive`, `LinearMultistep.bdf2_dissipative_g_stable`:
  Hilbert-space $G$-stability identity and dissipative contractivity.
- `LinearMultistep.isZeroStable_bdf1`, `LinearMultistep.isMultistepAStable_bdf1`,
  `LinearMultistep.isZeroStable_bdf2`, `LinearMultistep.isMultistepAStable_bdf2`,
  `LinearMultistep.isZeroStable_bdf3`, `LinearMultistep.not_isMultistepAStable_bdf3`,
  `LinearMultistep.exists_root_norm_gt_one_bdfUnnormRho_seven`,
  `LinearMultistep.not_satisfiesDahlquistRootCondition_bdfUnnormRho_seven`,
  `LinearMultistep.not_isZeroStable_bdf7`: linear stability classification and $\mathrm{BDF}7$
  zero-instability.

## References

* Yongyong Cai, Jingrun Chen, Cheng Wang, Changjian Xie, *Convergence Analysis of A Second-order
  Accurate, Linear Numerical Scheme for The Landau-Lifshitz Equation with Large Damping
  Parameters*, arXiv:2111.07537 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial

namespace LinearMultistep

section BackwardDifferentiationFormulas

/-- Unnormalized $k$-step Backward Differentiation Formula ($\mathrm{BDF}k$) polynomial
$\tilde{\rho}_k(\zeta) = \sum_{m=1}^k \frac{1}{m} \zeta^{k-m}(\zeta - 1)^m$. -/
noncomputable def bdfUnnormRho (k : ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.Icc 1 k, C (1 / (m : ℝ)) * X ^ (k - m) * (X - 1) ^ m

/-- Definitional unfolding of `bdfUnnormRho`. -/
lemma bdfUnnormRho_def (k : ℕ) :
    bdfUnnormRho k = ∑ m ∈ Finset.Icc 1 k, C (1 / (m : ℝ)) * X ^ (k - m) * (X - 1) ^ m := rfl

/-- Normalized $1$-step Backward Differentiation Formula ($\mathrm{BDF}1$ / Backward Euler). -/
def bdf1 : LinearMultistep 1 := ⟨![-1, 1], ![0, 1]⟩

/-- Normalized $2$-step Backward Differentiation Formula ($\mathrm{BDF}2$). -/
noncomputable def bdf2 : LinearMultistep 2 := ⟨![1 / 3, -4 / 3, 1], ![0, 0, 2 / 3]⟩

/-- Normalized $3$-step Backward Differentiation Formula ($\mathrm{BDF}3$). -/
noncomputable def bdf3 : LinearMultistep 3 :=
  ⟨![-2 / 11, 9 / 11, -18 / 11, 1], ![0, 0, 0, 6 / 11]⟩

/-- Normalized $7$-step Backward Differentiation Formula ($\mathrm{BDF}7$). -/
noncomputable def bdf7 : LinearMultistep 7 :=
  ⟨![-20 / 363, 490 / 1089, -196 / 121, 1225 / 363, -4900 / 1089, 490 / 121, -980 / 363, 1],
   ![0, 0, 0, 0, 0, 0, 0, 140 / 363]⟩

/-- Normalized $1$-step Forward Euler method ($\rho(\zeta) = \zeta - 1$, $\sigma(\zeta) = 1$). -/
def forwardEuler : LinearMultistep 1 := ⟨![-1, 1], ![1, 0]⟩

/-- The $1$-step Forward Euler method is normalized ($\alpha_1 = 1$). -/
lemma isNormalized_forwardEuler : forwardEuler.IsNormalized := rfl

/-- The $1$-step Forward Euler method is explicit ($\beta_1 = 0$). -/
lemma isExplicit_forwardEuler : forwardEuler.IsExplicit := rfl

/-- Normalized $\mathrm{BDF}1$ is implicit ($\beta_1 = 1 \ne 0$). -/
lemma not_isExplicit_bdf1 : ¬ bdf1.IsExplicit := by simp [bdf1]

/-- Normalized $\mathrm{BDF}1$ satisfies $\alpha_1 = 1$. -/
lemma isNormalized_bdf1 : bdf1.IsNormalized := rfl

/-- Normalized $\mathrm{BDF}2$ satisfies $\alpha_2 = 1$. -/
lemma isNormalized_bdf2 : bdf2.IsNormalized := rfl

/-- Normalized $\mathrm{BDF}3$ satisfies $\alpha_3 = 1$. -/
lemma isNormalized_bdf3 : bdf3.IsNormalized := rfl

/-- Normalized $\mathrm{BDF}7$ satisfies $\alpha_7 = 1$. -/
lemma isNormalized_bdf7 : bdf7.IsNormalized := rfl

/-- Normalized $\mathrm{BDF}1$ is consistent of order $1$. -/
theorem isConsistentOfOrder_bdf1 : bdf1.IsConsistentOfOrder 1 := fun q hq ↦ by
  interval_cases q <;> simp [bdf1, Fin.sum_univ_two, Nat.factorial]

/-- Normalized $\mathrm{BDF}1$ has second error constant $C_2(\mathrm{BDF}1) = -\frac{1}{2}$. -/
theorem errorConstant_two_bdf1 : bdf1.errorConstant 2 = -1 / 2 := by
  simp [bdf1, Fin.sum_univ_two, Nat.factorial]; norm_num

/-- Normalized $\mathrm{BDF}2$ is consistent of order $2$. -/
theorem isConsistentOfOrder_bdf2 : bdf2.IsConsistentOfOrder 2 := fun q hq ↦ by
  interval_cases q <;> (simp [bdf2, Fin.sum_univ_three, Nat.factorial]; norm_num)

/-- Normalized $\mathrm{BDF}2$ has third error constant $C_3(\mathrm{BDF}2) = -\frac{2}{9}$. -/
theorem errorConstant_three_bdf2 : bdf2.errorConstant 3 = -2 / 9 := by
  simp [bdf2, Fin.sum_univ_three, Nat.factorial]; norm_num

/-- Normalized $\mathrm{BDF}3$ is consistent of order $3$. -/
theorem isConsistentOfOrder_bdf3 : bdf3.IsConsistentOfOrder 3 := fun q hq ↦ by
  interval_cases q <;> (simp [bdf3, Fin.sum_univ_four, Nat.factorial]; norm_num)

/-- Normalized $\mathrm{BDF}3$ has fourth error constant $C_4(\mathrm{BDF}3) = -\frac{3}{22}$. -/
theorem errorConstant_four_bdf3 : bdf3.errorConstant 4 = -3 / 22 := by
  simp [bdf3, Fin.sum_univ_four, Nat.factorial]; norm_num

/-- Dahlquist's positive-definite $2$-step $G$-norm functional
$\mathcal{G}(u, v) = \frac{1}{4}\|u\|^2 + \frac{1}{4}\|2 u - v\|^2$. -/
noncomputable def bdf2GNorm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (u v : H) : ℝ :=
  (1 / 4 : ℝ) * ‖u‖ ^ 2 + (1 / 4 : ℝ) * ‖(2 : ℝ) • u - v‖ ^ 2

/-- Definitional unfolding of `bdf2GNorm`. -/
lemma bdf2GNorm_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (u v : H) :
    bdf2GNorm u v =
      (1 / 4 : ℝ) * ‖u‖ ^ 2 + (1 / 4 : ℝ) * ‖(2 : ℝ) • u - v‖ ^ 2 := rfl

/-- Dahlquist's $2$-step $G$-norm functional is non-negative. -/
@[simp] lemma bdf2GNorm_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (u v : H) :
    0 ≤ bdf2GNorm u v := by dsimp [bdf2GNorm]; positivity

/-- Positive-definiteness of `bdf2GNorm`: $\mathcal{G}(u, v) = 0 \iff u = 0 \land v = 0$. -/
@[simp, grind =] lemma bdf2GNorm_eq_zero_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u v : H} : bdf2GNorm u v = 0 ↔ u = 0 ∧ v = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ by simp [bdf2GNorm, hu, hv]⟩
  dsimp [bdf2GNorm] at h
  have hu : u = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖(2 : ℝ) • u - v‖]
  have hsub : (2 : ℝ) • u - v = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖(2 : ℝ) • u - v‖]
  rw [hu, smul_zero, zero_sub, neg_eq_zero] at hsub; exact ⟨hu, hsub⟩

/-- Exact Hilbert-space $G$-stability algebraic identity for $\mathrm{BDF}2$:
$\langle \frac{3}{2} a - 2 b + \frac{1}{2} c, a \rangle = \mathcal{G}(a, b) - \mathcal{G}(b, c) +
\frac{1}{4}\|a - 2 b + c\|^2$. -/
theorem bdf2_g_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a b c : H) :
    inner ℝ ((3 / 2 : ℝ) • a - (2 : ℝ) • b + (1 / 2 : ℝ) • c) a =
      bdf2GNorm a b - bdf2GNorm b c + (1 / 4 : ℝ) * ‖a - (2 : ℝ) • b + c‖ ^ 2 := by
  simp only [bdf2GNorm, norm_sub_sq_real, norm_add_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real, real_inner_comm b a, real_inner_comm c a]
  norm_num; ring

/-- Nonlinear Hilbert-space dissipative contractivity of $\mathrm{BDF}1$. -/
theorem bdf1_dissipative_contractive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → H} (hdiss : ∀ u v : H, inner ℝ (f u - f v) (u - v) ≤ 0)
    {h : ℝ} (hh : 0 ≤ h) {y0 y1 z0 z1 : H}
    (hy : y1 - y0 = h • f y1) (hz : z1 - z0 = h • f z1) :
    ‖y1 - z1‖ ≤ ‖y0 - z0‖ := by
  let d1 := y1 - z1; let d0 := y0 - z0
  have hinner : inner ℝ (d1 - d0) d1 ≤ 0 := by
    rw [show d1 - d0 = h • (f y1 - f z1) by rw [smul_sub, ← hy, ← hz]; dsimp [d1, d0]; abel,
        inner_smul_left, RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos hh (hdiss y1 z1)
  have hsub := norm_sub_sq_real d1 d0
  simp only [sq, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm d0 d1] at hsub hinner
  have hsq : ‖d1‖ ^ 2 ≤ ‖d0‖ ^ 2 := by
    have h0 : 0 ≤ ‖d1 - d0‖ * ‖d1 - d0‖ := mul_self_nonneg _; nlinarith
  nlinarith [norm_nonneg d1, norm_nonneg d0]

/-- Nonlinear Hilbert-space $G$-stability of $\mathrm{BDF}2$. -/
theorem bdf2_dissipative_g_stable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → H} (hdiss : ∀ u v : H, inner ℝ (f u - f v) (u - v) ≤ 0)
    {h : ℝ} (hh : 0 ≤ h) {y0 y1 y2 z0 z1 z2 : H}
    (hy : (3 / 2 : ℝ) • y2 - (2 : ℝ) • y1 + (1 / 2 : ℝ) • y0 = h • f y2)
    (hz : (3 / 2 : ℝ) • z2 - (2 : ℝ) • z1 + (1 / 2 : ℝ) • z0 = h • f z2) :
    bdf2GNorm (y2 - z2) (y1 - z1) ≤ bdf2GNorm (y1 - z1) (y0 - z0) := by
  let d2 := y2 - z2; let d1 := y1 - z1; let d0 := y0 - z0
  have hid := bdf2_g_identity d2 d1 d0
  rw [show (3 / 2 : ℝ) • d2 - (2 : ℝ) • d1 + (1 / 2 : ℝ) • d0 = h • (f y2 - f z2) by
        calc (3 / 2 : ℝ) • d2 - (2 : ℝ) • d1 + (1 / 2 : ℝ) • d0
            = ((3 / 2 : ℝ) • y2 - (2 : ℝ) • y1 + (1 / 2 : ℝ) • y0) -
                ((3 / 2 : ℝ) • z2 - (2 : ℝ) • z1 + (1 / 2 : ℝ) • z0) := by
              dsimp [d2, d1, d0]; simp only [smul_sub]; abel
          _ = h • (f y2 - f z2) := by rw [hy, hz, smul_sub],
      inner_smul_left, RCLike.conj_to_real] at hid
  linarith [mul_nonpos_of_nonneg_of_nonpos hh (hdiss y2 z2),
    sq_nonneg ‖d2 - (2 : ℝ) • d1 + d0‖]

private lemma aeval_rhoPoly_bdf1 (ζ : ℂ) : aeval ζ bdf1.rhoPoly = ζ - 1 := by
  simp [rhoPoly_def, bdf1, Fin.sum_univ_two]; ring

private lemma aeval_sigmaPoly_bdf1 (ζ : ℂ) : aeval ζ bdf1.sigmaPoly = ζ := by
  simp [sigmaPoly_def, bdf1, Fin.sum_univ_two]

private lemma aeval_rhoPoly_bdf2 (ζ : ℂ) : aeval ζ bdf2.rhoPoly = (ζ - 1) * (ζ - 1 / 3) := by
  simp [rhoPoly_def, bdf2, Fin.sum_univ_three, Complex.real_smul,
    Algebra.algebraMap_eq_smul_one]; ring

private lemma aeval_sigmaPoly_bdf2 (ζ : ℂ) :
    aeval ζ bdf2.sigmaPoly = (2 / 3 : ℂ) * ζ ^ 2 := by
  simp [sigmaPoly_def, bdf2, Fin.sum_univ_three, Complex.real_smul,
    Algebra.algebraMap_eq_smul_one]

private lemma aeval_rhoPoly_bdf3 (ζ : ℂ) :
    aeval ζ bdf3.rhoPoly = (1 / 11 : ℂ) * (ζ - 1) * (11 * ζ ^ 2 - 7 * ζ + 2) := by
  simp [rhoPoly_def, bdf3, Fin.sum_univ_four, Complex.real_smul,
    Algebra.algebraMap_eq_smul_one]; ring

private lemma aeval_sigmaPoly_bdf3 (ζ : ℂ) :
    aeval ζ bdf3.sigmaPoly = (6 / 11 : ℂ) * ζ ^ 3 := by
  simp [sigmaPoly_def, bdf3, Fin.sum_univ_four, Complex.real_smul,
    Algebra.algebraMap_eq_smul_one]

/-- Normalized $\mathrm{BDF}1$ is zero-stable. -/
theorem isZeroStable_bdf1 : bdf1.IsZeroStable := by
  rw [isZeroStable_iff_satisfiesDahlquistRootCondition (by decide) isNormalized_bdf1]
  intro ζ hζ; rw [aeval_rhoPoly_bdf1] at hζ; rcases sub_eq_zero.mp hζ with rfl
  exact ⟨by simp, fun _ ↦ by simp [rhoPoly_def, bdf1, Fin.sum_univ_two, derivative_add]⟩

/-- Normalized $\mathrm{BDF}1$ is multistep $A$-stable. -/
theorem isMultistepAStable_bdf1 : bdf1.IsMultistepAStable := by
  intro q hq; refine ⟨fun h0 ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have hre := congr_arg Complex.re h0; simp [bdf1] at hre; linarith
  · rw [eval_stabilityPoly, aeval_rhoPoly_bdf1, aeval_sigmaPoly_bdf1] at hζ
    have hζ_eq : ζ = (1 - q)⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination hζ)
    rw [hζ_eq, norm_inv]
    exact inv_lt_one_of_one_lt₀ <| lt_of_lt_of_le (by simp; linarith : 1 < (1 - q).re)
      (Complex.re_le_norm (1 - q))

/-- Normalized $\mathrm{BDF}2$ is zero-stable. -/
theorem isZeroStable_bdf2 : bdf2.IsZeroStable := by
  rw [isZeroStable_iff_satisfiesDahlquistRootCondition (by decide) isNormalized_bdf2]
  intro ζ hζ; rw [aeval_rhoPoly_bdf2] at hζ
  have hderiv : aeval ζ bdf2.rhoPoly.derivative = 2 * ζ - 4 / 3 := by
    simp [rhoPoly_def, bdf2, Fin.sum_univ_three, derivative_add,
      Complex.real_smul, Algebra.algebraMap_eq_smul_one]; ring
  rcases mul_eq_zero.mp hζ with h1 | h3
  · rcases sub_eq_zero.mp h1 with rfl
    refine ⟨by simp, fun _ h0 ↦ ?_⟩
    rw [hderiv] at h0; have := congr_arg Complex.re h0; norm_num at this
  · rcases sub_eq_zero.mp h3 with rfl; exact ⟨by norm_num, fun h1 ↦ by norm_num at h1⟩

/-- Normalized $\mathrm{BDF}2$ is multistep $A$-stable. -/
theorem isMultistepAStable_bdf2 : bdf2.IsMultistepAStable := by
  intro q hq; refine ⟨fun h0 ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have hre := congr_arg Complex.re h0; simp [bdf2] at hre; linarith
  · by_contra! hge1
    rw [eval_stabilityPoly, aeval_rhoPoly_bdf2, aeval_sigmaPoly_bdf2] at hζ
    have hid := bdf2_g_identity (ζ ^ 2) ζ (1 : ℂ)
    rw [show (3 / 2 : ℝ) • ζ ^ 2 - (2 : ℝ) • ζ + (1 / 2 : ℝ) • (1 : ℂ) =
          q * ζ ^ 2 by
          simp only [Complex.real_smul]; push_cast
          linear_combination (3 / 2 : ℂ) * hζ,
        Complex.inner, show ζ ^ 2 * starRingEnd ℂ (q * ζ ^ 2) = starRingEnd ℂ q *
          ((‖ζ‖ ^ 4 : ℝ) : ℂ) by
          rw [map_mul, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow,
            ← pow_mul],
        Complex.mul_re, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        show bdf2GNorm (ζ ^ 2) ζ = ‖ζ‖ ^ 2 * bdf2GNorm ζ (1 : ℂ) by
          dsimp [bdf2GNorm]; rw [show 2 * ζ ^ 2 - ζ = ζ * (2 * ζ - 1) by ring,
            norm_pow, norm_mul, mul_pow, ← pow_mul]; ring]
      at hid
    have hdiff0 : 0 ≤ (‖ζ‖ ^ 2 - 1) * bdf2GNorm ζ (1 : ℂ) :=
      mul_nonneg (by nlinarith) (bdf2GNorm_nonneg _ _)
    have hpos4 : 0 < ‖ζ‖ ^ 4 := by positivity
    nlinarith [sq_nonneg ‖ζ ^ 2 - (2 : ℝ) • ζ + 1‖]

private lemma complex_norm_le_of_sq_le {z : ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hsq : z.re ^ 2 + z.im ^ 2 ≤ B ^ 2) : ‖z‖ ≤ B := by
  rw [← Real.sqrt_sq hB, Complex.norm_def]
  exact Real.sqrt_le_sqrt (by simpa [Complex.normSq_apply, sq] using hsq)

private lemma complex_le_norm_of_le_sq {z : ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hsq : B ^ 2 ≤ z.re ^ 2 + z.im ^ 2) : B ≤ ‖z‖ := by
  rw [← Real.sqrt_sq hB, Complex.norm_def]
  exact Real.sqrt_le_sqrt (by simpa [Complex.normSq_apply, sq] using hsq)

/-- Normalized $\mathrm{BDF}3$ is zero-stable. -/
theorem isZeroStable_bdf3 : bdf3.IsZeroStable := by
  rw [isZeroStable_iff_satisfiesDahlquistRootCondition (by decide) isNormalized_bdf3]
  intro ζ hζ; rw [aeval_rhoPoly_bdf3] at hζ
  have hderiv : aeval ζ bdf3.rhoPoly.derivative = 3 * ζ ^ 2 - (36 / 11 : ℂ) * ζ + 9 / 11 := by
    simp [rhoPoly_def, bdf3, Fin.sum_univ_four, derivative_add,
      Complex.real_smul, Algebra.algebraMap_eq_smul_one]; ring
  rcases mul_eq_zero.mp hζ with h1 | hquad
  · rcases mul_eq_zero.mp h1 with hc | hlin
    · exfalso; have := congr_arg Complex.re hc; norm_num at this
    · rcases sub_eq_zero.mp hlin with rfl; refine ⟨by simp, fun _ h0 ↦ ?_⟩
      rw [hderiv] at h0; have := congr_arg Complex.re h0; norm_num at this
  · have hlt1 : ‖ζ‖ < 1 := by
      have hre := congr_arg Complex.re hquad; have him := congr_arg Complex.im hquad
      simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.add_im, Complex.sub_im, Complex.mul_im] at hre him; norm_num at hre him
      have hre_val : ζ.re = 7 / 22 := by
        by_cases him0 : ζ.im = 0
        · exfalso; rw [him0, mul_zero, sub_zero] at hre; nlinarith [sq_nonneg (11 * ζ.re - 7 / 2)]
        · have hre0 : 22 * ζ.re - 7 = 0 :=
            (mul_eq_zero.mp (by linarith : ζ.im * (22 * ζ.re - 7) = 0)).resolve_left him0
          linarith
      have hsq_eq : ζ.re ^ 2 + ζ.im ^ 2 = 2 / 11 := by rw [hre_val] at hre ⊢; linarith
      linarith [complex_norm_le_of_sq_le (z := ζ) (B := 1 / 2) (by norm_num) (by linarith)]
    exact ⟨hlt1.le, fun h1 ↦ absurd h1 hlt1.ne⟩

/-- Normalized $\mathrm{BDF}3$ fails multistep $A$-stability (witnessed at
$\zeta_* = e^{i \pi / 3}$ and $q_* = -\frac{1}{12} + i\frac{3\sqrt{3}}{4}$). -/
theorem not_isMultistepAStable_bdf3 : ¬ bdf3.IsMultistepAStable := by
  intro hast
  let ζ : ℂ := Complex.exp (Complex.I * Real.pi / 3)
  let q : ℂ := -1 / 12 + Complex.I * (3 * Real.sqrt 3 / 4)
  have hq_re : q.re < 0 := by simp [q]; norm_num
  have hexp : ζ = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    dsimp [ζ]; congr 1; push_cast; ring
  have hζ_norm : ‖ζ‖ = 1 := hexp ▸ Complex.norm_exp_ofReal_mul_I (Real.pi / 3)
  have hζ_val : ζ = 1 / 2 + Complex.I * (Real.sqrt 3 / 2) := by
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
  have hpi0 : (bdf3.stabilityPoly q).eval ζ = 0 := by
    rw [eval_stabilityPoly, aeval_rhoPoly_bdf3, aeval_sigmaPoly_bdf3, hζ_val]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext <;> simp [q, pow_succ]
    · linear_combination (-9 / 176 * Real.sqrt 3 ^ 2 + 3 / 176) * hsq3
    · linear_combination (2 / 88 * Real.sqrt 3) * hsq3
  linarith [(hast q hq_re).2 ζ hpi0]

private noncomputable def bdfAuxPoly7 (w : ℂ) : ℂ :=
  w + w ^ 2 / 2 + w ^ 3 / 3 + w ^ 4 / 4 + w ^ 5 / 5 + w ^ 6 / 6 + w ^ 7 / 7

private lemma bdfUnnormRho7_relation {w : ℂ} (hw : w ≠ 1) :
    aeval ((1 - w)⁻¹ : ℂ) (bdfUnnormRho 7) = ((1 - w)⁻¹ : ℂ) ^ 7 * bdfAuxPoly7 w := by
  let ζ : ℂ := (1 - w)⁻¹
  have h1mw : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hζsub1 : ζ - 1 = ζ * w := by dsimp [ζ]; field_simp [h1mw]; ring
  have hsum : bdfAuxPoly7 w = ∑ m ∈ Finset.range 7, w ^ (m + 1) / ((m + 1 : ℕ) : ℂ) := by
    simp [Finset.sum_range_succ, bdfAuxPoly7]; ring
  have hset :
      Finset.Icc (1 : ℕ) 7 = (Finset.range 7).map ⟨(· + 1), add_left_injective 1⟩ := by
    decide
  change aeval ζ (bdfUnnormRho 7) = ζ ^ 7 * bdfAuxPoly7 w
  rw [hsum, bdfUnnormRho, hset, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, map_sum, map_mul, aeval_C, Complex.real_smul,
    Algebra.algebraMap_eq_smul_one, map_pow, aeval_X, map_sub, map_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hζsub1, mul_pow, show (((1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * 1) =
    (1 : ℂ) / ((m + 1 : ℕ) : ℂ) by push_cast; ring]
  calc (1 / ((m + 1 : ℕ) : ℂ)) * ζ ^ (7 - (m + 1)) * (ζ ^ (m + 1) * w ^ (m + 1))
      = (ζ ^ (7 - (m + 1)) * ζ ^ (m + 1)) * (w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := by ring
    _ = ζ ^ 7 * (w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := by
        rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hm)]

/-- Unnormalized $\mathrm{BDF}7$ polynomial $\tilde{\rho}_7$ has a complex root strictly outside
the closed unit disk ($|\zeta_*| > 1$), proved via Rouché's theorem on $|w - w_1| \le 1/50$. -/
theorem exists_root_norm_gt_one_bdfUnnormRho_seven :
    ∃ ζ : ℂ, 1 < ‖ζ‖ ∧ aeval ζ (bdfUnnormRho 7) = 0 := by
  let w0 : ℂ := 1 + Complex.I; let p0 : ℂ := (-34 - 64 * Complex.I) / 105
  let p1 : ℂ := -8 - 7 * Complex.I; let w1 : ℂ := w0 - p0 / p1
  let r : ℝ := 1 / 50; let L : ℂ → ℂ := fun w ↦ p1 * (w - w1)
  have hp1_ne : p1 ≠ 0 := fun h ↦ by have hre := congr_arg Complex.re h; norm_num [p1] at hre
  have hw1_sub_w0 : w1 - w0 = (-720 - 274 * Complex.I) / 11865 := by
    dsimp [w1]; rw [sub_sub_cancel_left, ← neg_div, div_eq_iff hp1_ne]
    apply Complex.ext <;> simp [p0, p1] <;> norm_num
  have hdist_w1_w0 : ‖w1 - w0‖ ≤ 13 / 200 := by
    rw [hw1_sub_w0]
    exact complex_norm_le_of_sq_le (by norm_num) (by simp [div_eq_mul_inv]; norm_num)
  have hdist_w1_one : ‖w1 - 1‖ ≤ 49 / 50 := by
    rw [show w1 - 1 = (-720 + 11591 * Complex.I) / 11865 by
      calc w1 - 1 = (w1 - w0) + Complex.I := by dsimp [w0]; ring
        _ = _ := by rw [hw1_sub_w0]; ring]
    exact complex_norm_le_of_sq_le (by norm_num) (by simp [div_eq_mul_inv]; norm_num)
  have hTaylor : ∀ w : ℂ, bdfAuxPoly7 w - L w =
      ((-49 / 2 : ℂ) - 4 * Complex.I) * (w - w0) ^ 2 +
      ((-76 / 3 : ℂ) + (35 / 3 : ℂ) * Complex.I) * (w - w0) ^ 3 +
      ((-35 / 4 : ℂ) + 16 * Complex.I) * (w - w0) ^ 4 +
      ((6 / 5 : ℂ) + 7 * Complex.I) * (w - w0) ^ 5 +
      ((7 / 6 : ℂ) + Complex.I) * (w - w0) ^ 6 + (1 / 7 : ℂ) * (w - w0) ^ 7 := fun w ↦ by
    rw [show L w = p0 + p1 * (w - w0) by dsimp [L, w1]; field_simp [hp1_ne]; ring,
        show bdfAuxPoly7 w = bdfAuxPoly7 (1 + Complex.I + (w - w0)) by congr 1; dsimp [w0]; ring]
    set h : ℂ := w - w0; apply Complex.ext <;> (simp [bdfAuxPoly7, p0, p1, pow_succ]; ring)
  have hSphere : ∀ z ∈ Metric.sphere w1 r, ‖L z - bdfAuxPoly7 z‖ < ‖L z‖ := by
    intro z hz
    have hzr : ‖z - w1‖ = 1 / 50 := by simpa [mem_sphere_iff_norm, r] using hz
    have hzw0 : ‖z - w0‖ ≤ 17 / 200 := by
      calc ‖z - w0‖ = ‖(z - w1) + (w1 - w0)‖ := by ring_nf
        _ ≤ 17 / 200 := (norm_add_le _ _).trans (by rw [hzr]; linarith)
    have hp1_lo : (53 / 5 : ℝ) ≤ ‖p1‖ :=
      complex_le_norm_of_le_sq (by norm_num) (by simp [p1]; norm_num)
    have hL_lo : (53 / 250 : ℝ) ≤ ‖L z‖ := by dsimp [L]; rw [norm_mul, hzr]; nlinarith
    have hterm : ∀ (c : ℂ) (B : ℝ) (m : ℕ), 0 ≤ B → c.re ^ 2 + c.im ^ 2 ≤ B ^ 2 →
        ‖c * (z - w0) ^ m‖ ≤ B * (17 / 200 : ℝ) ^ m := fun c B m hB hsq ↦ by
      rw [norm_mul, norm_pow]; exact mul_le_mul (complex_norm_le_of_sq_le hB hsq)
        (pow_le_pow_left₀ (norm_nonneg _) hzw0 m) (by positivity) hB
    rw [norm_sub_rev, hTaylor z]
    have htri := (norm_add_le _ _).trans <| add_le_add
      ((norm_add_le _ _).trans <| add_le_add
        ((norm_add_le _ _).trans <| add_le_add
          ((norm_add_le _ _).trans <| add_le_add
            ((norm_add_le _ _).trans <| add_le_add
              (hterm ((-49 / 2 : ℂ) - 4 * Complex.I) 25 2 (by norm_num) (by simp; norm_num))
              (hterm ((-76 / 3 : ℂ) + (35 / 3 : ℂ) * Complex.I) 28 3
                (by norm_num) (by simp; norm_num)))
            (hterm ((-35 / 4 : ℂ) + 16 * Complex.I) 19 4 (by norm_num) (by simp; norm_num)))
          (hterm ((6 / 5 : ℂ) + 7 * Complex.I) 8 5 (by norm_num) (by simp; norm_num)))
        (hterm ((7 / 6 : ℂ) + Complex.I) 2 6 (by norm_num) (by simp; norm_num)))
      (hterm (1 / 7 : ℂ) 1 7 (by norm_num) (by norm_num))
    exact htri.trans_lt ((by norm_num :
      25 * (17 / 200 : ℝ) ^ 2 + 28 * (17 / 200 : ℝ) ^ 3 + 19 * (17 / 200 : ℝ) ^ 4 +
        8 * (17 / 200 : ℝ) ^ 5 + 2 * (17 / 200 : ℝ) ^ 6 + 1 * (17 / 200 : ℝ) ^ 7 <
          53 / 250).trans_le hL_lo)
  obtain ⟨w_star, hw_ball, hw_zero⟩ :=
    (TauCeti.rouche_exists_eq_zero_iff (by fun_prop) (by unfold bdfAuxPoly7; fun_prop) hSphere).mp
      ⟨w1, Metric.mem_ball_self (by norm_num [r]), by simp [L]⟩
  have hw_lt : ‖w_star - 1‖ < 1 := by
    have h1 : ‖w_star - w1‖ < 1 / 50 := by
      simpa [Metric.mem_ball, dist_eq_norm, r] using hw_ball
    calc ‖w_star - 1‖ = ‖(w_star - w1) + (w1 - 1)‖ := by ring_nf
      _ < 1 := (norm_add_le _ _).trans_lt (by linarith)
  have hw_ne1 : w_star ≠ 1 := fun hw1 ↦ by
    rw [hw1] at hw_zero; have hre := congr_arg Complex.re hw_zero
    simp [bdfAuxPoly7] at hre; norm_num at hre
  refine ⟨(1 - w_star)⁻¹, ?_, by rw [bdfUnnormRho7_relation hw_ne1, hw_zero, mul_zero]⟩
  rw [norm_inv, norm_sub_rev]
  exact (one_lt_inv₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne1))).mpr hw_lt

/-- Unnormalized $\mathrm{BDF}7$ polynomial $\tilde{\rho}_7$ violates Dahlquist's root condition. -/
theorem not_satisfiesDahlquistRootCondition_bdfUnnormRho_seven :
    ¬ SatisfiesDahlquistRootCondition (bdfUnnormRho 7) := fun hcond ↦ by
  obtain ⟨ζ, hgt, h0⟩ := exists_root_norm_gt_one_bdfUnnormRho_seven
  exact not_le_of_gt hgt (hcond ζ h0).1

private lemma aeval_bdf7_rhoPoly_eq (ζ : ℂ) :
    aeval ζ bdf7.rhoPoly = (140 / 363 : ℂ) * aeval ζ (bdfUnnormRho 7) := by
  have hset :
      Finset.Icc (1 : ℕ) 7 = (Finset.range 7).map ⟨(· + 1), add_left_injective 1⟩ := by
    decide
  rw [bdfUnnormRho, hset, Finset.sum_map, rhoPoly_def, Fin.sum_univ_eight]
  simp only [Function.Embedding.coeFn_mk, Finset.sum_range_succ, Finset.sum_range_zero, bdf7,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
    Fin.val_one, Fin.val_two, show ((3 : Fin 8) : ℕ) = 3 from rfl,
    show ((4 : Fin 8) : ℕ) = 4 from rfl, show ((5 : Fin 8) : ℕ) = 5 from rfl,
    show ((6 : Fin 8) : ℕ) = 6 from rfl, show ((7 : Fin 8) : ℕ) = 7 from rfl,
    map_add, map_mul, map_sub, map_pow, map_one, map_zero, aeval_C, aeval_X,
    Complex.real_smul, Algebra.algebraMap_eq_smul_one]
  push_cast; ring

/-- Normalized $\mathrm{BDF}7$ is zero-unstable ($\neg\,\mathrm{IsZeroStable}\,\mathrm{bdf7}$). -/
theorem not_isZeroStable_bdf7 : ¬ bdf7.IsZeroStable := by
  rw [isZeroStable_iff_satisfiesDahlquistRootCondition (by decide) isNormalized_bdf7]
  intro hcond; obtain ⟨ζ, hgt, h0⟩ := exists_root_norm_gt_one_bdfUnnormRho_seven
  exact not_le_of_gt hgt (hcond ζ (by rw [aeval_bdf7_rhoPoly_eq, h0, mul_zero])).1

end BackwardDifferentiationFormulas

end LinearMultistep
