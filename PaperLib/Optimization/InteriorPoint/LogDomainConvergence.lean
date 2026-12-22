module

public import PaperLib.Optimization.InteriorPoint.LogCentralPath

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Global Convergence and Finite Termination of the Guarded Longstep LDIPM

Convergence analysis and finite termination of the guarded longstep log-domain interior-point
method (LDIPM) for inequality-constrained convex quadratic programs on canonical `Matrix` carriers:

- Pointwise scalar descent inequality `Optimization.InteriorPoint.coshPotential_damped_step_le`
  and damped Newton central-path potential contraction
  `Optimization.InteriorPoint.centralPathPotential_damped_newton_le`.
- Euclidean and $\ell_\infty$ norm bounds on the constant Newton direction component
  `Optimization.InteriorPoint.sum_sq_logDomainNewtonDirConst_le` and
  `Optimization.InteriorPoint.norm_logDomainNewtonDirConst_le`, together with the guaranteed
  $\eta$-reduction ratio `Optimization.InteriorPoint.longstepDropRatio` and
  `Optimization.InteriorPoint.exists_le_mul_norm_logDomainNewtonDir_le_one`.
- Explicit zero-floor counterexample
  `Optimization.InteriorPoint.longstepStep_eq_zero_counterexample`
  showing that the unguarded `Optimization.InteriorPoint.longstepStep` can collapse $\eta$ to $0$
  in a single step.
- Guarded longstep update `Optimization.InteriorPoint.longstepGuardedStep`, trajectory
  `Optimization.InteriorPoint.longstepGuardedIter`, stopping-time selector
  `Optimization.InteriorPoint.longstepGuardedStopIter`, global finite termination theorem
  `Optimization.InteriorPoint.longstepGuardedIter_terminates`, and constructive output guarantee
  `Optimization.InteriorPoint.longstepGuardedStopIter_spec`.

All results are proved under standard Lean axioms.

## References

* Jordan Leung, Frank Permenter, Ilya V. Kolmanovsky, *A Computationally Governed Log-domain
  Interior-point Method for Model Predictive Control*, arXiv:2205.05648 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter
open scoped Topology Matrix

namespace Optimization.InteriorPoint

/-! ### 1. Damped Newton Potential Contraction at Fixed $\eta$ -/

section PotentialContraction

variable {ιp ιm : Type*}

private theorem exp_le_one_add_three_quarters_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + (3 / 4 : ℝ) * u ^ 2 := by
  have hB := Real.exp_bound' hu0 hu1 (n := 2) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hB
  norm_num at hB
  linarith

private theorem exp_neg_le_one_sub_add_half_sq {u : ℝ} (hu0 : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + (1 / 2 : ℝ) * u ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ 1 - x + (1 / 2 : ℝ) * x ^ 2 - Real.exp (-x)
  have hgDeriv : ∀ x : ℝ, HasDerivAt g (-1 + x + Real.exp (-x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x x := by
      simpa [mul_assoc] using (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).scomp x (hasDerivAt_neg x)
    convert (h1.add h2).sub h3 using 1
    ring
  have hgMono : Monotone g :=
    monotone_of_deriv_nonneg (fun x ↦ (hgDeriv x).differentiableAt) fun x ↦ by
      rw [(hgDeriv x).deriv]
      linarith [Real.add_one_le_exp (-x)]
  have h0 : g 0 = 0 := by simp [g]
  have hLe := hgMono hu0
  simp only [g, h0] at hLe
  linarith

private theorem poly_lb_small_t {t u : ℝ} (ht0 : 0 < t) (htSmall : t ≤ 3 / 5)
    (hu0 : 0 ≤ u) (hK : -2 * (t * (7 / 8 + t / 2)) + (1 + t / 2) * (u ^ 2 / t) ≤ 0) :
    0 ≤ (10 * t ^ 3 + 12 * t ^ 2 - 24 * t - 16) * u ^ 2 +
      (4 * t ^ 4 + 8 * t ^ 3) * u - 20 * t ^ 5 - 45 * t ^ 4 + 18 * t ^ 3 + 56 * t ^ 2 := by
  have hKt : (2 + t) * u ^ 2 ≤ t ^ 2 * (7 / 2 + 2 * t) := by
    have hMul := mul_le_mul_of_nonneg_right hK ht0.le
    have hCancel : t * ((1 + t / 2) * (u ^ 2 / t)) = (1 + t / 2) * u ^ 2 := by
      field_simp [ht0.ne']
    linarith
  have hCoeffNeg : 10 * t ^ 2 - 8 * t - 8 ≤ 0 := by nlinarith
  have hProdNeg : (10 * t ^ 2 - 8 * t - 8) * (t ^ 2 * (7 / 2 + 2 * t)) ≤
      (10 * t ^ 2 - 8 * t - 8) * ((2 + t) * u ^ 2) :=
    mul_le_mul_of_nonpos_left hKt hCoeffNeg
  have hFac : (10 * t ^ 3 + 12 * t ^ 2 - 24 * t - 16) * u ^ 2 =
      (10 * t ^ 2 - 8 * t - 8) * ((2 + t) * u ^ 2) := by ring
  have hRem : (10 * t ^ 2 - 8 * t - 8) * (t ^ 2 * (7 / 2 + 2 * t)) -
      20 * t ^ 5 - 45 * t ^ 4 + 18 * t ^ 3 + 56 * t ^ 2 =
      2 * t ^ 2 * (14 - 13 * t - 13 * t ^ 2) := by ring
  have hQuad : 0 ≤ 14 - 13 * t - 13 * t ^ 2 := by nlinarith
  have hRemNonneg : 0 ≤ 2 * t ^ 2 * (14 - 13 * t - 13 * t ^ 2) :=
    mul_nonneg (by positivity) hQuad
  have hU : 0 ≤ (4 * t ^ 4 + 8 * t ^ 3) * u := by positivity
  linarith

private theorem poly_lb_large_t {t u : ℝ} (htLarge : 3 / 5 < t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu : u ^ 2 ≤ t) :
    0 ≤ (10 * t ^ 3 + 12 * t ^ 2 - 24 * t - 16) * u ^ 2 +
      (4 * t ^ 4 + 8 * t ^ 3) * u - 20 * t ^ 5 - 45 * t ^ 4 + 18 * t ^ 3 + 56 * t ^ 2 := by
  set s : ℝ := 1 - t
  have hs0 : 0 ≤ s := sub_nonneg.mpr ht1
  have hs1 : s ≤ 2 / 5 := by linarith
  have hSub : t = 1 - s := by simp [s]
  have hCoeffNeg : 10 * t ^ 3 + 12 * t ^ 2 - 24 * t - 16 ≤ 0 := by nlinarith
  rcases le_or_gt u (7 / 10 : ℝ) with huLow | huGeLow
  · have huSq : u ^ 2 ≤ 49 / 100 := by nlinarith
    have hDropU : 0 ≤ (4 * t ^ 4 + 8 * t ^ 3) * u := by positivity
    have hBound : (10 * t ^ 3 + 12 * t ^ 2 - 24 * t - 16) * (49 / 100 : ℝ) ≤
        (10 * t ^ 3 + 12 * t ^ 2 - 24 * t - 16) * u ^ 2 :=
      mul_le_mul_of_nonpos_left huSq hCoeffNeg
    have hId : (10 * (1 - s) ^ 3 + 12 * (1 - s) ^ 2 - 24 * (1 - s) - 16) * (49 / 100 : ℝ) -
        20 * (1 - s) ^ 5 - 45 * (1 - s) ^ 4 + 18 * (1 - s) ^ 3 + 56 * (1 - s) ^ 2 =
        20 * s ^ 5 + s ^ 3 * (581 / 10 - 145 * s) +
          s * (299 * s ^ 2 - 340 * s + 99) + (29 / 50 * s ^ 2 + 3 / 10 * s + 9 / 50) := by ring
    have hPow5 : 0 ≤ 20 * s ^ 5 := by positivity
    have hCub : 0 ≤ s ^ 3 * (581 / 10 - 145 * s) :=
      mul_nonneg (pow_nonneg hs0 3) (by linarith)
    have hSq1 : 0 ≤ 299 * s ^ 2 - 340 * s + 99 := by
      have hComp : 299 * s ^ 2 - 340 * s + 99 =
          299 * (s - 170 / 299) ^ 2 + (99 - 170 ^ 2 / 299) := by ring
      rw [hComp]
      nlinarith [sq_nonneg (s - 170 / 299 : ℝ)]
    have hLinS : 0 ≤ s * (299 * s ^ 2 - 340 * s + 99) := mul_nonneg hs0 hSq1
    have hRemS : 0 ≤ 29 / 50 * s ^ 2 + 3 / 10 * s + 9 / 50 := by positivity
    rw [hSub] at hBound
    linarith
  · rcases le_or_gt u (3 / 4 : ℝ) with huMid | huHi
    · have huSq : u ^ 2 ≤ 9 / 16 := by nlinarith
      have hBound : (10 * t ^ 3 + 12 * t ^ 2 - 24 * t - 16) * (9 / 16 : ℝ) ≤
          (10 * t ^ 3 + 12 * t ^ 2 - 24 * t - 16) * u ^ 2 :=
        mul_le_mul_of_nonpos_left huSq hCoeffNeg
      have hLin : (4 * t ^ 4 + 8 * t ^ 3) * (7 / 10 : ℝ) ≤ (4 * t ^ 4 + 8 * t ^ 3) * u :=
        mul_le_mul_of_nonneg_left huGeLow.le (by positivity)
      have hId : (10 * (1 - s) ^ 3 + 12 * (1 - s) ^ 2 - 24 * (1 - s) - 16) * (9 / 16 : ℝ) +
          (4 * (1 - s) ^ 4 + 8 * (1 - s) ^ 3) * (7 / 10 : ℝ) -
          20 * (1 - s) ^ 5 - 45 * (1 - s) ^ 4 + 18 * (1 - s) ^ 3 + 56 * (1 - s) ^ 2 =
          20 * s ^ 5 + s ^ 3 * (2303 / 40 - 711 / 5 * s) +
            s * (282 * (s - 9 / 20) ^ 2) +
            (-48975 / 1000 * s ^ 2 + 1202 / 100 * s + 291 / 40) := by ring
      have hPow5 : 0 ≤ 20 * s ^ 5 := by positivity
      have hCub : 0 ≤ s ^ 3 * (2303 / 40 - 711 / 5 * s) :=
        mul_nonneg (pow_nonneg hs0 3) (by linarith)
      have hComp : 0 ≤ s * (282 * (s - 9 / 20) ^ 2) :=
        mul_nonneg hs0 (mul_nonneg (by norm_num) (sq_nonneg _))
      have hQuad : 0 ≤ -48975 / 1000 * s ^ 2 + 1202 / 100 * s + 291 / 40 := by
        have hLin1 : -(757 / 100 : ℝ) * s ≤ -48975 / 1000 * s ^ 2 + 1202 / 100 * s := by
          nlinarith
        linarith
      rw [hSub] at hBound hLin
      linarith
    · have hBound : (10 * t ^ 3 + 12 * t ^ 2 - 24 * t - 16) * t ≤
          (10 * t ^ 3 + 12 * t ^ 2 - 24 * t - 16) * u ^ 2 :=
        mul_le_mul_of_nonpos_left hu hCoeffNeg
      have hLin : (4 * t ^ 4 + 8 * t ^ 3) * (3 / 4 : ℝ) ≤ (4 * t ^ 4 + 8 * t ^ 3) * u :=
        mul_le_mul_of_nonneg_left huHi.le (by positivity)
      have hId : (10 * (1 - s) ^ 3 + 12 * (1 - s) ^ 2 - 24 * (1 - s) - 16) * (1 - s) +
          (4 * (1 - s) ^ 4 + 8 * (1 - s) ^ 3) * (3 / 4 : ℝ) -
          20 * (1 - s) ^ 5 - 45 * (1 - s) ^ 4 + 18 * (1 - s) ^ 3 + 56 * (1 - s) ^ 2 =
          s * (20 * s ^ 4 + s ^ 2 * (53 - 132 * s) + (239 * s ^ 2 - 252 * s + 72)) := by ring
      have hPow4 : 0 ≤ 20 * s ^ 4 := by positivity
      have hCub : 0 ≤ s ^ 2 * (53 - 132 * s) := mul_nonneg (sq_nonneg s) (by linarith)
      have hQuad : 0 ≤ 239 * s ^ 2 - 252 * s + 72 := by
        have hC : 239 * s ^ 2 - 252 * s + 72 =
            239 * (s - 126 / 239) ^ 2 + (72 - 126 ^ 2 / 239) := by ring
        rw [hC]
        nlinarith [sq_nonneg (s - 126 / 239 : ℝ)]
      have hFull : 0 ≤ s * (20 * s ^ 4 + s ^ 2 * (53 - 132 * s) +
          (239 * s ^ 2 - 252 * s + 72)) :=
        mul_nonneg hs0 (add_nonneg (add_nonneg hPow4 hCub) hQuad)
      rw [hSub] at hBound hLin
      linarith

private theorem poly_lb_nonneg_of_K_nonpos {t u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu : u ^ 2 ≤ t)
    (hK : -2 * (t * (7 / 8 + t / 2)) + (1 + t / 2) * (u ^ 2 / t) ≤ 0) :
    let M : ℝ := t * (7 / 8 + t / 2)
    let A_lb : ℝ := M + (t / 2) * u - (3 / 4 : ℝ) * u ^ 2
    let B_lb : ℝ := M - (t / 2) * u - (1 / 2 : ℝ) * u ^ 2
    let K : ℝ := -2 * M + (1 + t / 2) * (u ^ 2 / t)
    0 ≤ 4 * A_lb * B_lb - K ^ 2 := by
  intro M A_lb B_lb K
  have hEq :
      8 * t ^ 2 * (2 + t) * (4 * A_lb * B_lb - K ^ 2) =
        u ^ 2 * ((10 * t ^ 3 + 12 * t ^ 2 - 24 * t - 16) * u ^ 2 +
          (4 * t ^ 4 + 8 * t ^ 3) * u - 20 * t ^ 5 - 45 * t ^ 4 + 18 * t ^ 3 + 56 * t ^ 2) := by
    simp only [A_lb, B_lb, K, M]
    field_simp [ht0.ne']
    ring
  have hScalePos : 0 < 8 * t ^ 2 * (2 + t) := by positivity
  have hPoly : 0 ≤ (10 * t ^ 3 + 12 * t ^ 2 - 24 * t - 16) * u ^ 2 +
      (4 * t ^ 4 + 8 * t ^ 3) * u - 20 * t ^ 5 - 45 * t ^ 4 + 18 * t ^ 3 + 56 * t ^ 2 := by
    rcases le_or_gt t (3 / 5 : ℝ) with htSmall | htLarge
    · exact poly_lb_small_t ht0 htSmall hu0 hK
    · exact poly_lb_large_t htLarge ht1 hu0 hu
  have hProd : 0 ≤ 8 * t ^ 2 * (2 + t) * (4 * A_lb * B_lb - K ^ 2) := by
    rw [hEq]
    exact mul_nonneg (sq_nonneg u) hPoly
  exact nonneg_of_mul_nonneg_right hProd hScalePos

private theorem coshPotential_damped_step_le_nonneg {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {δ u : ℝ} (hu0 : 0 ≤ u) (hu : u ^ 2 ≤ t) :
    coshPotential (δ + u) - coshPotential δ + (t / 8) * coshPotential δ ≤
      (1 + t / 2) * t *
        ((u / t) ^ 2 + (Real.exp δ - Real.exp (-δ)) * (u / t) + coshPotential δ) := by
  have hu1 : u ≤ 1 := by nlinarith
  let D : ℝ := 1 + t / 2
  let M : ℝ := t * (7 / 8 + t / 2)
  let A : ℝ := D * (t + u) - (Real.exp u - 1 + t / 8)
  let B : ℝ := D * (t - u) - (Real.exp (-u) - 1 + t / 8)
  let K : ℝ := -2 * M + D * (u ^ 2 / t)
  let A_lb : ℝ := M + (t / 2) * u - (3 / 4 : ℝ) * u ^ 2
  let B_lb : ℝ := M - (t / 2) * u - (1 / 2 : ℝ) * u ^ 2
  have hDiff :
      D * t * ((u / t) ^ 2 + (Real.exp δ - Real.exp (-δ)) * (u / t) + coshPotential δ) -
        (coshPotential (δ + u) - coshPotential δ + (t / 8) * coshPotential δ) =
        A * Real.exp δ + B * Real.exp (-δ) + K := by
    simp only [A, B, K, M, D, coshPotential_def, Real.exp_add, neg_add]
    field_simp [ht0.ne']
    ring
  have hALb : A_lb ≤ A := by
    have hExp := exp_le_one_add_three_quarters_sq hu0 hu1
    simp only [A, A_lb, M, D]
    linarith
  have hBLb : B_lb ≤ B := by
    have hExp := exp_neg_le_one_sub_add_half_sq hu0
    simp only [B, B_lb, M, D]
    linarith
  have hALbPos : 0 < A_lb := by
    simp only [A_lb, M]
    nlinarith
  have hBLbPos : 0 < B_lb := by
    have hQuad : 0 ≤ 1 / 4 + (u - 1 / 2) ^ 2 / 2 := by positivity
    have hBGe : t / 4 ≤ B_lb := by
      simp only [B_lb, M]
      nlinarith
    linarith
  have hMono : A_lb * Real.exp δ + B_lb * Real.exp (-δ) + K ≤
      A * Real.exp δ + B * Real.exp (-δ) + K := by
    have h1 := mul_le_mul_of_nonneg_right hALb (Real.exp_pos δ).le
    have h2 := mul_le_mul_of_nonneg_right hBLb (Real.exp_pos (-δ)).le
    linarith
  suffices hLb : 0 ≤ A_lb * Real.exp δ + B_lb * Real.exp (-δ) + K by
    have hSubNonneg : 0 ≤ (1 + t / 2) * t *
        ((u / t) ^ 2 + (Real.exp δ - Real.exp (-δ)) * (u / t) + coshPotential δ) -
        (coshPotential (δ + u) - coshPotential δ + (t / 8) * coshPotential δ) := by
      change 0 ≤ D * t *
        ((u / t) ^ 2 + (Real.exp δ - Real.exp (-δ)) * (u / t) + coshPotential δ) -
        (coshPotential (δ + u) - coshPotential δ + (t / 8) * coshPotential δ)
      rw [hDiff]
      exact hLb.trans hMono
    linarith
  rcases le_or_gt 0 K with hKPos | hKNeg
  · positivity
  · have hDisc := poly_lb_nonneg_of_K_nonpos ht0 ht1 hu0 hu hKNeg.le
    set X : ℝ := Real.exp δ
    have hXPos : 0 < X := Real.exp_pos δ
    have hXInv : Real.exp (-δ) = X⁻¹ := Real.exp_neg δ
    have hMul : 4 * A_lb * X * (A_lb * X + B_lb * X⁻¹ + K) =
        (2 * A_lb * X + K) ^ 2 + (4 * A_lb * B_lb - K ^ 2) := by
      field_simp [hXPos.ne']
      ring
    have hNonneg : 0 ≤ 4 * A_lb * X * (A_lb * X + B_lb * X⁻¹ + K) := by
      rw [hMul]
      exact add_nonneg (sq_nonneg _) hDisc
    rw [hXInv]
    exact nonneg_of_mul_nonneg_right hNonneg (by positivity)

/-- **Pointwise damped Newton potential descent inequality**: for $0 < t \le 1$ and
$u^2 \le t$,
$$\psi(\delta + u) - \psi(\delta) + \frac{t}{8}\psi(\delta) \le
\bigl(1 + \tfrac{t}{2}\bigr) t \Bigl(\Bigl(\frac{u}{t}\Bigr)^2 +
(e^\delta - e^{-\delta})\frac{u}{t} + \psi(\delta)\Bigr).$$ -/
theorem coshPotential_damped_step_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {δ u : ℝ} (hu : u ^ 2 ≤ t) :
    coshPotential (δ + u) - coshPotential δ + (t / 8) * coshPotential δ ≤
      (1 + t / 2) * t *
        ((u / t) ^ 2 + (Real.exp δ - Real.exp (-δ)) * (u / t) + coshPotential δ) := by
  rcases le_total 0 u with hu0 | hu0
  · exact coshPotential_damped_step_le_nonneg ht0 ht1 hu0 hu
  · have hNeg := coshPotential_damped_step_le_nonneg ht0 ht1 (neg_nonneg.mpr hu0) (δ := -δ)
      (by simpa [neg_sq] using hu)
    have h1 : coshPotential (-δ + -u) = coshPotential (δ + u) := by
      rw [← neg_add, coshPotential_neg]
    have h2 : coshPotential (-δ) = coshPotential δ := coshPotential_neg δ
    have h3 : (-u / t) ^ 2 = (u / t) ^ 2 := by ring
    have h4 : (Real.exp (-δ) - Real.exp (- -δ)) * (-u / t) =
        (Real.exp δ - Real.exp (-δ)) * (u / t) := by
      rw [neg_neg]
      ring
    rwa [h1, h2, h3, h4] at hNeg

/-- **Damped Newton central-path potential contraction** at fixed $\eta > 0$: taking the damped
step $\gamma_+ = \gamma + t d(\gamma, \eta)$ with $t = \bigl(\max \{ 1, \lVert d \rVert_\infty^2
\}\bigr)^{-1}$ contracts the potential by at least $(1 - t / 8)$:
$$\Psi(\gamma_+, \gamma^*) \le \Bigl(1 - \frac{t}{8}\Bigr) \Psi(\gamma, \gamma^*).$$ -/
theorem centralPathPotential_damped_newton_le [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    {c : ιp → ℝ} {b : ιm → ℝ} {η : ℝ} (hη : 0 < η)
    {zStar : ιp → ℝ} {γStar : ιm → ℝ}
    (hCP : IsLogDomainCentralPath H c A b η zStar γStar)
    (γ : ιm → ℝ) :
    let d := logDomainNewtonDir H c A b η γ
    let t := 1 / max 1 (‖d‖ ^ 2)
    centralPathPotential (γ + t • d) γStar ≤ (1 - t / 8) * centralPathPotential γ γStar := by
  intro d t
  have hDenGeOne : 1 ≤ max 1 (‖d‖ ^ 2) := le_max_left 1 _
  have hDenPos : 0 < max 1 (‖d‖ ^ 2) := lt_of_lt_of_le zero_lt_one hDenGeOne
  have htPos : 0 < t := div_pos zero_lt_one hDenPos
  have htLeOne : t ≤ 1 := div_le_one_of_le₀ hDenGeOne hDenPos.le
  have hCoordSq : ∀ i : ιm, (t * d i) ^ 2 ≤ t := fun i ↦ by
    have hdi : |d i| ≤ ‖d‖ := norm_le_pi_norm d i
    have hdiSq : d i ^ 2 ≤ ‖d‖ ^ 2 := by
      have := sq_le_sq' (abs_le.mp hdi).1 (abs_le.mp hdi).2
      simpa using this
    have hMax : d i ^ 2 ≤ max 1 (‖d‖ ^ 2) := hdiSq.trans (le_max_right 1 _)
    have htSqPos : 0 ≤ t ^ 2 := sq_nonneg t
    calc
      (t * d i) ^ 2 = t ^ 2 * d i ^ 2 := by ring
      _ ≤ t ^ 2 * max 1 (‖d‖ ^ 2) := mul_le_mul_of_nonneg_left hMax htSqPos
      _ = t := by simp only [t]; field_simp [hDenPos.ne']
  have hEach : ∀ i : ιm,
      coshPotential ((γ + t • d) i - γStar i) - coshPotential (γ i - γStar i) +
        (t / 8) * coshPotential (γ i - γStar i) ≤
      (1 + t / 2) * t * (d i ^ 2 +
        (Real.exp (γ i - γStar i) - Real.exp (-(γ i - γStar i))) * d i +
        coshPotential (γ i - γStar i)) := fun i ↦ by
    have hPt := coshPotential_damped_step_le htPos htLeOne (δ := γ i - γStar i) (hCoordSq i)
    have hDiv : (t * d i) / t = d i := mul_div_cancel_left₀ (d i) htPos.ne'
    have hIdx : (γ + t • d) i - γStar i = (γ i - γStar i) + t * d i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hDiv, ← hIdx] at hPt
  have hSum : centralPathPotential (γ + t • d) γStar - centralPathPotential γ γStar +
      (t / 8) * centralPathPotential γ γStar ≤
      (1 + t / 2) * t * ∑ i : ιm, (d i ^ 2 +
        (Real.exp (γ i - γStar i) - Real.exp (-(γ i - γStar i))) * d i +
        coshPotential (γ i - γStar i)) := by
    have hLe := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hEach i
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← centralPathPotential_def, ← centralPathPotential_def] at hLe
    exact hLe
  have hSumLeZero := centralPath_newtonDir_sum_le_zero hH hHA hη hCP γ
  have hPrefNonneg : 0 ≤ (1 + t / 2) * t := by positivity
  have hRhsNonpos : (1 + t / 2) * t * ∑ i : ιm, (d i ^ 2 +
      (Real.exp (γ i - γStar i) - Real.exp (-(γ i - γStar i))) * d i +
      coshPotential (γ i - γStar i)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hPrefNonneg hSumLeZero
  linarith

end PotentialContraction

/-! ### 2. Constant-Part Norm Bound and Guaranteed $\eta$-Reduction -/

section EtaDrop

variable {ιp ιm : Type*}

/-- **Euclidean norm-squared bound on `logDomainNewtonDirConst`**: under $H \succeq 0$ and
$A^\top A + H \succ 0$, $\sum_{i \in \iota_m} d_{\mathrm{const}}(\gamma)_i^2 \le m$. -/
theorem sum_sq_logDomainNewtonDirConst_le [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef) (γ : ιm → ℝ) :
    ∑ i : ιm, logDomainNewtonDirConst H A γ i ^ 2 ≤ (Fintype.card ιm : ℝ) := by
  let e : ιm → ℝ := fun i ↦ Real.exp (γ i)
  let v : ιp → ℝ := (logDomainNormalMatrix H A γ)⁻¹ *ᵥ (Aᵀ *ᵥ e)
  let y : ιm → ℝ := fun i ↦ e i * (A *ᵥ v) i
  have hPos : (logDomainNormalMatrix H A γ).PosDef := posDef_logDomainNormalMatrix hH hHA γ
  have hGmulV : logDomainNormalMatrix H A γ *ᵥ v = Aᵀ *ᵥ e := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit),
      Matrix.one_mulVec]
  have hDotY : v ⬝ᵥ (logDomainNormalMatrix H A γ *ᵥ v) = ∑ i : ιm, y i := by
    rw [hGmulV, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, y]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hQuad : v ⬝ᵥ (logDomainNormalMatrix H A γ *ᵥ v) =
      (∑ i : ιm, y i ^ 2) + v ⬝ᵥ (H *ᵥ v) := by
    rw [dotProduct_logDomainNormalMatrix_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hExpSq : Real.exp (2 * γ i) = e i ^ 2 := by
      simp only [e, two_mul, Real.exp_add, sq]
    rw [hExpSq]
    ring
  have hHNonneg : 0 ≤ v ⬝ᵥ (H *ᵥ v) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg v
  have hCoord : ∀ i : ιm, logDomainNewtonDirConst H A γ i = 1 - 2 * y i := fun i ↦ by
    simp only [logDomainNewtonDirConst_def, y, e, v]
    ring
  have hSumAlg : ∑ i : ιm, (1 - 2 * y i) ^ 2 =
      (Fintype.card ιm : ℝ) - 4 * ((∑ i : ιm, y i) - ∑ i : ιm, y i ^ 2) := by
    have hExp : ∀ i : ιm, (1 - 2 * y i) ^ 2 = 1 - 4 * y i + 4 * y i ^ 2 := fun i ↦ by ring
    simp_rw [hExp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    ring
  simp_rw [hCoord]
  rw [hSumAlg]
  linarith

/-- **$\ell_\infty$ norm bound on `logDomainNewtonDirConst`**: under $H \succeq 0$ and
$A^\top A + H \succ 0$, $\lVert d_{\mathrm{const}}(\gamma) \rVert_\infty \le \sqrt{m}$. -/
theorem norm_logDomainNewtonDirConst_le [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef) (γ : ιm → ℝ) :
    ‖logDomainNewtonDirConst H A γ‖ ≤ Real.sqrt (Fintype.card ιm : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  have hSingle : logDomainNewtonDirConst H A γ i ^ 2 ≤ (Fintype.card ιm : ℝ) :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (logDomainNewtonDirConst H A γ j))
      (Finset.mem_univ i)).trans (sum_sq_logDomainNewtonDirConst_le hH hHA γ)
  exact abs_le_of_sq_le_sq (by simpa [Real.sq_sqrt (Nat.cast_nonneg _)] using hSingle)
    (Real.sqrt_nonneg _)

/-- **Multiplicative $\eta$-reduction ratio**
$\theta(m) = \bigl(1 + \frac{1}{2(\sqrt{m} + 1)}\bigr)^{-2} \in (0, 1)$. -/
@[expose] noncomputable def longstepDropRatio (m : ℕ) : ℝ :=
  (1 + 1 / (2 * (Real.sqrt (m : ℝ) + 1)))⁻¹ ^ 2

/-- Definitional formula for `longstepDropRatio`. -/
theorem longstepDropRatio_def (m : ℕ) :
    longstepDropRatio m = (1 + 1 / (2 * (Real.sqrt (m : ℝ) + 1)))⁻¹ ^ 2 := rfl

/-- Positivity of `longstepDropRatio m`. -/
@[simp]
lemma longstepDropRatio_pos (m : ℕ) : 0 < longstepDropRatio m := by
  rw [longstepDropRatio_def]
  positivity

/-- Strict upper bound `longstepDropRatio m < 1`. -/
lemma longstepDropRatio_lt_one (m : ℕ) : longstepDropRatio m < 1 := by
  rw [longstepDropRatio_def]
  have hBaseGtOne : 1 < 1 + 1 / (2 * (Real.sqrt (m : ℝ) + 1)) := by
    have hFracPos : 0 < 1 / (2 * (Real.sqrt (m : ℝ) + 1)) := by positivity
    linarith
  have hInvPos : 0 < (1 + 1 / (2 * (Real.sqrt (m : ℝ) + 1)))⁻¹ := inv_pos.mpr (by positivity)
  have hInvLtOne : (1 + 1 / (2 * (Real.sqrt (m : ℝ) + 1)))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hBaseGtOne
  nlinarith

/-- **Guaranteed $\eta$-reduction under $\lVert d(\gamma, \eta) \rVert_\infty \le 1/2$**:
setting $\eta' = \theta(m) \eta$ with $\theta(m) =$ `longstepDropRatio m` preserves
$\lVert d(\gamma, \eta') \rVert_\infty \le 1$. -/
theorem norm_logDomainNewtonDir_drop_le_one [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    {c : ιp → ℝ} {b : ιm → ℝ} {η : ℝ} (hη : 0 < η) (γ : ιm → ℝ)
    (hd : ‖logDomainNewtonDir H c A b η γ‖ ≤ 1 / 2) :
    ‖logDomainNewtonDir H c A b (longstepDropRatio (Fintype.card ιm) * η) γ‖ ≤ 1 := by
  set m : ℕ := Fintype.card ιm
  set θ : ℝ := longstepDropRatio m
  have hθPos : 0 < θ := longstepDropRatio_pos m
  have hη'Pos : 0 < θ * η := mul_pos hθPos hη
  let r : ℝ := 1 / (2 * (Real.sqrt (m : ℝ) + 1))
  have hrPos : 0 < r := by positivity
  have hBasePos : 0 < 1 + r := by positivity
  have hSqrtTheta : Real.sqrt θ = (1 + r)⁻¹ := by
    simp only [θ, longstepDropRatio_def, r]
    exact Real.sqrt_sq (inv_pos.mpr hBasePos).le
  have hRatio : Real.sqrt η / Real.sqrt (θ * η) - 1 = r := by
    rw [Real.sqrt_mul hθPos.le, hSqrtTheta]
    have hSqrtEtaPos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
    field_simp [hSqrtEtaPos.ne', hBasePos.ne']
    ring
  have hDecomp :
      logDomainNewtonDir H c A b (θ * η) γ =
        logDomainNewtonDir H c A b η γ +
          r • (logDomainNewtonDir H c A b η γ - logDomainNewtonDirConst H A γ) := by
    have h1 := logDomainNewtonDir_eq_const_add_invSqrt H c A b hη γ
    have h2 := logDomainNewtonDir_eq_const_add_invSqrt H c A b hη'Pos γ
    ext i
    have h1i := congrFun h1 i
    have h2i := congrFun h2 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1i h2i ⊢
    rw [h2i, h1i, ← hRatio]
    have hSqrtEtaPos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
    have hSqrtEta'Pos : 0 < Real.sqrt (θ * η) := Real.sqrt_pos.mpr hη'Pos
    have hScale : 1 / Real.sqrt (θ * η) =
        (Real.sqrt η / Real.sqrt (θ * η)) * (1 / Real.sqrt η) := by
      field_simp [hSqrtEtaPos.ne', hSqrtEta'Pos.ne']
    rw [hScale]
    ring
  have hConstBound : ‖logDomainNewtonDirConst H A γ‖ ≤ Real.sqrt (m : ℝ) :=
    norm_logDomainNewtonDirConst_le hH hHA γ
  have hDiffBound : ‖logDomainNewtonDir H c A b η γ - logDomainNewtonDirConst H A γ‖ ≤
      1 / 2 + Real.sqrt (m : ℝ) :=
    (norm_sub_le _ _).trans (add_le_add hd hConstBound)
  have hRProd : r * (1 / 2 + Real.sqrt (m : ℝ)) ≤ 1 / 2 := by
    have hHalfLe : 1 / 2 + Real.sqrt (m : ℝ) ≤ Real.sqrt (m : ℝ) + 1 := by linarith
    have hMul := mul_le_mul_of_nonneg_left hHalfLe hrPos.le
    have hCancel : r * (Real.sqrt (m : ℝ) + 1) = 1 / 2 := by
      have hDenPos : 0 < Real.sqrt (m : ℝ) + 1 := by positivity
      simp only [r]
      field_simp [hDenPos.ne']
    linarith
  rw [hDecomp]
  calc
    ‖logDomainNewtonDir H c A b η γ +
        r • (logDomainNewtonDir H c A b η γ - logDomainNewtonDirConst H A γ)‖
        ≤ ‖logDomainNewtonDir H c A b η γ‖ +
          ‖r • (logDomainNewtonDir H c A b η γ - logDomainNewtonDirConst H A γ)‖ :=
          norm_add_le _ _
    _ = ‖logDomainNewtonDir H c A b η γ‖ +
          r * ‖logDomainNewtonDir H c A b η γ - logDomainNewtonDirConst H A γ‖ := by
          rw [norm_smul, Real.norm_of_nonneg hrPos.le]
    _ ≤ 1 / 2 + r * (1 / 2 + Real.sqrt (m : ℝ)) :=
          add_le_add hd (mul_le_mul_of_nonneg_left hDiffBound hrPos.le)
    _ ≤ 1 := by linarith

/-- **Upper bound on `longstepEtaStar` under $\lVert d(\gamma, \eta) \rVert_\infty \le 1/2$**:
the feasible $\eta$-set is nonempty and `longstepEtaStar H c A b γ ≤ longstepDropRatio m * η`. -/
theorem exists_le_mul_norm_logDomainNewtonDir_le_one [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    {c : ιp → ℝ} {b : ιm → ℝ} {η : ℝ} (hη : 0 < η) (γ : ιm → ℝ)
    (hd : ‖logDomainNewtonDir H c A b η γ‖ ≤ 1 / 2) :
    { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' γ‖ ≤ 1 }.Nonempty ∧
      longstepEtaStar H c A b γ ≤ longstepDropRatio (Fintype.card ιm) * η := by
  set S : Set ℝ := { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' γ‖ ≤ 1 }
  set η' : ℝ := longstepDropRatio (Fintype.card ιm) * η
  have hη'Pos : 0 < η' := mul_pos (longstepDropRatio_pos _) hη
  have hNorm' : ‖logDomainNewtonDir H c A b η' γ‖ ≤ 1 :=
    norm_logDomainNewtonDir_drop_le_one hH hHA hη γ hd
  have hMem : η' ∈ S := ⟨hη'Pos, hNorm'⟩
  have hBdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.le⟩
  refine ⟨⟨η', hMem⟩, ?_⟩
  rw [longstepEtaStar_def]
  exact csInf_le hBdd hMem

end EtaDrop

/-! ### 3. Zero-Floor Counterexample, Guarded Longstep, and Finite Termination -/

section GuardedLongstep

variable {ιp ιm : Type*}

private lemma longstepStep_snd_eq_zero_of_snd_eq_zero [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ) (γ : ιm → ℝ) :
    (longstepStep H c A b (γ, 0)).2 = 0 := by
  classical
  change (if { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' γ‖ ≤ 1 }.Nonempty then
      min (0 : ℝ) (sInf { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' γ‖ ≤ 1 })
    else 0) = 0
  split_ifs with hS
  · exact min_eq_left (Real.sInf_nonneg fun _ hx ↦ hx.1.le)
  · rfl

private lemma sInf_Ioi_zero : sInf (Set.Ioi (0 : ℝ)) = 0 := by
  refine le_antisymm ?_ (Real.sInf_nonneg fun _ hx ↦ le_of_lt hx)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hMem : ε / 2 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hBdd : BddBelow (Set.Ioi (0 : ℝ)) := ⟨0, fun _ hx ↦ le_of_lt hx⟩
  exact (csInf_le hBdd hMem).trans_lt (by linarith)

/-- **Counterexample to unguarded `longstepStep`**: on the strictly convex $1 \times 1$ problem
$H = 1, A = 1, c = 0, b = 0$ starting from $\gamma_0 = 0, \eta_0 = 2$, the unguarded infimum over
$\eta' > 0$ collapses $\eta$ to $0$ on the very first step and remains $0$ at every subsequent
step. -/
theorem longstepStep_eq_zero_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let c : Fin 1 → ℝ := 0
    let b : Fin 1 → ℝ := 0
    let γ₀ : Fin 1 → ℝ := 0
    let η₀ : ℝ := 2
    0 < η₀ ∧
      (longstepStep H c A b (γ₀, η₀)).2 = 0 ∧
      ∀ k : ℕ, (longstepIter H c A b γ₀ η₀ (k + 1)).2 = 0 := by
  intro H A c b γ₀ η₀
  have hStep0 : (longstepStep H c A b (γ₀, η₀)).2 = 0 := by
    have hDirZero : ∀ η' : ℝ, 0 < η' → logDomainNewtonDir H c A b η' γ₀ = 0 := by
      intro η' hη'
      have hH : H.PosSemidef := Matrix.PosSemidef.one
      have hHA : (Aᵀ * A + H).PosDef := by
        have hEq : Aᵀ * A + H = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; fin_cases i; fin_cases j; simp [H, A]; norm_num
        rw [hEq]
        exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
      have hStep : IsLogDomainNewtonStep H c A b η' γ₀ 0 (fun _ ↦ Real.sqrt η') := by
        rw [isLogDomainNewtonStep_iff]
        constructor <;> ext i <;> fin_cases i <;> simp [H, A, c, b, γ₀]
      exact ((isLogDomainNewtonStep_iff_eq hH hHA hη').mp hStep).1.symm
    have hSet : { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' γ₀‖ ≤ 1 } = Set.Ioi 0 := by
      ext η'
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
      intro hη'
      rw [hDirZero η' hη', norm_zero]
      exact zero_le_one
    classical
    change (if { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' γ₀‖ ≤ 1 }.Nonempty then
        min η₀ (sInf { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' γ₀‖ ≤ 1 })
      else η₀) = 0
    rw [hSet]
    have hNonempty : (Set.Ioi (0 : ℝ)).Nonempty := ⟨1, zero_lt_one⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hNonempty h), sInf_Ioi_zero]
    norm_num [η₀]
  refine ⟨by norm_num, hStep0, fun k ↦ ?_⟩
  induction k with
  | zero => simpa [longstepIter_succ, longstepIter_zero] using hStep0
  | succ k ih =>
    rw [longstepIter_succ]
    have hPair : longstepIter H c A b γ₀ η₀ (k + 1) =
        ((longstepIter H c A b γ₀ η₀ (k + 1)).1, 0) := Prod.ext rfl ih
    rw [hPair]
    exact longstepStep_snd_eq_zero_of_snd_eq_zero H c A b _

/-- **Guarded LDIPM longstep iteration operator**: stops once
$\eta \le \eta_f$ and $\lVert d(\gamma, \eta) \rVert_\infty \le 1$, and otherwise clamps
$\eta^*$ below by $\eta_f$ via $\eta' = \min(\eta, \max(\eta_f, \eta^*(\gamma)))$ before taking
the damped Newton step $\gamma \gets \gamma + \alpha^{-1} d(\gamma, \eta')$. -/
@[expose] noncomputable def longstepGuardedStep [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ) (η_f : ℝ)
    (state : (ιm → ℝ) × ℝ) : (ιm → ℝ) × ℝ := by
  classical
  exact if state.2 ≤ η_f ∧ ‖logDomainNewtonDir H c A b state.2 state.1‖ ≤ 1 then
    state
  else
    let S := { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' state.1‖ ≤ 1 }
    let η' := if S.Nonempty then min state.2 (max η_f (sInf S)) else state.2
    let d := logDomainNewtonDir H c A b η' state.1
    (state.1 + (1 / max 1 (‖d‖ ^ 2)) • d, η')

/-- Definitional formula for `longstepGuardedStep`. -/
theorem longstepGuardedStep_def [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ) (η_f : ℝ)
    (state : (ιm → ℝ) × ℝ) :
    longstepGuardedStep H c A b η_f state =
      (by
        classical
        exact if state.2 ≤ η_f ∧ ‖logDomainNewtonDir H c A b state.2 state.1‖ ≤ 1 then
          state
        else
          let S := { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' state.1‖ ≤ 1 }
          let η' := if S.Nonempty then min state.2 (max η_f (sInf S)) else state.2
          let d := logDomainNewtonDir H c A b η' state.1
          (state.1 + (1 / max 1 (‖d‖ ^ 2)) • d, η')) := rfl

/-- $k$-step trajectory of the guarded LDIPM longstep iteration starting from $(\gamma_0, \eta_0)$
with tolerance floor $\eta_f$. -/
@[expose] noncomputable def longstepGuardedIter [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η_f : ℝ) (γ₀ : ιm → ℝ) (η₀ : ℝ) : ℕ → (ιm → ℝ) × ℝ
  | 0 => (γ₀, η₀)
  | k + 1 => longstepGuardedStep H c A b η_f (longstepGuardedIter H c A b η_f γ₀ η₀ k)

/-- At step `0`, `longstepGuardedIter` equals `(γ₀, η₀)`. -/
@[simp, grind =]
lemma longstepGuardedIter_zero [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η_f : ℝ) (γ₀ : ιm → ℝ) (η₀ : ℝ) :
    longstepGuardedIter H c A b η_f γ₀ η₀ 0 = (γ₀, η₀) := rfl

/-- Step recursion for `longstepGuardedIter`. -/
@[simp, grind =]
lemma longstepGuardedIter_succ [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η_f : ℝ) (γ₀ : ιm → ℝ) (η₀ : ℝ) (k : ℕ) :
    longstepGuardedIter H c A b η_f γ₀ η₀ (k + 1) =
      longstepGuardedStep H c A b η_f (longstepGuardedIter H c A b η_f γ₀ η₀ k) := rfl

/-- Once the stopping criterion holds at step `K`, `longstepGuardedIter` remains constant for all
subsequent steps `K + n`. -/
theorem longstepGuardedIter_add_of_stopped [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η_f : ℝ) (γ₀ : ιm → ℝ) (η₀ : ℝ) {K : ℕ}
    (hStop : (longstepGuardedIter H c A b η_f γ₀ η₀ K).2 ≤ η_f ∧
      ‖logDomainNewtonDir H c A b (longstepGuardedIter H c A b η_f γ₀ η₀ K).2
        (longstepGuardedIter H c A b η_f γ₀ η₀ K).1‖ ≤ 1)
    (n : ℕ) :
    longstepGuardedIter H c A b η_f γ₀ η₀ (K + n) =
      longstepGuardedIter H c A b η_f γ₀ η₀ K := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, longstepGuardedIter_succ, ih, longstepGuardedStep_def]
    classical
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hStop h)]

private lemma longstepGuardedStep_snd_bounds [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η_f : ℝ) (state : (ιm → ℝ) × ℝ) :
    min state.2 η_f ≤ (longstepGuardedStep H c A b η_f state).2 ∧
      (longstepGuardedStep H c A b η_f state).2 ≤ state.2 := by
  classical
  rw [longstepGuardedStep_def]
  by_cases hStop : state.2 ≤ η_f ∧ ‖logDomainNewtonDir H c A b state.2 state.1‖ ≤ 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hStop h)]
    exact ⟨min_le_left _ _, le_rfl⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hStop)]
    by_cases hS : { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' state.1‖ ≤ 1 }.Nonempty
    · have hS' : (if { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' state.1‖ ≤ 1 }.Nonempty
          then min state.2 (max η_f
            (sInf { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' state.1‖ ≤ 1 }))
          else state.2) = min state.2 (max η_f
            (sInf { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' state.1‖ ≤ 1 })) :=
        ite_eq_left_iff.mpr (fun h ↦ absurd hS h)
      change min state.2 η_f ≤ _ ∧ _ ≤ state.2
      dsimp only
      rw [hS']
      exact ⟨le_min (min_le_left _ _) ((min_le_right _ _).trans (le_max_left _ _)), min_le_left _ _⟩
    · have hS' : (if { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' state.1‖ ≤ 1 }.Nonempty
          then min state.2 (max η_f
            (sInf { η' : ℝ | 0 < η' ∧ ‖logDomainNewtonDir H c A b η' state.1‖ ≤ 1 }))
          else state.2) = state.2 :=
        ite_eq_right_iff.mpr (fun h ↦ absurd h hS)
      change min state.2 η_f ≤ _ ∧ _ ≤ state.2
      dsimp only
      rw [hS']
      exact ⟨min_le_left _ _, le_rfl⟩

private lemma longstepGuardedIter_eta_bounds [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η_f : ℝ) (γ₀ : ιm → ℝ) (η₀ : ℝ) :
    ∀ k : ℕ,
      min η₀ η_f ≤ (longstepGuardedIter H c A b η_f γ₀ η₀ k).2 ∧
        (longstepGuardedIter H c A b η_f γ₀ η₀ k).2 ≤ η₀ ∧
        (longstepGuardedIter H c A b η_f γ₀ η₀ (k + 1)).2 ≤
          (longstepGuardedIter H c A b η_f γ₀ η₀ k).2 := by
  intro k
  induction k with
  | zero =>
    simp only [longstepGuardedIter_zero, longstepGuardedIter_succ]
    have hB := longstepGuardedStep_snd_bounds H c A b η_f (γ₀, η₀)
    exact ⟨min_le_left _ _, le_rfl, hB.2⟩
  | succ k ih =>
    have hB := longstepGuardedStep_snd_bounds H c A b η_f
      (longstepGuardedIter H c A b η_f γ₀ η₀ k)
    rw [← longstepGuardedIter_succ] at hB
    have hMin : min η₀ η_f ≤ (longstepGuardedIter H c A b η_f γ₀ η₀ (k + 1)).2 :=
      le_trans (le_min ih.1 (min_le_right η₀ η_f)) hB.1
    have hLe0 : (longstepGuardedIter H c A b η_f γ₀ η₀ (k + 1)).2 ≤ η₀ := ih.2.2.trans ih.2.1
    have hNext := longstepGuardedStep_snd_bounds H c A b η_f
      (longstepGuardedIter H c A b η_f γ₀ η₀ (k + 1))
    rw [← longstepGuardedIter_succ] at hNext
    exact ⟨hMin, hLe0, hNext.2⟩

private lemma longstepGuardedIter_antitone_eta [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η_f : ℝ) (γ₀ : ιm → ℝ) (η₀ : ℝ) :
    Antitone (fun k : ℕ ↦ (longstepGuardedIter H c A b η_f γ₀ η₀ k).2) :=
  antitone_nat_of_succ_le fun k ↦ (longstepGuardedIter_eta_bounds H c A b η_f γ₀ η₀ k).2.2

private lemma exp_sub_one_le_mul_exp_of_nonneg {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp x - 1 ≤ x * Real.exp M := by
  have h1 : Real.exp x - 1 ≤ x * Real.exp x := by
    have hNeg := Real.add_one_le_exp (-x)
    have hMul := mul_le_mul_of_nonneg_left hNeg (Real.exp_pos x).le
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hMul
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxM) hx0)

private noncomputable def cpZStar [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hH : H.PosSemidef)
    (hStrict : ∃ z₀ : ιp → ℝ, ∀ i : ιm, 0 < (A *ᵥ z₀ + b) i)
    (hSub : ∀ β : ℝ, Bornology.IsBounded
      { z : ιp → ℝ | (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z ≤ β ∧
        ∀ i : ιm, 0 ≤ (A *ᵥ z + b) i })
    {η : ℝ} (hη : 0 < η) : ιp → ℝ :=
  Classical.choose (exists_isLogDomainCentralPath hH hStrict hSub hη)

private noncomputable def cpGammaStar [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hH : H.PosSemidef)
    (hStrict : ∃ z₀ : ιp → ℝ, ∀ i : ιm, 0 < (A *ᵥ z₀ + b) i)
    (hSub : ∀ β : ℝ, Bornology.IsBounded
      { z : ιp → ℝ | (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z ≤ β ∧
        ∀ i : ιm, 0 ≤ (A *ᵥ z + b) i })
    {η : ℝ} (hη : 0 < η) : ιm → ℝ :=
  Classical.choose (Classical.choose_spec (exists_isLogDomainCentralPath hH hStrict hSub hη))

private lemma cp_spec [Fintype ιp] [Fintype ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hH : H.PosSemidef)
    (hStrict : ∃ z₀ : ιp → ℝ, ∀ i : ιm, 0 < (A *ᵥ z₀ + b) i)
    (hSub : ∀ β : ℝ, Bornology.IsBounded
      { z : ιp → ℝ | (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z ≤ β ∧
        ∀ i : ιm, 0 ≤ (A *ᵥ z + b) i })
    {η : ℝ} (hη : 0 < η) :
    IsLogDomainCentralPath H c A b η
      (cpZStar hH hStrict hSub hη) (cpGammaStar hH hStrict hSub hη) :=
  Classical.choose_spec (Classical.choose_spec (exists_isLogDomainCentralPath hH hStrict hSub hη))

private lemma iter_eta_pos [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    {η₀ η_f : ℝ} (hη₀ : 0 < η₀) (hηf : 0 < η_f) (γ₀ : ιm → ℝ) (k : ℕ) :
    0 < (longstepGuardedIter H c A b η_f γ₀ η₀ k).2 :=
  lt_of_lt_of_le (lt_min hη₀ hηf) (longstepGuardedIter_eta_bounds H c A b η_f γ₀ η₀ k).1

private lemma longstepGuardedStep_fst_of_not_stop [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η_f : ℝ) (state : (ιm → ℝ) × ℝ)
    (hNotStop : ¬ (state.2 ≤ η_f ∧ ‖logDomainNewtonDir H c A b state.2 state.1‖ ≤ 1)) :
    (longstepGuardedStep H c A b η_f state).1 =
      state.1 + (1 / max 1 (‖logDomainNewtonDir H c A b
        (longstepGuardedStep H c A b η_f state).2 state.1‖ ^ 2)) •
        logDomainNewtonDir H c A b (longstepGuardedStep H c A b η_f state).2 state.1 := by
  classical
  rw [longstepGuardedStep_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hNotStop)]

private lemma guarded_step_potential_le [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    {c : ιp → ℝ} {b : ιm → ℝ} (η_f : ℝ) (state : (ιm → ℝ) × ℝ)
    {zStar' : ιp → ℝ} {γStar' : ιm → ℝ}
    (hCP' : IsLogDomainCentralPath H c A b (longstepGuardedStep H c A b η_f state).2 zStar' γStar')
    (hPos' : 0 < (longstepGuardedStep H c A b η_f state).2) :
    centralPathPotential (longstepGuardedStep H c A b η_f state).1 γStar' ≤
      centralPathPotential state.1 γStar' := by
  classical
  by_cases hStop : state.2 ≤ η_f ∧ ‖logDomainNewtonDir H c A b state.2 state.1‖ ≤ 1
  · have hStepEq : longstepGuardedStep H c A b η_f state = state := by
      rw [longstepGuardedStep_def]
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hStop h)
    rw [hStepEq]
  · set η' := (longstepGuardedStep H c A b η_f state).2
    set d := logDomainNewtonDir H c A b η' state.1
    set t := 1 / max 1 (‖d‖ ^ 2)
    have hStepEq := longstepGuardedStep_fst_of_not_stop H c A b η_f state hStop
    change (longstepGuardedStep H c A b η_f state).1 = state.1 + t • d at hStepEq
    have hDamp := centralPathPotential_damped_newton_le hH hHA hPos' hCP' state.1
    change centralPathPotential (state.1 + t • d) γStar' ≤
        (1 - t / 8) * centralPathPotential state.1 γStar' at hDamp
    rw [← hStepEq] at hDamp
    have htNonneg : 0 ≤ t := by positivity
    exact hDamp.trans (mul_le_of_le_one_left (centralPathPotential_nonneg _ _) (by linarith))

private lemma guarded_step_potential_contract [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {A : Matrix ιm ιp ℝ}
    (hH : H.PosSemidef) (hHA : (Aᵀ * A + H).PosDef)
    {c : ιp → ℝ} {b : ιm → ℝ} (η_f : ℝ) (state : (ιm → ℝ) × ℝ)
    (hNotStop : ¬ (state.2 ≤ η_f ∧ ‖logDomainNewtonDir H c A b state.2 state.1‖ ≤ 1))
    {zStar' : ιp → ℝ} {γStar' : ιm → ℝ}
    (hCP' : IsLogDomainCentralPath H c A b (longstepGuardedStep H c A b η_f state).2 zStar' γStar')
    (hPos' : 0 < (longstepGuardedStep H c A b η_f state).2) :
    let d := logDomainNewtonDir H c A b (longstepGuardedStep H c A b η_f state).2 state.1
    let t := 1 / max 1 (‖d‖ ^ 2)
    centralPathPotential (longstepGuardedStep H c A b η_f state).1 γStar' ≤
      (1 - t / 8) * centralPathPotential state.1 γStar' := by
  intro d t
  have hStepEq := longstepGuardedStep_fst_of_not_stop H c A b η_f state hNotStop
  change (longstepGuardedStep H c A b η_f state).1 = state.1 + t • d at hStepEq
  have hDamp := centralPathPotential_damped_newton_le hH hHA hPos' hCP' state.1
  change centralPathPotential (state.1 + t • d) γStar' ≤
      (1 - t / 8) * centralPathPotential state.1 γStar' at hDamp
  rw [hStepEq]
  exact hDamp

private lemma iter_potential_upper_bound [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hH : H.PosSemidef)
    (hStrict : ∃ z₀ : ιp → ℝ, ∀ i : ιm, 0 < (A *ᵥ z₀ + b) i)
    (hSub : ∀ β : ℝ, Bornology.IsBounded
      { z : ιp → ℝ | (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z ≤ β ∧
        ∀ i : ιm, 0 ≤ (A *ᵥ z + b) i })
    (hHA : (Aᵀ * A + H).PosDef)
    {η₀ η_f : ℝ} (hη₀ : 0 < η₀) (hηf : 0 < η_f) (γ₀ : ιm → ℝ) :
    let η_min := min η₀ η_f
    let C_exp := Real.sqrt (Fintype.card ιm : ℝ) / Real.sqrt η_min
    let st := longstepGuardedIter H c A b η_f γ₀ η₀
    let γStar := fun k : ℕ ↦ cpGammaStar hH hStrict hSub (iter_eta_pos H c A b hη₀ hηf γ₀ k)
    ∀ k : ℕ,
      centralPathPotential (st k).1 (γStar k) + 2 * (Fintype.card ιm : ℝ) ≤
        Real.exp (C_exp * (Real.sqrt η₀ - Real.sqrt (st k).2)) *
          (centralPathPotential γ₀ (γStar 0) + 2 * (Fintype.card ιm : ℝ)) ∧
      centralPathPotential (st k).1 (γStar (k + 1)) + 2 * (Fintype.card ιm : ℝ) ≤
        Real.exp (C_exp * (Real.sqrt η₀ - Real.sqrt (st (k + 1)).2)) *
          (centralPathPotential γ₀ (γStar 0) + 2 * (Fintype.card ιm : ℝ)) := by
  intro η_min C_exp st γStar
  have hηMinPos : 0 < η_min := lt_min hη₀ hηf
  have hShift : ∀ k : ℕ,
      centralPathPotential (st k).1 (γStar (k + 1)) + 2 * (Fintype.card ιm : ℝ) ≤
        Real.exp (C_exp * (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2)) *
          (centralPathPotential (st k).1 (γStar k) + 2 * (Fintype.card ιm : ℝ)) := by
    intro k
    have hMinK := (longstepGuardedIter_eta_bounds H c A b η_f γ₀ η₀ k).1
    have hMinK1 := (longstepGuardedIter_eta_bounds H c A b η_f γ₀ η₀ (k + 1)).1
    have hAnti := (longstepGuardedIter_eta_bounds H c A b η_f γ₀ η₀ k).2.2
    have hSqrtLe : Real.sqrt (st (k + 1)).2 ≤ Real.sqrt (st k).2 := Real.sqrt_le_sqrt hAnti
    have hAbs : |Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2| =
        Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2 := abs_of_nonneg (sub_nonneg.mpr hSqrtLe)
    have hSc := centralPathPotential_change_shift_le hH hηMinPos hMinK hMinK1
      (cp_spec hH hStrict hSub (iter_eta_pos H c A b hη₀ hηf γ₀ k))
      (cp_spec hH hStrict hSub (iter_eta_pos H c A b hη₀ hηf γ₀ (k + 1)))
      (st k).1
    rw [hAbs] at hSc
    exact hSc
  have hMain : ∀ k : ℕ,
      centralPathPotential (st k).1 (γStar k) + 2 * (Fintype.card ιm : ℝ) ≤
        Real.exp (C_exp * (Real.sqrt η₀ - Real.sqrt (st k).2)) *
          (centralPathPotential γ₀ (γStar 0) + 2 * (Fintype.card ιm : ℝ)) := by
    intro k
    induction k with
    | zero =>
      simp only [st, longstepGuardedIter_zero, sub_self, mul_zero, Real.exp_zero, one_mul, le_refl]
    | succ k ih =>
      have hMid := hShift k
      have hStepLe := guarded_step_potential_le hH hHA η_f (st k)
        (cp_spec hH hStrict hSub (iter_eta_pos H c A b hη₀ hηf γ₀ (k + 1)))
        (iter_eta_pos H c A b hη₀ hηf γ₀ (k + 1))
      rw [← longstepGuardedIter_succ] at hStepLe
      have hMul := mul_le_mul_of_nonneg_left ih
        (Real.exp_pos (C_exp * (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2))).le
      have hExpProd : Real.exp (C_exp * (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2)) *
          Real.exp (C_exp * (Real.sqrt η₀ - Real.sqrt (st k).2)) =
          Real.exp (C_exp * (Real.sqrt η₀ - Real.sqrt (st (k + 1)).2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hRhsEq : Real.exp (C_exp * (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2)) *
          (Real.exp (C_exp * (Real.sqrt η₀ - Real.sqrt (st k).2)) *
            (centralPathPotential γ₀ (γStar 0) + 2 * (Fintype.card ιm : ℝ))) =
          Real.exp (C_exp * (Real.sqrt η₀ - Real.sqrt (st (k + 1)).2)) *
            (centralPathPotential γ₀ (γStar 0) + 2 * (Fintype.card ιm : ℝ)) := by
        rw [← mul_assoc, hExpProd]
      linarith
  intro k
  refine ⟨hMain k, ?_⟩
  have hMid := hShift k
  have hMul := mul_le_mul_of_nonneg_left (hMain k)
    (Real.exp_pos (C_exp * (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2))).le
  have hExpProd : Real.exp (C_exp * (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2)) *
      Real.exp (C_exp * (Real.sqrt η₀ - Real.sqrt (st k).2)) =
      Real.exp (C_exp * (Real.sqrt η₀ - Real.sqrt (st (k + 1)).2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  exact (hMid.trans hMul).trans_eq (by rw [← mul_assoc, hExpProd])

private lemma eta_pow_le_of_good_card {f : ℕ → ℝ} (hfAnti : Antitone f)
    {θ η_f : ℝ} (hθ0 : 0 ≤ θ)
    (n : ℕ) (S : Finset ℕ) (hSub : S ⊆ Finset.range n)
    (hDrop : ∀ k ∈ S, f (k + 2) ≤ max η_f (θ * f (k + 1)))
    (hEnd : η_f < f (n + 1)) :
    f (n + 1) ≤ θ ^ S.card * f 0 := by
  induction n generalizing S with
  | zero =>
    have hEmpty : S = ∅ := Finset.subset_empty.mp (by simpa using hSub)
    subst hEmpty
    simpa using hfAnti (Nat.zero_le 1)
  | succ n ih =>
    by_cases hn : n ∈ S
    · set S' := S.erase n
      have hSub' : S' ⊆ Finset.range n := fun k hk ↦ by
        have hk' := Finset.mem_erase.mp hk
        have hkR := Finset.mem_range.mp (hSub hk'.2)
        exact Finset.mem_range.mpr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hkR) hk'.1)
      have hDrop' : ∀ k ∈ S', f (k + 2) ≤ max η_f (θ * f (k + 1)) :=
        fun k hk ↦ hDrop k (Finset.mem_of_mem_erase hk)
      have hStepDrop := hDrop n hn
      have hLeTheta : f (n + 2) ≤ θ * f (n + 1) := by
        rcases le_max_iff.mp hStepDrop with hLe | hLe
        · exact absurd hEnd (not_lt.mpr hLe)
        · exact hLe
      have hEnd' : η_f < f (n + 1) := lt_of_lt_of_le hEnd (hfAnti (Nat.le_succ (n + 1)))
      have hIH := ih S' hSub' hDrop' hEnd'
      have hCard : S'.card + 1 = S.card := Finset.card_erase_add_one hn
      calc
        f (n + 2) ≤ θ * f (n + 1) := hLeTheta
        _ ≤ θ * (θ ^ S'.card * f 0) := mul_le_mul_of_nonneg_left hIH hθ0
        _ = θ ^ S.card * f 0 := by rw [← hCard, pow_succ']; ring
    · have hSub' : S ⊆ Finset.range n := fun k hk ↦ by
        have hkR := Finset.mem_range.mp (hSub hk)
        exact Finset.mem_range.mpr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hkR)
          (fun hEq ↦ hn (hEq ▸ hk)))
      have hEnd' : η_f < f (n + 1) := lt_of_lt_of_le hEnd (hfAnti (Nat.le_succ (n + 1)))
      have hIH := ih S hSub' hDrop hEnd'
      exact (hfAnti (Nat.le_succ (n + 1))).trans hIH

/-- **Global finite termination and convergence of the guarded LDIPM longstep iteration**:
under $H \succeq 0$, strict primal feasibility, bounded feasible sublevel sets, and
$A^\top A + H \succ 0$, for every initial $(\gamma_0, \eta_0)$ with $\eta_0 > 0$ and every
tolerance floor $\eta_f > 0$, `longstepGuardedIter` terminates in finitely many steps at a state
$(\gamma_K, \eta_K)$ satisfying $0 < \eta_K \le \eta_f$, $\lVert d(\gamma_K, \eta_K) \rVert_\infty
\le 1$, primal feasibility $A z(\gamma_K, \eta_K) + b \ge 0$, and $m \eta_K$-suboptimality. -/
theorem longstepGuardedIter_terminates [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hH : H.PosSemidef)
    (hStrict : ∃ z₀ : ιp → ℝ, ∀ i : ιm, 0 < (A *ᵥ z₀ + b) i)
    (hSub : ∀ β : ℝ, Bornology.IsBounded
      { z : ιp → ℝ | (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z ≤ β ∧
        ∀ i : ιm, 0 ≤ (A *ᵥ z + b) i })
    (hHA : (Aᵀ * A + H).PosDef)
    {η₀ η_f : ℝ} (hη₀ : 0 < η₀) (hηf : 0 < η_f)
    (γ₀ : ιm → ℝ) :
    ∃ K : ℕ,
      let state := longstepGuardedIter H c A b η_f γ₀ η₀ K
      let z := logDomainNewtonPrimal H c A b state.2 state.1
      0 < state.2 ∧
        state.2 ≤ η_f ∧
        ‖logDomainNewtonDir H c A b state.2 state.1‖ ≤ 1 ∧
        (∀ i : ιm, 0 ≤ (A *ᵥ z + b) i) ∧
        (∀ z' : ιp → ℝ, (∀ i : ιm, 0 ≤ (A *ᵥ z' + b) i) →
          (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z ≤
            (1 / 2 : ℝ) * (z' ⬝ᵥ (H *ᵥ z')) + c ⬝ᵥ z' + (Fintype.card ιm : ℝ) * state.2) := by
  have hTerm : ∃ K : ℕ,
      let st := longstepGuardedIter H c A b η_f γ₀ η₀ K
      st.2 ≤ η_f ∧ ‖logDomainNewtonDir H c A b st.2 st.1‖ ≤ 1 := by
    by_contra hNoStop
    push Not at hNoStop
    set st := longstepGuardedIter H c A b η_f γ₀ η₀
    set γStar := fun k : ℕ ↦ cpGammaStar hH hStrict hSub (iter_eta_pos H c A b hη₀ hηf γ₀ k)
    set Ψ := fun k : ℕ ↦ centralPathPotential (st k).1 (γStar k)
    set Ψ_mid := fun k : ℕ ↦ centralPathPotential (st k).1 (γStar (k + 1))
    set η_min := min η₀ η_f
    set C_exp := Real.sqrt (Fintype.card ιm : ℝ) / Real.sqrt η_min
    set M_Ψ := Real.exp (C_exp * Real.sqrt η₀) *
      (centralPathPotential γ₀ (γStar 0) + 2 * (Fintype.card ιm : ℝ))
    have hMNonneg : 0 ≤ M_Ψ := by
      have hP0 := centralPathPotential_nonneg γ₀ (γStar 0)
      positivity
    have hBound := iter_potential_upper_bound hH hStrict hSub hHA hη₀ hηf γ₀
    have hBaseNonneg : 0 ≤ centralPathPotential γ₀ (γStar 0) + 2 * (Fintype.card ιm : ℝ) := by
      have hP0 := centralPathPotential_nonneg γ₀ (γStar 0)
      positivity
    have hPsi2mLeM : ∀ k : ℕ, Ψ k + 2 * (Fintype.card ιm : ℝ) ≤ M_Ψ := fun k ↦ by
      have hExpLe : Real.exp (C_exp * (Real.sqrt η₀ - Real.sqrt (st k).2)) ≤
          Real.exp (C_exp * Real.sqrt η₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
          (by positivity))
      exact (hBound k).1.trans (mul_le_mul_of_nonneg_right hExpLe hBaseNonneg)
    have hPsiMidLeM : ∀ k : ℕ, Ψ_mid k ≤ M_Ψ := fun k ↦ by
      have hExpLe : Real.exp (C_exp * (Real.sqrt η₀ - Real.sqrt (st (k + 1)).2)) ≤
          Real.exp (C_exp * Real.sqrt η₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
          (by positivity))
      have h2m : 0 ≤ 2 * (Fintype.card ιm : ℝ) := by positivity
      linarith [(hBound k).2, mul_le_mul_of_nonneg_right hExpLe hBaseNonneg]
    set D_max := Real.sqrt ((M_Ψ / 2) * (M_Ψ / 2 + 2)) + M_Ψ / 2
    set t_min := 1 / max 1 (D_max ^ 2)
    have htMinPos : 0 < t_min := by positivity
    have hStepContract : ∀ k : ℕ, Ψ (k + 1) ≤ (1 - t_min / 8) * Ψ_mid k := fun k ↦ by
      have hC := guarded_step_potential_contract hH hHA η_f (st k) (hNoStop k)
        (cp_spec hH hStrict hSub (iter_eta_pos H c A b hη₀ hηf γ₀ (k + 1)))
        (iter_eta_pos H c A b hη₀ hηf γ₀ (k + 1))
      dsimp only at hC
      rw [← longstepGuardedIter_succ] at hC
      set d_k := logDomainNewtonDir H c A b (st (k + 1)).2 (st k).1
      set t_k := 1 / max 1 (‖d_k‖ ^ 2)
      have hDirBound : ‖d_k‖ ≤ D_max := by
        have hDB := norm_newtonDir_le_of_potential hH hHA (iter_eta_pos H c A b hη₀ hηf γ₀ (k + 1))
          (cp_spec hH hStrict hSub (iter_eta_pos H c A b hη₀ hηf γ₀ (k + 1))) (st k).1
        change ‖d_k‖ ≤ Real.sqrt ((Ψ_mid k / 2) * (Ψ_mid k / 2 + 2)) + Ψ_mid k / 2 at hDB
        have hMidNonneg : 0 ≤ Ψ_mid k := centralPathPotential_nonneg _ _
        have hMidLe : Ψ_mid k ≤ M_Ψ := hPsiMidLeM k
        have hProdLe : (Ψ_mid k / 2) * (Ψ_mid k / 2 + 2) ≤ (M_Ψ / 2) * (M_Ψ / 2 + 2) := by
          nlinarith
        have hSqrtLe := Real.sqrt_le_sqrt hProdLe
        exact hDB.trans (by dsimp only [D_max]; linarith)
      have hSqLe : ‖d_k‖ ^ 2 ≤ D_max ^ 2 := by
        have h0 : 0 ≤ ‖d_k‖ := norm_nonneg _
        nlinarith
      have htMinLe : t_min ≤ t_k :=
        one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
          (max_le_max_left 1 hSqLe)
      have hMulLe : (1 - t_k / 8) * Ψ_mid k ≤ (1 - t_min / 8) * Ψ_mid k :=
        mul_le_mul_of_nonneg_right (by linarith) (centralPathPotential_nonneg _ _)
      exact hC.trans hMulLe
    set C_total : ℝ := (Ψ 0 + M_Ψ * Real.exp (C_exp * Real.sqrt η₀) * C_exp * Real.sqrt η₀) /
      (t_min / 8)
    have hCTotalNonneg : 0 ≤ C_total := by
      have h0 : 0 ≤ Ψ 0 := centralPathPotential_nonneg _ _
      positivity
    have hSumMidLe : ∀ N : ℕ, ∑ k ∈ Finset.range N, Ψ_mid k ≤ C_total := fun N ↦ by
      have hEachStep : ∀ k : ℕ, (t_min / 8) * Ψ_mid k ≤ (Ψ k - Ψ (k + 1)) +
          M_Ψ * Real.exp (C_exp * Real.sqrt η₀) * C_exp *
            (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2) := fun k ↦ by
        have hMinK := (longstepGuardedIter_eta_bounds H c A b η_f γ₀ η₀ k).1
        have hMinK1 := (longstepGuardedIter_eta_bounds H c A b η_f γ₀ η₀ (k + 1)).1
        have hAnti := (longstepGuardedIter_eta_bounds H c A b η_f γ₀ η₀ k).2.2
        have hSqrtLe : Real.sqrt (st (k + 1)).2 ≤ Real.sqrt (st k).2 := Real.sqrt_le_sqrt hAnti
        have hSqrtKLe : Real.sqrt (st k).2 ≤ Real.sqrt η₀ :=
          Real.sqrt_le_sqrt (longstepGuardedIter_eta_bounds H c A b η_f γ₀ η₀ k).2.1
        have hDiffNonneg : 0 ≤ C_exp * (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hSqrtLe)
        have hDiffLe : C_exp * (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2) ≤
            C_exp * Real.sqrt η₀ :=
          mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (st (k + 1)).2]) (by positivity)
        have hExpDiff := exp_sub_one_le_mul_exp_of_nonneg hDiffNonneg hDiffLe
        have hSc := centralPathPotential_change_shift_le hH (lt_min hη₀ hηf) hMinK hMinK1
          (cp_spec hH hStrict hSub (iter_eta_pos H c A b hη₀ hηf γ₀ k))
          (cp_spec hH hStrict hSub (iter_eta_pos H c A b hη₀ hηf γ₀ (k + 1))) (st k).1
        have hAbs : |Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2| =
            Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2 := abs_of_nonneg (sub_nonneg.mpr hSqrtLe)
        rw [hAbs] at hSc
        change Ψ_mid k + 2 * (Fintype.card ιm : ℝ) ≤
            Real.exp (C_exp * (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2)) *
              (Ψ k + 2 * (Fintype.card ιm : ℝ)) at hSc
        have hExpGeOne : 0 ≤
            Real.exp (C_exp * (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2)) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp hDiffNonneg)
        have hMidDiff : Ψ_mid k - Ψ k ≤
            (Real.exp (C_exp * (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2)) - 1) * M_Ψ := by
          have h1 := mul_le_mul_of_nonneg_left (hPsi2mLeM k) hExpGeOne
          linarith
        have hMulM : (Real.exp (C_exp * (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2)) - 1) *
            M_Ψ ≤ M_Ψ * Real.exp (C_exp * Real.sqrt η₀) * C_exp *
              (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2) := by
          have h1 := mul_le_mul_of_nonneg_right hExpDiff hMNonneg
          linarith
        linarith [hStepContract k]
      have hSum := Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ hEachStep k
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at hSum
      have hTelPsi : ∑ k ∈ Finset.range N, (Ψ k - Ψ (k + 1)) = Ψ 0 - Ψ N :=
        Finset.sum_range_sub' Ψ N
      have hTelSqrt : ∑ k ∈ Finset.range N,
          M_Ψ * Real.exp (C_exp * Real.sqrt η₀) * C_exp *
            (Real.sqrt (st k).2 - Real.sqrt (st (k + 1)).2) =
          M_Ψ * Real.exp (C_exp * Real.sqrt η₀) * C_exp *
            (Real.sqrt η₀ - Real.sqrt (st N).2) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ Real.sqrt (st k).2) N]
        simp [st]
      rw [hTelPsi, hTelSqrt] at hSum
      have hPsiNNonneg : 0 ≤ Ψ N := centralPathPotential_nonneg _ _
      have hSqrtNNonneg : 0 ≤ Real.sqrt (st N).2 := Real.sqrt_nonneg _
      have hRhsLe : Ψ 0 - Ψ N + M_Ψ * Real.exp (C_exp * Real.sqrt η₀) * C_exp *
          (Real.sqrt η₀ - Real.sqrt (st N).2) ≤
          Ψ 0 + M_Ψ * Real.exp (C_exp * Real.sqrt η₀) * C_exp * Real.sqrt η₀ := by
        have hProdNonneg : 0 ≤ M_Ψ * Real.exp (C_exp * Real.sqrt η₀) * C_exp := by positivity
        nlinarith
      have hDivPos : 0 < t_min / 8 := by positivity
      exact (le_div_iff₀' hDivPos).mpr (hSum.trans hRhsLe)
    set K_bad : ℕ := Nat.floor (6 * C_total)
    set θ : ℝ := longstepDropRatio (Fintype.card ιm)
    have hθPos : 0 < θ := longstepDropRatio_pos _
    have hθLtOne : θ < 1 := longstepDropRatio_lt_one _
    obtain ⟨R, hRLt⟩ := exists_pow_lt_of_lt_one (div_pos hηf hη₀) hθLtOne
    have hRPow : θ ^ R * η₀ < η_f := by
      rwa [lt_div_iff₀ hη₀] at hRLt
    set N : ℕ := K_bad + R + 2
    set bad := (Finset.range (N - 1)).filter (fun k ↦ (1 / 6 : ℝ) < Ψ_mid k)
    set good := (Finset.range (N - 1)).filter (fun k ↦ Ψ_mid k ≤ (1 / 6 : ℝ))
    have hBadCard : bad.card ≤ K_bad := by
      by_contra hGt
      push Not at hGt
      have hCardGe : (K_bad + 1 : ℝ) ≤ (bad.card : ℝ) := by exact_mod_cast hGt
      have hSumBad : (bad.card : ℝ) * (1 / 6 : ℝ) ≤ ∑ k ∈ bad, Ψ_mid k := by
        calc
          (bad.card : ℝ) * (1 / 6 : ℝ) = ∑ _ ∈ bad, (1 / 6 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ bad, Ψ_mid k := Finset.sum_le_sum fun k hk ↦
            (Finset.mem_filter.mp hk).2.le
      have hSubSum : ∑ k ∈ bad, Ψ_mid k ≤ ∑ k ∈ Finset.range (N - 1), Ψ_mid k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun k _ _ ↦ centralPathPotential_nonneg _ _
      have hTot := (hSumMidLe (N - 1))
      have hFloor : 6 * C_total < (K_bad + 1 : ℝ) := Nat.lt_floor_add_one (6 * C_total)
      linarith
    have hGoodCard : good.card ≤ R := by
      by_cases hEmpty : good = ∅
      · rw [hEmpty, Finset.card_empty]
        exact Nat.zero_le R
      · have hNe : good.Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
        set k_max := good.max' hNe
        have hkMaxMem : k_max ∈ good := Finset.max'_mem good hNe
        set good' := good.erase k_max
        have hSubGood' : good' ⊆ Finset.range k_max := fun k hk ↦ by
          have hk' := Finset.mem_erase.mp hk
          have hkLe := Finset.le_max' good k hk'.2
          exact Finset.mem_range.mpr (lt_of_le_of_ne hkLe hk'.1)
        have hGoodInfo : ∀ k ∈ good, η_f < (st (k + 1)).2 ∧
            (st (k + 2)).2 ≤ max η_f (θ * (st (k + 1)).2) := fun k hk ↦ by
          have hPsiMidLe : Ψ_mid k ≤ 1 / 6 := (Finset.mem_filter.mp hk).2
          have hPsiNext : Ψ (k + 1) ≤ 1 / 6 := by
            have hSC := hStepContract k
            have hMidNonneg : 0 ≤ Ψ_mid k := centralPathPotential_nonneg _ _
            nlinarith
          have hDirNext : ‖logDomainNewtonDir H c A b (st (k + 1)).2 (st (k + 1)).1‖ ≤ 1 / 2 :=
            norm_newtonDir_le_half_of_potential hH hHA (iter_eta_pos H c A b hη₀ hηf γ₀ (k + 1))
              (cp_spec hH hStrict hSub (iter_eta_pos H c A b hη₀ hηf γ₀ (k + 1))) hPsiNext
          have hNotStopNext := hNoStop (k + 1)
          have hEtaGt : η_f < (st (k + 1)).2 := by
            by_contra hLe
            push Not at hLe
            exact hNotStopNext ⟨hLe, hDirNext.trans (by norm_num)⟩
          have hEx := exists_le_mul_norm_logDomainNewtonDir_le_one hH hHA
            (iter_eta_pos H c A b hη₀ hηf γ₀ (k + 1)) (st (k + 1)).1 hDirNext
          have hStepNext : (st (k + 2)).2 ≤ max η_f (θ * (st (k + 1)).2) := by
            classical
            rw [show st (k + 2) = longstepGuardedStep H c A b η_f (st (k + 1)) from rfl,
              longstepGuardedStep_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hNotStopNext)]
            dsimp only
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hEx.1 h)]
            have hInfLe := hEx.2
            rw [longstepEtaStar_def] at hInfLe
            exact (min_le_right _ _).trans (max_le_max_left η_f hInfLe)
          exact ⟨hEtaGt, hStepNext⟩
        have hDropGood' : ∀ k ∈ good', (st (k + 2)).2 ≤ max η_f (θ * (st (k + 1)).2) :=
          fun k hk ↦ (hGoodInfo k (Finset.mem_of_mem_erase hk)).2
        have hEndMax : η_f < (st (k_max + 1)).2 := (hGoodInfo k_max hkMaxMem).1
        have hPowLe := eta_pow_le_of_good_card
          (longstepGuardedIter_antitone_eta H c A b η_f γ₀ η₀) hθPos.le
          k_max good' hSubGood' hDropGood' hEndMax
        change (st (k_max + 1)).2 ≤ θ ^ good'.card * η₀ at hPowLe
        have hPowLt : θ ^ good'.card * η₀ > η_f := hEndMax.trans_le hPowLe
        have hGood'LtR : good'.card < R := by
          by_contra hGe
          push Not at hGe
          have hPowMono : θ ^ good'.card ≤ θ ^ R :=
            pow_le_pow_of_le_one hθPos.le hθLtOne.le hGe
          have hMulMono : θ ^ good'.card * η₀ ≤ θ ^ R * η₀ :=
            mul_le_mul_of_nonneg_right hPowMono hη₀.le
          linarith
        have hCardEq : good'.card + 1 = good.card := Finset.card_erase_add_one hkMaxMem
        omega
    have hUnion : Finset.range (N - 1) = bad ∪ good := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, bad, good]
      constructor
      · intro hk
        rcases lt_or_ge (1 / 6 : ℝ) (Ψ_mid k) with hLt | hGe
        · exact Or.inl ⟨hk, hLt⟩
        · exact Or.inr ⟨hk, hGe⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hCardRange : (Finset.range (N - 1)).card ≤ bad.card + good.card := by
      rw [hUnion]
      exact Finset.card_union_le bad good
    rw [Finset.card_range] at hCardRange
    omega
  obtain ⟨K, hStop⟩ := hTerm
  have hPosK : 0 < (longstepGuardedIter H c A b η_f γ₀ η₀ K).2 :=
    iter_eta_pos H c A b hη₀ hηf γ₀ K
  have hOut := longstep_output_feasible_and_suboptimal hH hHA c b hPosK hStop.1
    (longstepGuardedIter H c A b η_f γ₀ η₀ K).1 hStop.2
  exact ⟨K, hPosK, hOut⟩

/-- Constructive stopping-time index for `longstepGuardedIter` using `Nat.find`. -/
@[expose] noncomputable def longstepGuardedStopIter [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η_f : ℝ) (γ₀ : ιm → ℝ) (η₀ : ℝ) : ℕ := by
  classical
  exact if h : ∃ K : ℕ,
      let st := longstepGuardedIter H c A b η_f γ₀ η₀ K
      0 < st.2 ∧ st.2 ≤ η_f ∧ ‖logDomainNewtonDir H c A b st.2 st.1‖ ≤ 1
    then Nat.find h else 0

/-- Definitional formula for `longstepGuardedStopIter`. -/
theorem longstepGuardedStopIter_def [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    (H : Matrix ιp ιp ℝ) (c : ιp → ℝ) (A : Matrix ιm ιp ℝ) (b : ιm → ℝ)
    (η_f : ℝ) (γ₀ : ιm → ℝ) (η₀ : ℝ) :
    longstepGuardedStopIter H c A b η_f γ₀ η₀ =
      (by
        classical
        exact if h : ∃ K : ℕ,
            let st := longstepGuardedIter H c A b η_f γ₀ η₀ K
            0 < st.2 ∧ st.2 ≤ η_f ∧ ‖logDomainNewtonDir H c A b st.2 st.1‖ ≤ 1
          then Nat.find h else 0) := rfl

/-- **Constructive finite-termination and suboptimality guarantee at `longstepGuardedStopIter`**. -/
theorem longstepGuardedStopIter_spec [Fintype ιp] [Fintype ιm]
    [DecidableEq ιp] [DecidableEq ιm]
    {H : Matrix ιp ιp ℝ} {c : ιp → ℝ} {A : Matrix ιm ιp ℝ} {b : ιm → ℝ}
    (hH : H.PosSemidef)
    (hStrict : ∃ z₀ : ιp → ℝ, ∀ i : ιm, 0 < (A *ᵥ z₀ + b) i)
    (hSub : ∀ β : ℝ, Bornology.IsBounded
      { z : ιp → ℝ | (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z ≤ β ∧
        ∀ i : ιm, 0 ≤ (A *ᵥ z + b) i })
    (hHA : (Aᵀ * A + H).PosDef)
    {η₀ η_f : ℝ} (hη₀ : 0 < η₀) (hηf : 0 < η_f)
    (γ₀ : ιm → ℝ) :
    let K := longstepGuardedStopIter H c A b η_f γ₀ η₀
    let st := longstepGuardedIter H c A b η_f γ₀ η₀ K
    let z := logDomainNewtonPrimal H c A b st.2 st.1
    0 < st.2 ∧
      st.2 ≤ η_f ∧
      ‖logDomainNewtonDir H c A b st.2 st.1‖ ≤ 1 ∧
      (∀ i : ιm, 0 ≤ (A *ᵥ z + b) i) ∧
      (∀ z' : ιp → ℝ, (∀ i : ιm, 0 ≤ (A *ᵥ z' + b) i) →
        (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c ⬝ᵥ z ≤
          (1 / 2 : ℝ) * (z' ⬝ᵥ (H *ᵥ z')) + c ⬝ᵥ z' + (Fintype.card ιm : ℝ) * st.2) := by
  classical
  have hEx : ∃ K : ℕ,
      let st := longstepGuardedIter H c A b η_f γ₀ η₀ K
      0 < st.2 ∧ st.2 ≤ η_f ∧ ‖logDomainNewtonDir H c A b st.2 st.1‖ ≤ 1 := by
    obtain ⟨K, hPos, hLe, hDir, _⟩ :=
      longstepGuardedIter_terminates hH hStrict hSub hHA hη₀ hηf γ₀
    exact ⟨K, hPos, hLe, hDir⟩
  have hFind : let st := longstepGuardedIter H c A b η_f γ₀ η₀ (Nat.find hEx)
      0 < st.2 ∧ st.2 ≤ η_f ∧ ‖logDomainNewtonDir H c A b st.2 st.1‖ ≤ 1 :=
    Nat.find_spec hEx
  have hStopEq : longstepGuardedStopIter H c A b η_f γ₀ η₀ = Nat.find hEx := by
    rw [longstepGuardedStopIter_def]
    split_ifs with h
    · rfl
    · exact absurd hEx h
  intro K st z
  have hState : 0 < st.2 ∧ st.2 ≤ η_f ∧ ‖logDomainNewtonDir H c A b st.2 st.1‖ ≤ 1 := by
    simpa only [K, st, hStopEq] using hFind
  have hOut := longstep_output_feasible_and_suboptimal hH hHA c b hState.1 hState.2.1 st.1
    hState.2.2
  exact ⟨hState.1, hOut⟩

end GuardedLongstep

end Optimization.InteriorPoint
