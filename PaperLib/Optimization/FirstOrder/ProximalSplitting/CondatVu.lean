/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.ProximalSplitting.Operators

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import PaperLib.Analysis.Variational.InfimalConvolution
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Condat–Vũ Three-Operator Primal–Dual Splitting

This module develops Condat–Vũ three-operator primal–dual splitting on arbitrary real Hilbert
spaces `H₁` and `H₂` for composite convex saddle problems combining a smooth convex term
`f : H₁ → ℝ` with `L`-Lipschitz gradient `gradf`, a proper lower semicontinuous convex functional
`g : H₁ → EReal`, and a linearly composed functional `h ∘ K` with `h : H₂ → EReal` proper, lower
semicontinuous, and convex and `K : H₁ →L[ℝ] H₂` continuous linear, proved under standard Lean
axioms.

## Main definitions

- `PaperLib.Optimization.condatVuMetricOp`: the Condat–Vũ metric preconditioner
  `M_{σ,τ}(x, y) = (σ⁻¹ • x - K† y, -K x + τ⁻¹ • y)`.
- `PaperLib.Optimization.condatVuStep`: the primal-first Condat–Vũ splitting operator.
- `PaperLib.Optimization.condatVuIter`: the Condat–Vũ iteration sequence.
- `PaperLib.Optimization.IsCondatVuSaddle`: the Condat–Vũ primal–dual saddle inclusions.

## Main results

- `PaperLib.Optimization.condatVuMetricOp_def`, `PaperLib.Optimization.condatVuMetricOp_apply`,
  `PaperLib.Optimization.isMetricOperator_condatVuMetricOp`,
  `PaperLib.Optimization.schur_mul_norm_sq_le_inner_condatVuMetricOp`,
  `PaperLib.Optimization.schur_mul_norm_sq_le_metricNorm_sq`: spectral bounds under
  `σ⁻¹ - τ * ‖K‖ ^ 2 > 0` and the Schur-complement lower bound.
- `PaperLib.Optimization.condatVuStep_def`, `PaperLib.Optimization.condatVuStep_fst`,
  `PaperLib.Optimization.condatVuStep_snd`, `PaperLib.Optimization.condatVuStep_zero_grad`,
  `PaperLib.Optimization.condatVuStep_zero_grad_eq_swap_pdhgDualFirstStep`,
  `PaperLib.Optimization.isFixedPt_condatVuStep_zero_grad_iff_pdhgDualFirstStep`,
  `PaperLib.Optimization.not_condatVuStep_zero_grad_eq_pdhgDualFirstStep`,
  `PaperLib.Optimization.condatVuIter_def`, `PaperLib.Optimization.condatVuIter_zero`,
  `PaperLib.Optimization.condatVuIter_succ`: transposed equivalence to
  `PaperLib.Optimization.pdhgDualFirstStep` when `gradf = 0`.
- `PaperLib.Optimization.isCondatVuSaddle_def`, `PaperLib.Optimization.isCondatVuSaddle_iff`,
  `PaperLib.Optimization.mem_subdifferential_condatVuStep_fst`,
  `PaperLib.Optimization.mem_subdifferential_condatVuStep_snd`,
  `PaperLib.Optimization.isFixedPt_condatVuStep_iff`,
  `PaperLib.Optimization.isMinOn_of_isFixedPt_condatVuStep`: one-step proximal subdifferential
  inclusions, fixed-point characterization, and primal optimality.
- `PaperLib.Optimization.metricNorm_sub_condatVuStep_sq_add_le`,
  `PaperLib.Optimization.isMetricNonexpansive_condatVuStep`,
  `PaperLib.Optimization.isMetricAveraged_condatVuStep`,
  `PaperLib.Optimization.fejer_descent_condatVuStep`,
  `PaperLib.Optimization.sum_metricNorm_condatVuIter_sub_sq_le`,
  `PaperLib.Optimization.antitone_metricNorm_condatVuIter_sub`,
  `PaperLib.Optimization.metricNorm_condatVuIter_sub_le`,
  `PaperLib.Optimization.tendsto_condatVuIter_of_finiteDimensional`,
  `PaperLib.Optimization.hasLipschitzGrad_comp_continuousLinearMap`,
  `PaperLib.Optimization.exists_nontrivial_condatVu_not_isMetricNonexpansive_of_lt`: fundamental
  quadratic descent, metric nonexpansiveness and averagedness, Fejér monotonicity, `O((t+1)^{-1/2})`
  residual decay, finite-dimensional strong convergence, linear-pullback smoothness, and step-size
  sharpness.

## References

- L. Condat, *A Primal-Dual Splitting Method for Convex Optimization Involving Lipschitzian,
  Proximable and Linear Composite Terms*, J. Optim. Theory Appl. 158 (2013), 460–479,
  doi:10.1007/s10957-012-0245-9.
- B. C. Vũ, *A Splitting Algorithm for Dual Monotone Inclusions Involving Cocoercive Operators*,
  Adv. Comput. Math. 38 (2013), 667–681, doi:10.1007/s10444-011-9254-8.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, Cham, 2017, doi:10.1007/978-3-319-48311-5.
* Francesco Pivi, Jiachang Liu, Andrea Lodi, *First-Order Primal-Dual Repairs for Scalable
  Branch and Bound*, arXiv:2610.26509 (2026) (source licensed under CC BY 4.0).

## Tags

Condat-Vu, primal-dual splitting, proximal splitting, averaged operator, Hilbert space
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace PaperLib.Optimization

section CondatVuMetric

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- The **Condat–Vũ metric operator** on `WithLp 2 (H₁ × H₂)`:
`M (x, y) = (σ⁻¹ • x - K† y, -K x + τ⁻¹ • y)`, realized as `pdhgMetricOp (-K) σ τ`. -/
@[expose]
noncomputable def condatVuMetricOp (K : H₁ →L[ℝ] H₂) (σ τ : ℝ≥0) :
    WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
  pdhgMetricOp (-K) σ τ

/-- Definitional formula for `PaperLib.Optimization.condatVuMetricOp`. -/
theorem condatVuMetricOp_def (K : H₁ →L[ℝ] H₂) (σ τ : ℝ≥0) :
    condatVuMetricOp K σ τ = pdhgMetricOp (-K) σ τ :=
  rfl

/-- Coordinatewise application formula for `PaperLib.Optimization.condatVuMetricOp`. -/
@[simp, grind =]
theorem condatVuMetricOp_apply (K : H₁ →L[ℝ] H₂) (σ τ : ℝ≥0) (z : WithLp 2 (H₁ × H₂)) :
    condatVuMetricOp K σ τ z =
      WithLp.toLp 2
        ((σ : ℝ)⁻¹ • z.ofLp.1 - ContinuousLinearMap.adjoint K z.ofLp.2,
          -K z.ofLp.1 + (τ : ℝ)⁻¹ • z.ofLp.2) := by
  rw [condatVuMetricOp_def, pdhgMetricOp_apply, map_neg]
  simp [sub_eq_add_neg]

/-- **Spectral positive definiteness of the Condat–Vũ metric**: whenever `0 < σ`, `0 < τ`, and
`0 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2`, `condatVuMetricOp K σ τ` is a symmetric positive-definite
metric operator with spectral bounds `(1 - √(σ * τ) * ‖K‖) * min σ⁻¹ τ⁻¹` and
`(1 + √(σ * τ) * ‖K‖) * max σ⁻¹ τ⁻¹`. -/
theorem isMetricOperator_condatVuMetricOp {K : H₁ →L[ℝ] H₂} {σ τ : ℝ≥0}
    (hσ : 0 < σ) (hτ : 0 < τ) (hstep : 0 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) :
    MonotoneOperator.IsMetricOperator (condatVuMetricOp K σ τ)
      ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖K‖) * min (σ : ℝ)⁻¹ (τ : ℝ)⁻¹)
      ((1 + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖K‖) * max (σ : ℝ)⁻¹ (τ : ℝ)⁻¹) := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hlt : (τ : ℝ) * ‖K‖ ^ 2 < (σ : ℝ)⁻¹ := sub_pos.mp hstep
  have hstep' : (σ : ℝ) * (τ : ℝ) * ‖-K‖ ^ 2 < 1 := by
    rw [norm_neg, mul_assoc]
    calc (σ : ℝ) * ((τ : ℝ) * ‖K‖ ^ 2)
        < (σ : ℝ) * (σ : ℝ)⁻¹ := mul_lt_mul_of_pos_left hlt hσ'
      _ = 1 := mul_inv_cancel₀ hσ'.ne'
  have hM := isMetricOperator_pdhgMetricOp hσ hτ hstep'
  rwa [← condatVuMetricOp_def, norm_neg] at hM

/-- **Schur-complement inner-product bound**: for `0 < τ` and any `z : WithLp 2 (H₁ × H₂)`,
`((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) * ‖z.ofLp.1‖ ^ 2 ≤ ⟪z, condatVuMetricOp K σ τ z⟫_ℝ`. -/
theorem schur_mul_norm_sq_le_inner_condatVuMetricOp (K : H₁ →L[ℝ] H₂) (σ : ℝ≥0) {τ : ℝ≥0}
    (hτ : 0 < τ) (z : WithLp 2 (H₁ × H₂)) :
    ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) * ‖z.ofLp.1‖ ^ 2 ≤ ⟪z, condatVuMetricOp K σ τ z⟫_ℝ := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hquad : ⟪z, condatVuMetricOp K σ τ z⟫_ℝ =
      (σ : ℝ)⁻¹ * ‖z.ofLp.1‖ ^ 2 - 2 * ⟪K z.ofLp.1, z.ofLp.2⟫_ℝ + (τ : ℝ)⁻¹ * ‖z.ofLp.2‖ ^ 2 := by
    simp only [condatVuMetricOp_apply, WithLp.prod_inner_apply, inner_sub_right, inner_add_right,
      inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ContinuousLinearMap.adjoint_inner_right]
    rw [real_inner_comm (K z.ofLp.1) z.ofLp.2]
    ring
  have hcomp : (τ : ℝ)⁻¹ * ‖z.ofLp.2 - (τ : ℝ) • K z.ofLp.1‖ ^ 2 =
      (τ : ℝ)⁻¹ * ‖z.ofLp.2‖ ^ 2 - 2 * ⟪K z.ofLp.1, z.ofLp.2⟫_ℝ +
        (τ : ℝ) * ‖K z.ofLp.1‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm z.ofLp.2 (K z.ofLp.1), norm_smul,
      Real.norm_of_nonneg hτ'.le, mul_pow]
    field_simp [hτ'.ne']
  have hsq1 : 0 ≤ (τ : ℝ)⁻¹ * ‖z.ofLp.2 - (τ : ℝ) • K z.ofLp.1‖ ^ 2 := by positivity
  have hKz : ‖K z.ofLp.1‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖z.ofLp.1‖ ^ 2 := by
    have hle := K.le_opNorm z.ofLp.1
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [mul_pow] at hpow
  have hsq2 : 0 ≤ (τ : ℝ) * (‖K‖ ^ 2 * ‖z.ofLp.1‖ ^ 2 - ‖K z.ofLp.1‖ ^ 2) :=
    mul_nonneg hτ'.le (sub_nonneg.mpr hKz)
  linarith

/-- **Schur-complement metric-norm bound**: when `0 < σ`, `0 < τ`, and
`0 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2`, the primal component norm squared is bounded by
`((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) * ‖z.ofLp.1‖ ^ 2 ≤ metricNorm (condatVuMetricOp K σ τ) z ^ 2`. -/
theorem schur_mul_norm_sq_le_metricNorm_sq {K : H₁ →L[ℝ] H₂} {σ τ : ℝ≥0}
    (hσ : 0 < σ) (hτ : 0 < τ) (hstep : 0 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2)
    (z : WithLp 2 (H₁ × H₂)) :
    ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) * ‖z.ofLp.1‖ ^ 2 ≤
      MonotoneOperator.metricNorm (condatVuMetricOp K σ τ) z ^ 2 := by
  have hM := isMetricOperator_condatVuMetricOp hσ hτ hstep
  rw [MonotoneOperator.metricNorm_sq hM]
  exact schur_mul_norm_sq_le_inner_condatVuMetricOp K σ hτ z

end CondatVuMetric

section CondatVuStepAndIter

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Condat–Vũ primal–dual splitting operator** on `WithLp 2 (H₁ × H₂)`:
`xNext = prox_{σ g}(x - σ • (gradf x + K† y))`,
`yNext = prox_{τ h*}(y + τ • K (2 • xNext - x))`. -/
@[expose]
noncomputable def condatVuStep (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (σ τ : ℝ≥0) (z : WithLp 2 (H₁ × H₂)) : WithLp 2 (H₁ × H₂) :=
  let xNext := TauCeti.proximalMap g σ
    (z.ofLp.1 - (σ : ℝ) • (gradf z.ofLp.1 + ContinuousLinearMap.adjoint K z.ofLp.2))
  let yNext := TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H₂) h) τ
    (z.ofLp.2 + (τ : ℝ) • K ((2 : ℝ) • xNext - z.ofLp.1))
  WithLp.toLp 2 (xNext, yNext)

/-- Definitional formula for `PaperLib.Optimization.condatVuStep`. -/
theorem condatVuStep_def (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (σ τ : ℝ≥0) (z : WithLp 2 (H₁ × H₂)) :
    condatVuStep gradf g h K σ τ z =
      WithLp.toLp 2
        (TauCeti.proximalMap g σ
            (z.ofLp.1 - (σ : ℝ) • (gradf z.ofLp.1 + ContinuousLinearMap.adjoint K z.ofLp.2)),
          TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H₂) h) τ
            (z.ofLp.2 + (τ : ℝ) • K ((2 : ℝ) • TauCeti.proximalMap g σ
              (z.ofLp.1 - (σ : ℝ) • (gradf z.ofLp.1 + ContinuousLinearMap.adjoint K z.ofLp.2)) -
              z.ofLp.1))) :=
  rfl

/-- Primal coordinate of `PaperLib.Optimization.condatVuStep`. -/
theorem condatVuStep_fst (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (σ τ : ℝ≥0) (z : WithLp 2 (H₁ × H₂)) :
    (condatVuStep gradf g h K σ τ z).ofLp.1 =
      TauCeti.proximalMap g σ
        (z.ofLp.1 - (σ : ℝ) • (gradf z.ofLp.1 + ContinuousLinearMap.adjoint K z.ofLp.2)) :=
  rfl

/-- Dual coordinate of `PaperLib.Optimization.condatVuStep` in terms of its updated primal
coordinate. -/
theorem condatVuStep_snd (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (σ τ : ℝ≥0) (z : WithLp 2 (H₁ × H₂)) :
    (condatVuStep gradf g h K σ τ z).ofLp.2 =
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H₂) h) τ
        (z.ofLp.2 + (τ : ℝ) • K ((2 : ℝ) • (condatVuStep gradf g h K σ τ z).ofLp.1 -
          z.ofLp.1)) :=
  rfl

/-- Simplification of `PaperLib.Optimization.condatVuStep` when `gradf = 0`. -/
@[simp, grind =]
theorem condatVuStep_zero_grad (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (σ τ : ℝ≥0) (z : WithLp 2 (H₁ × H₂)) :
    condatVuStep 0 g h K σ τ z =
      WithLp.toLp 2
        (TauCeti.proximalMap g σ (z.ofLp.1 - (σ : ℝ) • ContinuousLinearMap.adjoint K z.ofLp.2),
          TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H₂) h) τ
            (z.ofLp.2 + (τ : ℝ) • K ((2 : ℝ) • TauCeti.proximalMap g σ
              (z.ofLp.1 - (σ : ℝ) • ContinuousLinearMap.adjoint K z.ofLp.2) - z.ofLp.1))) := by
  simp [condatVuStep_def]

/-- When `gradf = 0` and `g` is proper, convex, and lower semicontinuous, primal-first
`condatVuStep 0 g h K σ τ` coincides with dual-first `pdhgDualFirstStep` under primal–dual
transposition `(h*, g*, -K†, τ, σ)` via Fenchel–Moreau biconjugation `g** = g`. -/
theorem condatVuStep_zero_grad_eq_swap_pdhgDualFirstStep
    {g : H₁ → EReal} (h : H₂ → EReal) (K : H₁ →L[ℝ] H₂) (σ τ : ℝ≥0)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (z : WithLp 2 (H₁ × H₂)) :
    let w := pdhgDualFirstStep
      (TauCeti.fenchelConjugate (innerₗ H₂) h)
      (TauCeti.fenchelConjugate (innerₗ H₁) g)
      (-ContinuousLinearMap.adjoint K) τ σ (WithLp.toLp 2 (z.ofLp.2, z.ofLp.1))
    condatVuStep 0 g h K σ τ z = WithLp.toLp 2 (w.ofLp.2, w.ofLp.1) := by
  intro w
  have hbiconj :
      TauCeti.fenchelConjugate (innerₗ H₁) (TauCeti.fenchelConjugate (innerₗ H₁) g) = g :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hg_conv hg_lsc hg_prop.ne_bot
  have hw2 : w.ofLp.2 = (condatVuStep 0 g h K σ τ z).ofLp.1 := by
    rw [pdhgDualFirstStep_snd, hbiconj, condatVuStep_fst]
    simp [sub_eq_add_neg]
  have hw1 : w.ofLp.1 = (condatVuStep 0 g h K σ τ z).ofLp.2 := by
    rw [pdhgDualFirstStep_fst, hw2, condatVuStep_snd]
    simp [sub_eq_add_neg]
  exact (WithLp.ext_iff 2).mpr (Prod.ext hw2.symm hw1.symm)

private lemma zero_triple_oreal (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    TauCeti.IsProper (0 : H → EReal) ∧
      Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} ∧
      LowerSemicontinuous (0 : H → EReal) := by
  refine ⟨TauCeti.isProper_coe (0 : H → ℝ), fun p hp q hq a b ha hb _ ↦ ?_,
    continuous_const.lowerSemicontinuous⟩
  simp only [mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

/-- Because `condatVuStep 0` updates the primal coordinate first whereas `pdhgDualFirstStep`
updates the dual coordinate first, they do not identically coincide off fixed points without
primal–dual transposition. -/
theorem not_condatVuStep_zero_grad_eq_pdhgDualFirstStep :
    ¬ ∀ (g : EuclideanSpace ℝ (Fin 1) → EReal) (h : EuclideanSpace ℝ (Fin 1) → EReal)
        (K : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (σ τ : ℝ≥0)
        (z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      condatVuStep 0 g h K σ τ z = pdhgDualFirstStep g h K σ τ z := by
  intro hall
  let E := EuclideanSpace ℝ (Fin 1)
  let g : E → EReal := 0
  let h : E → EReal := TauCeti.erealIndicator ({0} : Set E)
  let K : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let z : WithLp 2 (E × E) := WithLp.toLp 2 (v, 0)
  obtain ⟨hg_prop, hg_conv, hg_lsc⟩ := zero_triple_oreal E
  have hhc_eq : TauCeti.fenchelConjugate (innerₗ E) h = (0 : E → EReal) := funext fun ξ ↦ by
    simp [h]
  have hprox0 : ∀ w : E, TauCeti.proximalMap (0 : E → EReal) 1 w = w := fun w ↦ by
    symm
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg_prop hg_conv hg_lsc zero_lt_one,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hg_prop hg_conv zero_lt_one,
      sub_self, smul_zero, TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ E) hg_prop]
    exact fun _ ↦ le_rfl
  have heq := congrArg (fun q : WithLp 2 (E × E) ↦ q.ofLp.1) (hall g h K 1 1 z)
  have hcv : (condatVuStep 0 g h K 1 1 z).ofLp.1 = v := by
    rw [condatVuStep_fst]
    simp [g, K, z, hprox0]
  have hpdhg : (pdhgDualFirstStep g h K 1 1 z).ofLp.1 = -v := by
    rw [pdhgDualFirstStep_fst, pdhgDualFirstStep_snd, hhc_eq, hprox0]
    simp [K, z, hprox0, two_smul, ContinuousLinearMap.adjoint_id]
  rw [hcv, hpdhg] at heq
  have h2v : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    calc v + v = v + -v := by rw [← heq]
      _ = 0 := add_neg_cancel v
  exact hv ((smul_eq_zero.mp h2v).resolve_left (by norm_num))

/-- **Condat–Vũ iteration sequence** `z (t + 1) = condatVuStep gradf g h K σ τ (z t)` initialized
at `z₀`. -/
@[expose]
noncomputable def condatVuIter (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (σ τ : ℝ≥0) (z₀ : WithLp 2 (H₁ × H₂)) (t : ℕ) :
    WithLp 2 (H₁ × H₂) :=
  (condatVuStep gradf g h K σ τ)^[t] z₀

/-- Definitional formula for `PaperLib.Optimization.condatVuIter`. -/
theorem condatVuIter_def (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (σ τ : ℝ≥0) (z₀ : WithLp 2 (H₁ × H₂)) (t : ℕ) :
    condatVuIter gradf g h K σ τ z₀ t = (condatVuStep gradf g h K σ τ)^[t] z₀ :=
  rfl

/-- Initial value of `PaperLib.Optimization.condatVuIter` at step `0`. -/
@[simp, grind =]
theorem condatVuIter_zero (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (σ τ : ℝ≥0) (z₀ : WithLp 2 (H₁ × H₂)) :
    condatVuIter gradf g h K σ τ z₀ 0 = z₀ :=
  rfl

/-- Successor recurrence of `PaperLib.Optimization.condatVuIter`. -/
@[simp, grind =]
theorem condatVuIter_succ (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (σ τ : ℝ≥0) (z₀ : WithLp 2 (H₁ × H₂)) (t : ℕ) :
    condatVuIter gradf g h K σ τ z₀ (t + 1) =
      condatVuStep gradf g h K σ τ (condatVuIter gradf g h K σ τ z₀ t) :=
  Function.iterate_succ_apply' (condatVuStep gradf g h K σ τ) t z₀

end CondatVuStepAndIter

section CondatVuSaddle

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Condat–Vũ primal–dual saddle inclusions** for `(x, y) ∈ H₁ × H₂`:
`-(gradf x + K† y) ∈ ∂g(x)` and `K x ∈ ∂h*(y)`. -/
@[expose]
def IsCondatVuSaddle (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (x : H₁) (y : H₂) : Prop :=
  -(gradf x + ContinuousLinearMap.adjoint K y) ∈ TauCeti.subdifferential (innerₗ H₁) g x ∧
    K x ∈ TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) h) y

/-- Definitional formula for `PaperLib.Optimization.IsCondatVuSaddle`. -/
theorem isCondatVuSaddle_def (gradf : H₁ → H₁) (g : H₁ → EReal) (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) (x : H₁) (y : H₂) :
    IsCondatVuSaddle gradf g h K x y =
      (-(gradf x + ContinuousLinearMap.adjoint K y) ∈ TauCeti.subdifferential (innerₗ H₁) g x ∧
        K x ∈ TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) h) y) :=
  rfl

/-- Subdifferential characterization of `PaperLib.Optimization.IsCondatVuSaddle`. -/
@[simp, grind =]
theorem isCondatVuSaddle_iff {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    {K : H₁ →L[ℝ] H₂} {x : H₁} {y : H₂} :
    IsCondatVuSaddle gradf g h K x y ↔
      -(gradf x + ContinuousLinearMap.adjoint K y) ∈ TauCeti.subdifferential (innerₗ H₁) g x ∧
        K x ∈ TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) h) y :=
  Iff.rfl

/-- **One-step primal subdifferential inclusion** for `condatVuStep`:
`σ⁻¹ • (z.1 - (T z).1) - gradf z.1 - K† z.2 ∈ ∂g((T z).1)`. -/
theorem mem_subdifferential_condatVuStep_fst (gradf : H₁ → H₁) {g : H₁ → EReal} (h : H₂ → EReal)
    (K : H₁ →L[ℝ] H₂) {σ : ℝ≥0} (τ : ℝ≥0)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hσ : 0 < σ) (z : WithLp 2 (H₁ × H₂)) :
    (σ : ℝ)⁻¹ • (z.ofLp.1 - (condatVuStep gradf g h K σ τ z).ofLp.1) -
        gradf z.ofLp.1 - ContinuousLinearMap.adjoint K z.ofLp.2 ∈
      TauCeti.subdifferential (innerₗ H₁) g (condatVuStep gradf g h K σ τ z).ofLp.1 := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hg_prop hg_conv hg_lsc hσ
    (z.ofLp.1 - (σ : ℝ) • (gradf z.ofLp.1 + ContinuousLinearMap.adjoint K z.ofLp.2))
  rw [← condatVuStep_fst gradf g h K σ τ z] at hsub
  have hrew :
      (σ : ℝ)⁻¹ •
          ((z.ofLp.1 - (σ : ℝ) • (gradf z.ofLp.1 + ContinuousLinearMap.adjoint K z.ofLp.2)) -
            (condatVuStep gradf g h K σ τ z).ofLp.1) =
        (σ : ℝ)⁻¹ • (z.ofLp.1 - (condatVuStep gradf g h K σ τ z).ofLp.1) -
          gradf z.ofLp.1 - ContinuousLinearMap.adjoint K z.ofLp.2 := by
    rw [show (z.ofLp.1 - (σ : ℝ) • (gradf z.ofLp.1 + ContinuousLinearMap.adjoint K z.ofLp.2)) -
        (condatVuStep gradf g h K σ τ z).ofLp.1 =
        (z.ofLp.1 - (condatVuStep gradf g h K σ τ z).ofLp.1) -
          (σ : ℝ) • (gradf z.ofLp.1 + ContinuousLinearMap.adjoint K z.ofLp.2) by abel,
      smul_sub, inv_smul_smul₀ hσ'.ne']
    abel
  rwa [hrew] at hsub

/-- **One-step dual subdifferential inclusion** for `condatVuStep`:
`τ⁻¹ • (z.2 - (T z).2) + K (2 • (T z).1 - z.1) ∈ ∂h*((T z).2)`. -/
theorem mem_subdifferential_condatVuStep_snd (gradf : H₁ → H₁) (g : H₁ → EReal) {h : H₂ → EReal}
    (K : H₁ →L[ℝ] H₂) (σ : ℝ≥0) {τ : ℝ≥0}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hτ : 0 < τ) (z : WithLp 2 (H₁ × H₂)) :
    (τ : ℝ)⁻¹ • (z.ofLp.2 - (condatVuStep gradf g h K σ τ z).ofLp.2) +
        K ((2 : ℝ) • (condatVuStep gradf g h K σ τ z).ofLp.1 - z.ofLp.1) ∈
      TauCeti.subdifferential (innerₗ H₂)
        (TauCeti.fenchelConjugate (innerₗ H₂) h)
        (condatVuStep gradf g h K σ τ z).ofLp.2 := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hhc_prop := TauCeti.isProper_fenchelConjugate_innerₗ hh_prop hh_conv hh_lsc
  have hhc_conv := TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) h
  have hhc_lsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ h
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hhc_prop hhc_conv hhc_lsc hτ
    (z.ofLp.2 + (τ : ℝ) • K ((2 : ℝ) • (condatVuStep gradf g h K σ τ z).ofLp.1 - z.ofLp.1))
  rw [← condatVuStep_snd gradf g h K σ τ z] at hsub
  have hrew :
      (τ : ℝ)⁻¹ •
          ((z.ofLp.2 + (τ : ℝ) • K ((2 : ℝ) • (condatVuStep gradf g h K σ τ z).ofLp.1 -
            z.ofLp.1)) - (condatVuStep gradf g h K σ τ z).ofLp.2) =
        (τ : ℝ)⁻¹ • (z.ofLp.2 - (condatVuStep gradf g h K σ τ z).ofLp.2) +
          K ((2 : ℝ) • (condatVuStep gradf g h K σ τ z).ofLp.1 - z.ofLp.1) := by
    rw [show (z.ofLp.2 + (τ : ℝ) • K ((2 : ℝ) • (condatVuStep gradf g h K σ τ z).ofLp.1 -
        z.ofLp.1)) - (condatVuStep gradf g h K σ τ z).ofLp.2 =
        (z.ofLp.2 - (condatVuStep gradf g h K σ τ z).ofLp.2) +
          (τ : ℝ) • K ((2 : ℝ) • (condatVuStep gradf g h K σ τ z).ofLp.1 - z.ofLp.1) by abel,
      smul_add, inv_smul_smul₀ hτ'.ne']
  rwa [hrew] at hsub

/-- **Saddle-point characterization of fixed points of `condatVuStep`**: for proper, convex, lower
semicontinuous `g, h` and `0 < σ, 0 < τ`, `z` is a fixed point of `condatVuStep gradf g h K σ τ`
if and only if `IsCondatVuSaddle gradf g h K z.ofLp.1 z.ofLp.2`. -/
theorem isFixedPt_condatVuStep_iff (gradf : H₁ → H₁) {g : H₁ → EReal} {h : H₂ → EReal}
    (K : H₁ →L[ℝ] H₂) {σ τ : ℝ≥0}
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hσ : 0 < σ) (hτ : 0 < τ) (z : WithLp 2 (H₁ × H₂)) :
    Function.IsFixedPt (condatVuStep gradf g h K σ τ) z ↔
      IsCondatVuSaddle gradf g h K z.ofLp.1 z.ofLp.2 := by
  have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hhc_prop := TauCeti.isProper_fenchelConjugate_innerₗ hh_prop hh_conv hh_lsc
  have hhc_conv := TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) h
  have hhc_lsc := TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ h
  constructor
  · intro hz
    have h1 : (condatVuStep gradf g h K σ τ z).ofLp.1 = z.ofLp.1 :=
      congrArg (fun q : WithLp 2 (H₁ × H₂) ↦ q.ofLp.1) hz
    have h2 : (condatVuStep gradf g h K σ τ z).ofLp.2 = z.ofLp.2 :=
      congrArg (fun q : WithLp 2 (H₁ × H₂) ↦ q.ofLp.2) hz
    have hx_sub := mem_subdifferential_condatVuStep_fst gradf h K τ hg_prop hg_conv hg_lsc hσ z
    have hy_sub := mem_subdifferential_condatVuStep_snd gradf g K σ hh_prop hh_conv hh_lsc hτ z
    rw [h1] at hx_sub
    rw [h1, h2] at hy_sub
    rw [sub_self, smul_zero, zero_sub] at hx_sub
    rw [sub_self, smul_zero, zero_add, two_smul, add_sub_cancel_right] at hy_sub
    refine isCondatVuSaddle_iff.mpr ⟨?_, hy_sub⟩
    simpa only [sub_eq_add_neg, neg_add_rev, add_comm] using hx_sub
  · rintro ⟨hx_sub, hy_sub⟩
    have hx_prox : TauCeti.proximalMap g σ
        (z.ofLp.1 - (σ : ℝ) • (gradf z.ofLp.1 + ContinuousLinearMap.adjoint K z.ofLp.2)) =
        z.ofLp.1 := by
      symm
      rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg_prop hg_conv hg_lsc hσ,
        TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hg_prop hg_conv hσ]
      simpa [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hσ'.ne'] using hx_sub
    have hy_prox : TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H₂) h) τ
        (z.ofLp.2 + (τ : ℝ) • K z.ofLp.1) = z.ofLp.2 := by
      symm
      rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hhc_prop hhc_conv hhc_lsc hτ,
        TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hhc_prop hhc_conv hτ]
      simpa [add_sub_cancel_left, inv_smul_smul₀ hτ'.ne'] using hy_sub
    change condatVuStep gradf g h K σ τ z = z
    refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
    · rw [condatVuStep_fst]
      exact hx_prox
    · rw [condatVuStep_snd, condatVuStep_fst, hx_prox, two_smul, add_sub_cancel_right]
      exact hy_prox

/-- When `gradf = 0`, fixed points of `condatVuStep 0 g h K σ τ` coincide with fixed points of
`pdhgDualFirstStep g h K σ τ`. -/
theorem isFixedPt_condatVuStep_zero_grad_iff_pdhgDualFirstStep
    {g : H₁ → EReal} {h : H₂ → EReal} (K : H₁ →L[ℝ] H₂) {σ τ : ℝ≥0}
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h) (hσ : 0 < σ) (hτ : 0 < τ) (z : WithLp 2 (H₁ × H₂)) :
    Function.IsFixedPt (condatVuStep 0 g h K σ τ) z ↔
      Function.IsFixedPt (pdhgDualFirstStep g h K σ τ) z := by
  rw [isFixedPt_condatVuStep_iff 0 K hg_prop hg_conv hg_lsc hh_prop hh_conv hh_lsc hσ hτ,
    isFixedPt_pdhgDualFirstStep_iff K hg_prop hg_conv hg_lsc hh_prop hh_conv hh_lsc hσ hτ]
  simp [isCondatVuSaddle_iff]

/-- **Primal optimality from fixed points of `condatVuStep`**: if `f : H₁ → ℝ` is convex on
`univ` with gradient `gradf`, `g : H₁ → EReal` and `h : H₂ → EReal` are proper, convex, and lower
semicontinuous, `0 < σ`, `0 < τ`, and `z` is a fixed point of `condatVuStep gradf g h K σ τ`, then
`z.ofLp.1` globally minimizes `x ↦ (f x : EReal) + g x + h (K x)` on `H₁`. -/
theorem isMinOn_of_isFixedPt_condatVuStep
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (K : H₁ →L[ℝ] H₂) {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ univ f)
    (hf_diff : ∀ x : H₁, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hσ : 0 < σ) (hτ : 0 < τ)
    {z : WithLp 2 (H₁ × H₂)} (hz : Function.IsFixedPt (condatVuStep gradf g h K σ τ) z) :
    IsMinOn (fun x ↦ (f x : EReal) + g x + h (K x)) univ z.ofLp.1 := by
  obtain ⟨hx_sub, hy_sub⟩ :=
    (isFixedPt_condatVuStep_iff gradf K hg_prop hg_conv hg_lsc hh_prop hh_conv hh_lsc hσ hτ z).mp
      hz
  let fg : H₁ → EReal := fun x ↦ (f x : EReal) + g x
  have hfg_ne_bot : ∀ x : H₁, fg x ≠ ⊥ := fun x hbot ↦
    (EReal.add_eq_bot_iff.mp hbot).elim (EReal.coe_ne_bot _) (hg_prop.ne_bot x)
  have hfg_sub : (ContinuousLinearMap.adjoint K).toLinearMap (-z.ofLp.2) ∈
      TauCeti.subdifferential (innerₗ H₁) fg z.ofLp.1 := by
    have hg_nt := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hx_sub
    refine (TauCeti.mem_subdifferential_iff (innerₗ H₁)).mpr
      ⟨hfg_ne_bot z.ofLp.1, EReal.add_ne_top (EReal.coe_ne_top _) hg_nt, fun x ↦ ?_⟩
    have hbreg : 0 ≤ bregmanDivergence f x z.ofLp.1 :=
      (convexOn_univ_iff_bregmanDivergence_nonneg
        (fun u ↦ (hf_diff u).differentiableAt)).mp hf_conv x z.ofLp.1
    rw [(hf_diff z.ofLp.1).bregmanDivergence_eq x, innerSL_apply_apply, real_inner_comm] at hbreg
    have hf_ineq : (f z.ofLp.1 : EReal) + (⟪x - z.ofLp.1, gradf z.ofLp.1⟫_ℝ : EReal) ≤
        (f x : EReal) := by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    have hg_ineq := TauCeti.add_le_of_mem_subdifferential (innerₗ H₁) hx_sub x
    simp only [innerₗ_apply_apply] at hg_ineq ⊢
    have hsum_le := add_le_add hf_ineq hg_ineq
    have hinner_eq :
        (⟪x - z.ofLp.1, gradf z.ofLp.1⟫_ℝ : EReal) +
          (⟪x - z.ofLp.1, -(gradf z.ofLp.1 + ContinuousLinearMap.adjoint K z.ofLp.2)⟫_ℝ : EReal) =
        (⟪x - z.ofLp.1, (ContinuousLinearMap.adjoint K).toLinearMap (-z.ofLp.2)⟫_ℝ : EReal) := by
      rw [← EReal.coe_add, ← inner_add_right]
      simp
    have hadd_rearr :
        ((f z.ofLp.1 : EReal) + (⟪x - z.ofLp.1, gradf z.ofLp.1⟫_ℝ : EReal)) +
          (g z.ofLp.1 +
            (⟪x - z.ofLp.1, -(gradf z.ofLp.1 + ContinuousLinearMap.adjoint K z.ofLp.2)⟫_ℝ :
              EReal)) =
        fg z.ofLp.1 +
          ((⟪x - z.ofLp.1, gradf z.ofLp.1⟫_ℝ : EReal) +
            (⟪x - z.ofLp.1, -(gradf z.ofLp.1 + ContinuousLinearMap.adjoint K z.ofLp.2)⟫_ℝ :
              EReal)) := by
      dsimp only [fg]
      rw [add_assoc (f z.ofLp.1 : EReal),
        add_left_comm (⟪x - z.ofLp.1, gradf z.ofLp.1⟫_ℝ : EReal) (g z.ofLp.1),
        ← add_assoc (f z.ofLp.1 : EReal)]
    rw [hadd_rearr, hinner_eq] at hsum_le
    exact hsum_le
  have hflip : (innerₗ H₂).flip = innerₗ H₂ := by ext x y; exact real_inner_comm x y
  have hbiconj : TauCeti.fenchelConjugate (innerₗ H₂).flip
      (TauCeti.fenchelConjugate (innerₗ H₂) h) (K z.ofLp.1) = h (K z.ofLp.1) := by
    rw [hflip]
    exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hh_conv hh_lsc hh_prop.ne_bot) (K z.ofLp.1)
  have hy_sub' : -(-z.ofLp.2) ∈
      TauCeti.subdifferential (innerₗ H₂) h (K.toLinearMap z.ofLp.1) := by
    rw [neg_neg]
    exact (TauCeti.mem_subdifferential_fenchelConjugate_iff
      (innerₗ H₂) (f := h) (y := z.ofLp.2) (x := K z.ofLp.1) hbiconj).mp
      (by rwa [hflip])
  have hadj : ∀ (x : H₁) (y : H₂),
      innerₗ H₁ x ((ContinuousLinearMap.adjoint K).toLinearMap y) =
        innerₗ H₂ (K.toLinearMap x) y := fun x y ↦ by
    simp [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right]
  have hkt := TauCeti.isGreatest_and_eq_iInf_of_mem_subdifferential
    (innerₗ H₁) (innerₗ H₂) K.toLinearMap (ContinuousLinearMap.adjoint K).toLinearMap hadj
    hfg_ne_bot hh_prop.ne_bot hfg_sub hy_sub'
  exact isMinOn_univ_iff.mpr fun x ↦ hkt.1.symm ▸ iInf_le (fun w ↦ fg w + h (K w)) x

end CondatVuSaddle

section CondatVuConvergence

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma metricNorm_one_sub_smul_add_smul_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : MonotoneOperator.IsMetricOperator M lMin lMax)
    (α : ℝ) (u v : H) :
    MonotoneOperator.metricNorm M ((1 - α) • u + α • v) ^ 2 =
      (1 - α) * MonotoneOperator.metricNorm M u ^ 2 + α * MonotoneOperator.metricNorm M v ^ 2 -
        α * (1 - α) * MonotoneOperator.metricNorm M (u - v) ^ 2 := by
  rw [MonotoneOperator.metricNorm_add_sq hM, MonotoneOperator.metricNorm_smul,
    MonotoneOperator.metricNorm_smul, MonotoneOperator.metricNorm_sub_sq hM,
    map_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- **Fundamental quadratic descent inequality for Condat–Vũ splitting**: for convex `f : H₁ → ℝ`
with `L`-Lipschitz gradient `gradf`, proper lower semicontinuous convex `g, h`, `0 < σ, 0 < τ`,
and `0 < s := σ⁻¹ - τ * ‖K‖ ^ 2`,
`‖T z₁ - T z₂‖_M ^ 2 + (1 - L / (2 * s)) * ‖(z₁ - T z₁) - (z₂ - T z₂)‖_M ^ 2 ≤ ‖z₁ - z₂‖_M ^ 2`.
-/
theorem metricNorm_sub_condatVuStep_sq_add_le
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (K : H₁ →L[ℝ] H₂) {L : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hσ : 0 < σ) (hτ : 0 < τ) (hstep : 0 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2)
    (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    MonotoneOperator.metricNorm (condatVuMetricOp K σ τ)
        (condatVuStep gradf g h K σ τ z₁ - condatVuStep gradf g h K σ τ z₂) ^ 2 +
      (1 - L / (2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2))) *
        MonotoneOperator.metricNorm (condatVuMetricOp K σ τ)
          ((z₁ - condatVuStep gradf g h K σ τ z₁) -
            (z₂ - condatVuStep gradf g h K σ τ z₂)) ^ 2 ≤
      MonotoneOperator.metricNorm (condatVuMetricOp K σ τ) (z₁ - z₂) ^ 2 := by
  set s : ℝ := (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2
  set M := condatVuMetricOp K σ τ
  set T := condatVuStep gradf g h K σ τ
  have hM := isMetricOperator_condatVuMetricOp hσ hτ hstep
  set T₁ := T z₁
  set T₂ := T z₂
  set Δz := z₁ - z₂
  set ΔT := T₁ - T₂
  set r := Δz - ΔT
  set d := gradf z₁.ofLp.1 - gradf z₂.ofLp.1
  have hx₁ := mem_subdifferential_condatVuStep_fst gradf h K τ hg_prop hg_conv hg_lsc hσ z₁
  have hx₂ := mem_subdifferential_condatVuStep_fst gradf h K τ hg_prop hg_conv hg_lsc hσ z₂
  have hy₁ := mem_subdifferential_condatVuStep_snd gradf g K σ hh_prop hh_conv hh_lsc hτ z₁
  have hy₂ := mem_subdifferential_condatVuStep_snd gradf g K σ hh_prop hh_conv hh_lsc hτ z₂
  have hx_mono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H₁) hx₂ hx₁
  have hy_mono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H₂) hy₂ hy₁
  simp only [innerₗ_apply_apply] at hx_mono hy_mono
  rw [← sub_nonneg, ← inner_sub_right] at hx_mono hy_mono
  have hu_diff :
      ((σ : ℝ)⁻¹ • (z₁.ofLp.1 - T₁.ofLp.1) - gradf z₁.ofLp.1 -
          ContinuousLinearMap.adjoint K z₁.ofLp.2) -
        ((σ : ℝ)⁻¹ • (z₂.ofLp.1 - T₂.ofLp.1) - gradf z₂.ofLp.1 -
          ContinuousLinearMap.adjoint K z₂.ofLp.2) =
      ((σ : ℝ)⁻¹ • r.ofLp.1 - ContinuousLinearMap.adjoint K r.ofLp.2) - d -
        ContinuousLinearMap.adjoint K ΔT.ofLp.2 := by
    simp only [r, Δz, ΔT, d, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, smul_sub, map_sub]
    module
  have hv_diff :
      ((τ : ℝ)⁻¹ • (z₁.ofLp.2 - T₁.ofLp.2) + K ((2 : ℝ) • T₁.ofLp.1 - z₁.ofLp.1)) -
        ((τ : ℝ)⁻¹ • (z₂.ofLp.2 - T₂.ofLp.2) + K ((2 : ℝ) • T₂.ofLp.1 - z₂.ofLp.1)) =
      (-K r.ofLp.1 + (τ : ℝ)⁻¹ • r.ofLp.2) + K ΔT.ofLp.1 := by
    simp only [r, Δz, ΔT, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, smul_sub, map_sub,
      map_smul]
    module
  change 0 ≤ ⟪ΔT.ofLp.1, _⟫_ℝ at hx_mono
  change 0 ≤ ⟪ΔT.ofLp.2, _⟫_ℝ at hy_mono
  rw [hu_diff] at hx_mono
  rw [hv_diff] at hy_mono
  have hx_in :
      0 ≤ ⟪ΔT.ofLp.1, (M r).ofLp.1⟫_ℝ - ⟪ΔT.ofLp.1, d⟫_ℝ - ⟪K ΔT.ofLp.1, ΔT.ofLp.2⟫_ℝ := by
    have hM1 : (M r).ofLp.1 = (σ : ℝ)⁻¹ • r.ofLp.1 - ContinuousLinearMap.adjoint K r.ofLp.2 := by
      simp [M, condatVuMetricOp_apply]
    rw [inner_sub_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right, ← hM1]
      at hx_mono
    exact hx_mono
  have hy_in : 0 ≤ ⟪ΔT.ofLp.2, (M r).ofLp.2⟫_ℝ + ⟪K ΔT.ofLp.1, ΔT.ofLp.2⟫_ℝ := by
    have hM2 : (M r).ofLp.2 = -K r.ofLp.1 + (τ : ℝ)⁻¹ • r.ofLp.2 := by
      simp [M, condatVuMetricOp_apply]
    have hcomm : ⟪ΔT.ofLp.2, K ΔT.ofLp.1⟫_ℝ = ⟪K ΔT.ofLp.1, ΔT.ofLp.2⟫_ℝ :=
      real_inner_comm _ _
    rw [inner_add_right, hcomm, ← hM2] at hy_mono
    exact hy_mono
  have hinner_bound : ⟪ΔT.ofLp.1, d⟫_ℝ ≤ ⟪ΔT, M r⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    linarith
  have hdz_eq : Δz = ΔT + r := by
    dsimp only [r]
    abel
  have hpol := MonotoneOperator.metricNorm_add_sq hM ΔT r
  rw [← hdz_eq] at hpol
  have hres_eq : (z₁ - T₁) - (z₂ - T₂) = r := by
    dsimp only [r, Δz, ΔT]
    abel
  rw [hres_eq]
  rcases hf_smooth.nonneg.eq_or_lt with hL0 | hLpos
  · have hd0 : d = 0 := by
      have hlip := hf_smooth.lipschitz z₁.ofLp.1 z₂.ofLp.1
      rw [← hL0, zero_mul, norm_le_zero_iff] at hlip
      exact hlip
    rw [hd0, inner_zero_right] at hinner_bound
    rw [← hL0, zero_div, sub_zero, one_mul]
    linarith
  · have hcoco : IsCocoercive (1 / L) gradf :=
      (baillon_haddad_isCocoercive_iff hLpos hf_smooth.hasFDerivAt).mp
        ⟨hf_conv, hf_smooth.lipschitz⟩
    have hbh : (1 / L) * ‖d‖ ^ 2 ≤ ⟪Δz.ofLp.1, d⟫_ℝ := by
      rw [real_inner_comm]
      exact hcoco z₁.ofLp.1 z₂.ofLp.1
    have hbh2 : (2 / L) * ‖d‖ ^ 2 ≤ 2 * ⟪Δz.ofLp.1, d⟫_ℝ := by
      linarith [show 2 * ((1 / L) * ‖d‖ ^ 2) = (2 / L) * ‖d‖ ^ 2 by ring]
    have hsplit : ⟪ΔT.ofLp.1, d⟫_ℝ = ⟪Δz.ofLp.1, d⟫_ℝ - ⟪r.ofLp.1, d⟫_ℝ := by
      have h1 : ΔT.ofLp.1 = Δz.ofLp.1 - r.ofLp.1 := by
        dsimp only [r]
        simp
      rw [h1, inner_sub_left]
    have hcomp_nn : 0 ≤ (2 / L) * ‖d - (L / 2) • r.ofLp.1‖ ^ 2 := by positivity
    have hcomp : (2 / L) * ‖d - (L / 2) • r.ofLp.1‖ ^ 2 =
        (2 / L) * ‖d‖ ^ 2 - 2 * ⟪r.ofLp.1, d⟫_ℝ + (L / 2) * ‖r.ofLp.1‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        real_inner_smul_right, real_inner_comm d r.ofLp.1]
      field_simp [hLpos.ne']
    have hschur := schur_mul_norm_sq_le_metricNorm_sq hσ hτ hstep r
    have hschur_mul :
        (L / 2) * ‖r.ofLp.1‖ ^ 2 ≤ (L / (2 * s)) * MonotoneOperator.metricNorm M r ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hschur (by positivity : 0 ≤ L / (2 * s))
      have heq : (L / (2 * s)) * (s * ‖r.ofLp.1‖ ^ 2) = (L / 2) * ‖r.ofLp.1‖ ^ 2 := by
        field_simp [hstep.ne']
      linarith
    rw [sub_mul, one_mul]
    linarith

/-- **$M_{\sigma,\tau}$-nonexpansiveness of Condat–Vũ splitting**: whenever `0 < σ`, `0 < τ`,
`0 < s := σ⁻¹ - τ * ‖K‖ ^ 2`, and `L / 2 ≤ s`, `condatVuStep gradf g h K σ τ` is nonexpansive in
the `condatVuMetricOp K σ τ`-norm. -/
theorem isMetricNonexpansive_condatVuStep
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (K : H₁ →L[ℝ] H₂) {L : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hσ : 0 < σ) (hτ : 0 < τ) (hstep : 0 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2)
    (hLs : L / 2 ≤ (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2)
    (z₁ z₂ : WithLp 2 (H₁ × H₂)) :
    MonotoneOperator.metricNorm (condatVuMetricOp K σ τ)
        (condatVuStep gradf g h K σ τ z₁ - condatVuStep gradf g h K σ τ z₂) ≤
      MonotoneOperator.metricNorm (condatVuMetricOp K σ τ) (z₁ - z₂) := by
  set s : ℝ := (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2
  have hdesc := metricNorm_sub_condatVuStep_sq_add_le K hf_conv hf_smooth hg_prop hg_conv hg_lsc
    hh_prop hh_conv hh_lsc hσ hτ hstep z₁ z₂
  have hcoef : 0 ≤ 1 - L / (2 * s) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hrem_nn : 0 ≤ (1 - L / (2 * s)) *
      MonotoneOperator.metricNorm (condatVuMetricOp K σ τ)
        ((z₁ - condatVuStep gradf g h K σ τ z₁) -
          (z₂ - condatVuStep gradf g h K σ τ z₂)) ^ 2 :=
    mul_nonneg hcoef (sq_nonneg _)
  nlinarith [MonotoneOperator.metricNorm_nonneg (condatVuMetricOp K σ τ)
      (condatVuStep gradf g h K σ τ z₁ - condatVuStep gradf g h K σ τ z₂),
    MonotoneOperator.metricNorm_nonneg (condatVuMetricOp K σ τ) (z₁ - z₂)]

/-- **Metric $\alpha$-averagedness of Condat–Vũ splitting**: whenever `0 < σ`, `0 < τ`, and
`L / 2 < s := σ⁻¹ - τ * ‖K‖ ^ 2`, `condatVuStep gradf g h K σ τ` is
`(2 * s / (4 * s - L))`-averaged in `condatVuMetricOp K σ τ`. -/
theorem isMetricAveraged_condatVuStep
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (K : H₁ →L[ℝ] H₂) {L : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hσ : 0 < σ) (hτ : 0 < τ) (hLs : L / 2 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) :
    MonotoneOperator.IsMetricAveraged (condatVuMetricOp K σ τ)
      (2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) /
        (4 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) - L))
      (condatVuStep gradf g h K σ τ) := by
  set s : ℝ := (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2
  have hL_nn : 0 ≤ L := hf_smooth.nonneg
  have hstep : 0 < s := by linarith
  have hdenom : 0 < 4 * s - L := by linarith
  set α : ℝ := 2 * s / (4 * s - L)
  have hα0 : 0 < α := div_pos (by linarith) hdenom
  have hα1 : α < 1 := (div_lt_one hdenom).mpr (by linarith)
  have hM := isMetricOperator_condatVuMetricOp hσ hτ hstep
  set M := condatVuMetricOp K σ τ
  set T := condatVuStep gradf g h K σ τ
  let R : WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂) := fun z ↦ α⁻¹ • (T z - (1 - α) • z)
  refine ⟨⟨hα0, hα1⟩, R, fun z₁ z₂ ↦ ?_, fun z ↦ ?_⟩
  · have hTN : ∀ z, T z = (1 - α) • z + α • R z := fun z ↦ by
      dsimp only [R]
      rw [smul_inv_smul₀ hα0.ne', add_sub_cancel]
    have hsubT : T z₁ - T z₂ = (1 - α) • (z₁ - z₂) + α • (R z₁ - R z₂) := by
      rw [hTN z₁, hTN z₂, smul_sub, smul_sub]
      abel
    have hsubI : (z₁ - T z₁) - (z₂ - T z₂) = α • ((z₁ - R z₁) - (z₂ - R z₂)) := by
      rw [hTN z₁, hTN z₂, sub_smul, sub_smul, one_smul, one_smul, smul_sub, smul_sub, smul_sub]
      abel
    have hdiff : (z₁ - z₂) - (R z₁ - R z₂) = (z₁ - R z₁) - (z₂ - R z₂) := by abel
    have hcoef : 1 - L / (2 * s) = α * (1 - α) / α ^ 2 := by
      have h1 : 1 - L / (2 * s) = (2 * s - L) / (2 * s) :=
        one_sub_div (by positivity)
      have h2 : α * (1 - α) / α ^ 2 = (2 * s - L) / (2 * s) := by
        rw [sq, mul_div_mul_left (1 - α) α hα0.ne']
        have h1m : 1 - α = (2 * s - L) / (4 * s - L) := by
          dsimp only [α]
          rw [one_sub_div hdenom.ne']
          ring
        dsimp only [α]
        rw [h1m, div_div_div_cancel_right₀ hdenom.ne']
      exact h1.trans h2.symm
    have hIsq : (1 - L / (2 * s)) * MonotoneOperator.metricNorm M ((z₁ - T z₁) - (z₂ - T z₂)) ^ 2 =
        α * (1 - α) * MonotoneOperator.metricNorm M ((z₁ - R z₁) - (z₂ - R z₂)) ^ 2 := by
      rw [hsubI, MonotoneOperator.metricNorm_smul, abs_of_nonneg hα0.le, mul_pow, hcoef]
      field_simp [hα0.ne']
    have hdesc := metricNorm_sub_condatVuStep_sq_add_le K hf_conv hf_smooth hg_prop hg_conv hg_lsc
      hh_prop hh_conv hh_lsc hσ hτ hstep z₁ z₂
    change MonotoneOperator.metricNorm M (T z₁ - T z₂) ^ 2 +
        (1 - L / (2 * s)) * MonotoneOperator.metricNorm M ((z₁ - T z₁) - (z₂ - T z₂)) ^ 2 ≤
      MonotoneOperator.metricNorm M (z₁ - z₂) ^ 2 at hdesc
    rw [hIsq, hsubT, metricNorm_one_sub_smul_add_smul_sq hM, hdiff] at hdesc
    have hR_mul : α * MonotoneOperator.metricNorm M (R z₁ - R z₂) ^ 2 ≤
        α * MonotoneOperator.metricNorm M (z₁ - z₂) ^ 2 := by
      linarith
    have hR_sq : MonotoneOperator.metricNorm M (R z₁ - R z₂) ^ 2 ≤
        MonotoneOperator.metricNorm M (z₁ - z₂) ^ 2 :=
      le_of_mul_le_mul_left hR_mul hα0
    nlinarith [MonotoneOperator.metricNorm_nonneg M (R z₁ - R z₂),
      MonotoneOperator.metricNorm_nonneg M (z₁ - z₂)]
  · dsimp only [R]
    rw [smul_inv_smul₀ hα0.ne', add_sub_cancel]

/-- **One-step Fejér descent toward any fixed point**: when `L / 2 < s := σ⁻¹ - τ * ‖K‖ ^ 2`
and `Function.IsFixedPt (condatVuStep gradf g h K σ τ) zStar`,
`‖T z - zStar‖_M ^ 2 ≤ ‖z - zStar‖_M ^ 2 - ((2 * s - L) / (2 * s)) * ‖z - T z‖_M ^ 2`. -/
theorem fejer_descent_condatVuStep
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (K : H₁ →L[ℝ] H₂) {L : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hσ : 0 < σ) (hτ : 0 < τ) (hLs : L / 2 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2)
    {zStar : WithLp 2 (H₁ × H₂)} (hzStar : Function.IsFixedPt (condatVuStep gradf g h K σ τ) zStar)
    (z : WithLp 2 (H₁ × H₂)) :
    MonotoneOperator.metricNorm (condatVuMetricOp K σ τ)
        (condatVuStep gradf g h K σ τ z - zStar) ^ 2 ≤
      MonotoneOperator.metricNorm (condatVuMetricOp K σ τ) (z - zStar) ^ 2 -
        ((2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) - L) /
          (2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2))) *
          MonotoneOperator.metricNorm (condatVuMetricOp K σ τ)
            (z - condatVuStep gradf g h K σ τ z) ^ 2 := by
  set s : ℝ := (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2
  have hstep : 0 < s := by linarith [hf_smooth.nonneg]
  have hdesc := metricNorm_sub_condatVuStep_sq_add_le K hf_conv hf_smooth hg_prop hg_conv hg_lsc
    hh_prop hh_conv hh_lsc hσ hτ hstep z zStar
  rw [hzStar.eq, sub_self, sub_zero] at hdesc
  have hcoef : 1 - L / (2 * s) = (2 * s - L) / (2 * s) := by
    field_simp [hstep.ne']
  rw [hcoef] at hdesc
  linarith

/-- **Finite-horizon squared-residual bound**: when `L / 2 < s := σ⁻¹ - τ * ‖K‖ ^ 2` and
`zStar` is a fixed point of `condatVuStep gradf g h K σ τ`,
`∑ t ∈ Finset.range N, ‖z (t + 1) - z t‖_M ^ 2 ≤ (2 * s / (2 * s - L)) * ‖z₀ - zStar‖_M ^ 2`. -/
theorem sum_metricNorm_condatVuIter_sub_sq_le
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (K : H₁ →L[ℝ] H₂) {L : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hσ : 0 < σ) (hτ : 0 < τ) (hLs : L / 2 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2)
    (z₀ : WithLp 2 (H₁ × H₂))
    {zStar : WithLp 2 (H₁ × H₂)} (hzStar : Function.IsFixedPt (condatVuStep gradf g h K σ τ) zStar)
    (N : ℕ) :
    ∑ t ∈ Finset.range N,
        MonotoneOperator.metricNorm (condatVuMetricOp K σ τ)
          (condatVuIter gradf g h K σ τ z₀ (t + 1) - condatVuIter gradf g h K σ τ z₀ t) ^ 2 ≤
      (2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) /
        (2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) - L)) *
        MonotoneOperator.metricNorm (condatVuMetricOp K σ τ) (z₀ - zStar) ^ 2 := by
  set s : ℝ := (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2
  set M := condatVuMetricOp K σ τ
  set z := condatVuIter gradf g h K σ τ z₀
  have hL_nn : 0 ≤ L := hf_smooth.nonneg
  have hstep : 0 < s := by linarith
  have hnum_pos : 0 < 2 * s - L := by linarith
  set c : ℝ := (2 * s - L) / (2 * s)
  have hc_pos : 0 < c := div_pos hnum_pos (by linarith)
  have hz0 : z 0 = z₀ := condatVuIter_zero gradf g h K σ τ z₀
  have hz_succ : ∀ k : ℕ, z (k + 1) = condatVuStep gradf g h K σ τ (z k) := fun k ↦
    condatVuIter_succ gradf g h K σ τ z₀ k
  have hstep_le : ∀ t : ℕ,
      c * MonotoneOperator.metricNorm M (z (t + 1) - z t) ^ 2 ≤
        MonotoneOperator.metricNorm M (z t - zStar) ^ 2 -
          MonotoneOperator.metricNorm M (z (t + 1) - zStar) ^ 2 := fun t ↦ by
    have hdesc := fejer_descent_condatVuStep K hf_conv hf_smooth hg_prop hg_conv hg_lsc
      hh_prop hh_conv hh_lsc hσ hτ hLs hzStar (z t)
    have hnorm_rev :
        MonotoneOperator.metricNorm M (z (t + 1) - z t) =
          MonotoneOperator.metricNorm M (z t - z (t + 1)) := by
      rw [← MonotoneOperator.metricNorm_neg M (z t - z (t + 1)), neg_sub]
    rw [hnorm_rev, hz_succ t]
    linarith
  have hsum_le :
      c * ∑ t ∈ Finset.range N, MonotoneOperator.metricNorm M (z (t + 1) - z t) ^ 2 ≤
        MonotoneOperator.metricNorm M (z₀ - zStar) ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ Finset.range N, c * MonotoneOperator.metricNorm M (z (t + 1) - z t) ^ 2
        ≤ ∑ t ∈ Finset.range N,
            (MonotoneOperator.metricNorm M (z t - zStar) ^ 2 -
              MonotoneOperator.metricNorm M (z (t + 1) - zStar) ^ 2) :=
          Finset.sum_le_sum fun t _ ↦ hstep_le t
      _ = MonotoneOperator.metricNorm M (z 0 - zStar) ^ 2 -
            MonotoneOperator.metricNorm M (z N - zStar) ^ 2 :=
          Finset.sum_range_sub' (fun t ↦ MonotoneOperator.metricNorm M (z t - zStar) ^ 2) N
      _ ≤ MonotoneOperator.metricNorm M (z₀ - zStar) ^ 2 := by
          rw [hz0]
          linarith [sq_nonneg (MonotoneOperator.metricNorm M (z N - zStar))]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hc_pos).le
  have hcinv : c⁻¹ = 2 * s / (2 * s - L) := by
    dsimp only [c]
    rw [inv_div]
  rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul, hcinv] at hmul

/-- **Monotonicity of successive iterate differences**: when `L / 2 ≤ s := σ⁻¹ - τ * ‖K‖ ^ 2`,
the step residuals `‖z (t + 1) - z (t + 2)‖_M` are nonincreasing in `t`. -/
theorem antitone_metricNorm_condatVuIter_sub
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (K : H₁ →L[ℝ] H₂) {L : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hσ : 0 < σ) (hτ : 0 < τ) (hstep : 0 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2)
    (hLs : L / 2 ≤ (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2)
    (z₀ : WithLp 2 (H₁ × H₂)) (t : ℕ) :
    MonotoneOperator.metricNorm (condatVuMetricOp K σ τ)
        (condatVuIter gradf g h K σ τ z₀ (t + 1) -
          condatVuIter gradf g h K σ τ z₀ (t + 2)) ≤
      MonotoneOperator.metricNorm (condatVuMetricOp K σ τ)
        (condatVuIter gradf g h K σ τ z₀ t -
          condatVuIter gradf g h K σ τ z₀ (t + 1)) := by
  have h1 : condatVuIter gradf g h K σ τ z₀ (t + 1) =
      condatVuStep gradf g h K σ τ (condatVuIter gradf g h K σ τ z₀ t) :=
    condatVuIter_succ gradf g h K σ τ z₀ t
  have h2 : condatVuIter gradf g h K σ τ z₀ (t + 2) =
      condatVuStep gradf g h K σ τ (condatVuIter gradf g h K σ τ z₀ (t + 1)) :=
    condatVuIter_succ gradf g h K σ τ z₀ (t + 1)
  rw [h2]
  conv_lhs => arg 2; arg 1; rw [h1]
  exact isMetricNonexpansive_condatVuStep K hf_conv hf_smooth hg_prop hg_conv hg_lsc
    hh_prop hh_conv hh_lsc hσ hτ hstep hLs
    (condatVuIter gradf g h K σ τ z₀ t) (condatVuIter gradf g h K σ τ z₀ (t + 1))

private lemma le_sqrt_div_of_antitone_sum_sq_le {e : ℕ → ℝ} (he_nn : ∀ k, 0 ≤ e k)
    (he_anti : Antitone e) {B : ℝ} (t : ℕ)
    (hsum : ∑ k ∈ Finset.range (t + 1), e k ^ 2 ≤ B) :
    e t ≤ Real.sqrt (B / ((t : ℝ) + 1)) := by
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hmul_le : ((t : ℝ) + 1) * e t ^ 2 ≤ B := by
    calc ((t : ℝ) + 1) * e t ^ 2
        = ∑ _k ∈ Finset.range (t + 1), e t ^ 2 := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (t + 1), e k ^ 2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact pow_le_pow_left₀ (he_nn t)
            (he_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) 2
      _ ≤ B := hsum
  have hsq_le : e t ^ 2 ≤ B / ((t : ℝ) + 1) := (le_div_iff₀' ht1_pos).mpr hmul_le
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (he_nn t)] at hsqrt

/-- **Pointwise $O((t + 1)^{-1/2})$ residual decay rate** for Condat–Vũ iterates when
`L / 2 < s := σ⁻¹ - τ * ‖K‖ ^ 2` and `Function.IsFixedPt (condatVuStep gradf g h K σ τ) zStar`. -/
theorem metricNorm_condatVuIter_sub_le
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (K : H₁ →L[ℝ] H₂) {L : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hσ : 0 < σ) (hτ : 0 < τ) (hLs : L / 2 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2)
    (z₀ : WithLp 2 (H₁ × H₂))
    {zStar : WithLp 2 (H₁ × H₂)} (hzStar : Function.IsFixedPt (condatVuStep gradf g h K σ τ) zStar)
    (t : ℕ) :
    MonotoneOperator.metricNorm (condatVuMetricOp K σ τ)
        (condatVuIter gradf g h K σ τ z₀ t - condatVuIter gradf g h K σ τ z₀ (t + 1)) ≤
      Real.sqrt ((2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2)) /
        ((2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) - L) * ((t : ℝ) + 1))) *
        MonotoneOperator.metricNorm (condatVuMetricOp K σ τ) (z₀ - zStar) := by
  have hstep : 0 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2 := by linarith [hf_smooth.nonneg]
  let e : ℕ → ℝ := fun k ↦
    MonotoneOperator.metricNorm (condatVuMetricOp K σ τ)
      (condatVuIter gradf g h K σ τ z₀ k - condatVuIter gradf g h K σ τ z₀ (k + 1))
  have he_nn : ∀ k, 0 ≤ e k := fun k ↦ MonotoneOperator.metricNorm_nonneg _ _
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦
    antitone_metricNorm_condatVuIter_sub K hf_conv hf_smooth hg_prop hg_conv hg_lsc
      hh_prop hh_conv hh_lsc hσ hτ hstep hLs.le z₀ k
  have hsum := sum_metricNorm_condatVuIter_sub_sq_le K hf_conv hf_smooth hg_prop hg_conv hg_lsc
    hh_prop hh_conv hh_lsc hσ hτ hLs z₀ hzStar (t + 1)
  have hsum_e : ∑ k ∈ Finset.range (t + 1), e k ^ 2 ≤
      (2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) /
        (2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) - L)) *
        MonotoneOperator.metricNorm (condatVuMetricOp K σ τ) (z₀ - zStar) ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun k _ ↦ le_of_eq ?_) hsum
    dsimp only [e]
    rw [← MonotoneOperator.metricNorm_neg (condatVuMetricOp K σ τ)
      (condatVuIter gradf g h K σ τ z₀ (k + 1) - condatVuIter gradf g h K σ τ z₀ k), neg_sub]
  have hle := le_sqrt_div_of_antitone_sum_sq_le he_nn he_anti t hsum_e
  have hdiv_eq :
      ((2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) /
          (2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) - L)) *
          MonotoneOperator.metricNorm (condatVuMetricOp K σ τ) (z₀ - zStar) ^ 2) /
        ((t : ℝ) + 1) =
      ((2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2)) /
        ((2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) - L) * ((t : ℝ) + 1))) *
        MonotoneOperator.metricNorm (condatVuMetricOp K σ τ) (z₀ - zStar) ^ 2 := by
    rw [div_mul_eq_mul_div, div_div, ← div_mul_eq_mul_div]
  have hcoef_nn : 0 ≤ (2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2)) /
      ((2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) - L) * ((t : ℝ) + 1)) := by
    have hnum_pos : 0 < 2 * ((σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2) - L := by linarith
    positivity
  rw [hdiv_eq, Real.sqrt_mul hcoef_nn,
    Real.sqrt_sq (MonotoneOperator.metricNorm_nonneg _ _)] at hle
  exact hle

/-- **Strong convergence of Condat–Vũ iterates in finite dimensions**: when `H₁` and `H₂` are
finite-dimensional, `L / 2 < s := σ⁻¹ - τ * ‖K‖ ^ 2`, and `condatVuStep gradf g h K σ τ` admits a
fixed point, `condatVuIter gradf g h K σ τ z₀` converges strongly to a fixed point `zBar`. -/
theorem tendsto_condatVuIter_of_finiteDimensional
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    {f : H₁ → ℝ} {gradf : H₁ → H₁} {g : H₁ → EReal} {h : H₂ → EReal}
    (K : H₁ →L[ℝ] H₂) {L : ℝ} {σ τ : ℝ≥0}
    (hf_conv : ConvexOn ℝ univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradf)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    (hσ : 0 < σ) (hτ : 0 < τ) (hLs : L / 2 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2)
    (hfix : ∃ zStar, Function.IsFixedPt (condatVuStep gradf g h K σ τ) zStar)
    (z₀ : WithLp 2 (H₁ × H₂)) :
    ∃ zBar, Function.IsFixedPt (condatVuStep gradf g h K σ τ) zBar ∧
      Tendsto (condatVuIter gradf g h K σ τ z₀) atTop (𝓝 zBar) := by
  set s : ℝ := (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2
  set M := condatVuMetricOp K σ τ
  set T := condatVuStep gradf g h K σ τ
  set z := condatVuIter gradf g h K σ τ z₀
  have hstep : 0 < s := by linarith [hf_smooth.nonneg]
  have hnum_pos : 0 < 2 * s - L := by linarith
  have hM := isMetricOperator_condatVuMetricOp hσ hτ hstep
  have hz_succ : ∀ k : ℕ, z (k + 1) = T (z k) := fun k ↦
    condatVuIter_succ gradf g h K σ τ z₀ k
  obtain ⟨zStar, hzStar⟩ := hfix
  have hfejer : ∀ {p : WithLp 2 (H₁ × H₂)}, Function.IsFixedPt T p →
      Antitone (fun t ↦ MonotoneOperator.metricNorm M (z t - p)) := by
    intro p hp
    refine antitone_nat_of_succ_le fun t ↦ ?_
    have hdesc := fejer_descent_condatVuStep K hf_conv hf_smooth hg_prop hg_conv hg_lsc
      hh_prop hh_conv hh_lsc hσ hτ hLs hp (z t)
    have hrem : 0 ≤ ((2 * s - L) / (2 * s)) *
        MonotoneOperator.metricNorm M (z t - T (z t)) ^ 2 := by positivity
    have hsq : MonotoneOperator.metricNorm M (z (t + 1) - p) ^ 2 ≤
        MonotoneOperator.metricNorm M (z t - p) ^ 2 := by
      rw [hz_succ t]
      linarith
    nlinarith [MonotoneOperator.metricNorm_nonneg M (z (t + 1) - p),
      MonotoneOperator.metricNorm_nonneg M (z t - p)]
  set lMin := (1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖K‖) * min (σ : ℝ)⁻¹ (τ : ℝ)⁻¹
  set lMax := (1 + Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖K‖) * max (σ : ℝ)⁻¹ (τ : ℝ)⁻¹
  have hlMin_pos : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
  set R : ℝ := MonotoneOperator.metricNorm M (z₀ - zStar) / Real.sqrt lMin + ‖zStar‖
  have hmem_ball : ∀ t : ℕ, z t ∈ Metric.closedBall (0 : WithLp 2 (H₁ × H₂)) R := by
    intro t
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : Real.sqrt lMin * ‖z t - zStar‖ ≤ MonotoneOperator.metricNorm M (z t - zStar) :=
      MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM (z t - zStar)
    have h2 : MonotoneOperator.metricNorm M (z t - zStar) ≤
        MonotoneOperator.metricNorm M (z₀ - zStar) :=
      hfejer hzStar (Nat.zero_le t)
    have h3 : ‖z t - zStar‖ ≤ MonotoneOperator.metricNorm M (z₀ - zStar) / Real.sqrt lMin :=
      (le_div_iff₀' hlMin_pos).mpr (h1.trans h2)
    have htri : ‖z t‖ ≤ ‖z t - zStar‖ + ‖zStar‖ := by
      simpa using norm_add_le (z t - zStar) zStar
    linarith
  have hfin : FiniteDimensional ℝ (WithLp 2 (H₁ × H₂)) :=
    (WithLp.linearEquiv 2 ℝ (H₁ × H₂)).symm.finiteDimensional
  obtain ⟨zBar, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : WithLp 2 (H₁ × H₂)) R).tendsto_subseq hmem_ball
  have hT_cont : Tendsto (fun k ↦ T (z (φ k))) atTop (𝓝 (T zBar)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun k ↦ (Real.sqrt lMax / Real.sqrt lMin) * ‖z (φ k) - zBar‖)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · have h1 : Real.sqrt lMin * ‖T (z (φ k)) - T zBar‖ ≤
          MonotoneOperator.metricNorm M (T (z (φ k)) - T zBar) :=
        MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM _
      have h2 : MonotoneOperator.metricNorm M (T (z (φ k)) - T zBar) ≤
          MonotoneOperator.metricNorm M (z (φ k) - zBar) :=
        isMetricNonexpansive_condatVuStep K hf_conv hf_smooth hg_prop hg_conv hg_lsc
          hh_prop hh_conv hh_lsc hσ hτ hstep hLs.le (z (φ k)) zBar
      have h3 : MonotoneOperator.metricNorm M (z (φ k) - zBar) ≤
          Real.sqrt lMax * ‖z (φ k) - zBar‖ :=
        MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM _
      have h4 : ‖T (z (φ k)) - T zBar‖ ≤ (Real.sqrt lMax / Real.sqrt lMin) * ‖z (φ k) - zBar‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlMin_pos]
        linarith
      exact h4
    · have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim).const_mul
        (Real.sqrt lMax / Real.sqrt lMin)
      rwa [mul_zero] at h0
  have hres_zero : Tendsto (fun t ↦ z t - T (z t)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero
      (g := fun t : ℕ ↦ (Real.sqrt ((2 * s) / ((2 * s - L) * ((t : ℝ) + 1))) *
        MonotoneOperator.metricNorm M (z₀ - zStar)) / Real.sqrt lMin)
      (fun t ↦ norm_nonneg (z t - T (z t))) (fun t ↦ ?_) ?_
    · have h1 : Real.sqrt lMin * ‖z t - T (z t)‖ ≤
          MonotoneOperator.metricNorm M (z t - T (z t)) :=
        MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM _
      have h2 := metricNorm_condatVuIter_sub_le K hf_conv hf_smooth hg_prop hg_conv hg_lsc
        hh_prop hh_conv hh_lsc hσ hτ hLs z₀ hzStar t
      rw [← hz_succ t] at h1 ⊢
      exact (le_div_iff₀' hlMin_pos).mpr (h1.trans h2)
    · have ht_tend : Tendsto (fun t : ℕ ↦ (2 * s) / ((2 * s - L) * ((t : ℝ) + 1)))
          atTop (𝓝 0) := by
        have hden : Tendsto (fun t : ℕ ↦ (2 * s - L) * ((t : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hnum_pos
        exact tendsto_const_nhds.div_atTop hden
      have hsqrt_tend :
          Tendsto (fun t : ℕ ↦ Real.sqrt ((2 * s) / ((2 * s - L) * ((t : ℝ) + 1))))
            atTop (𝓝 0) := by
        have hcomp := (Real.continuous_sqrt.tendsto 0).comp ht_tend
        rwa [Real.sqrt_zero] at hcomp
      have hfull := (hsqrt_tend.mul_const (MonotoneOperator.metricNorm M (z₀ - zStar))).div_const
        (Real.sqrt lMin)
      rwa [zero_mul, zero_div] at hfull
  have hzBar_fix : Function.IsFixedPt T zBar := by
    have hdiff_lim : Tendsto (fun k ↦ z (φ k) - T (z (φ k))) atTop (𝓝 (zBar - T zBar)) :=
      hφ_lim.sub hT_cont
    have heq0 : zBar - T zBar = 0 :=
      tendsto_nhds_unique hdiff_lim (hres_zero.comp hφ_mono.tendsto_atTop)
    exact (sub_eq_zero.mp heq0).symm
  refine ⟨zBar, hzBar_fix, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hM_sub : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (z (φ k) - zBar)) atTop (𝓝 0) := by
    have h0 : MonotoneOperator.metricNorm M 0 = 0 := MonotoneOperator.metricNorm_zero M
    have hcont : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (z (φ k) - zBar))
        atTop (𝓝 (MonotoneOperator.metricNorm M 0)) :=
      (MonotoneOperator.continuous_metricNorm M).continuousAt.tendsto.comp
        (tendsto_sub_nhds_zero_iff.mpr hφ_lim)
    rwa [h0] at hcont
  have hM_full : Tendsto (fun t ↦ MonotoneOperator.metricNorm M (z t - zBar)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hM_sub ε hε
    refine ⟨φ K₀, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (MonotoneOperator.metricNorm_nonneg M _)]
    have hle1 : MonotoneOperator.metricNorm M (z t - zBar) ≤
        MonotoneOperator.metricNorm M (z (φ K₀) - zBar) :=
      hfejer hzBar_fix ht
    have hle2 := hK₀ K₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (MonotoneOperator.metricNorm_nonneg M _)] at hle2
    exact hle1.trans_lt hle2
  have hdiv_lim : Tendsto (fun t ↦ MonotoneOperator.metricNorm M (z t - zBar) / Real.sqrt lMin)
      atTop (𝓝 0) := by
    have hd := hM_full.div_const (Real.sqrt lMin)
    rwa [zero_div] at hd
  refine squeeze_zero (g := fun t ↦ MonotoneOperator.metricNorm M (z t - zBar) / Real.sqrt lMin)
    (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hdiv_lim
  exact (le_div_iff₀' hlMin_pos).mpr
    (MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM (z t - zBar))

end CondatVuConvergence

section PullbackSmoothness

/-- **Linear-pullback convexity and gradient Lipschitzness**: if `A : H₁ →L[ℝ] H₀`,
`f₀ : H₀ → ℝ` is convex on `univ` with `L_f`-Lipschitz gradient `gradf₀`, then `x ↦ f₀ (A x)` is
convex on `univ` and has `(L_f * ‖A‖ ^ 2)`-Lipschitz gradient `x ↦ A† (gradf₀ (A x))`. -/
theorem hasLipschitzGrad_comp_continuousLinearMap
    {H₀ H₁ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    (A : H₁ →L[ℝ] H₀) {f₀ : H₀ → ℝ} {gradf₀ : H₀ → H₀} {L_f : ℝ}
    (hf₀_conv : ConvexOn ℝ univ f₀) (hf₀_smooth : TauCeti.HasLipschitzGrad L_f f₀ gradf₀) :
    ConvexOn ℝ univ (fun x ↦ f₀ (A x)) ∧
      TauCeti.HasLipschitzGrad (L_f * ‖A‖ ^ 2) (fun x ↦ f₀ (A x))
        (fun x ↦ ContinuousLinearMap.adjoint A (gradf₀ (A x))) := by
  refine ⟨hf₀_conv.comp_linearMap A.toLinearMap,
    mul_nonneg hf₀_smooth.nonneg (sq_nonneg _), fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hcomp : HasFDerivAt (fun z ↦ f₀ (A z))
        ((innerSL ℝ (gradf₀ (A x))).comp A) x :=
      (hf₀_smooth.hasFDerivAt (A x)).comp x A.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.adjoint_inner_left]
  · rw [← map_sub]
    calc ‖ContinuousLinearMap.adjoint A (gradf₀ (A x) - gradf₀ (A y))‖
        ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖gradf₀ (A x) - gradf₀ (A y)‖ :=
          (ContinuousLinearMap.adjoint A).le_opNorm _
      _ = ‖A‖ * ‖gradf₀ (A x) - gradf₀ (A y)‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖A‖ * (L_f * ‖A x - A y‖) :=
          mul_le_mul_of_nonneg_left (hf₀_smooth.lipschitz (A x) (A y)) (norm_nonneg _)
      _ = ‖A‖ * (L_f * ‖A (x - y)‖) := by rw [← map_sub]
      _ ≤ ‖A‖ * (L_f * (‖A‖ * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (A.le_opNorm (x - y)) hf₀_smooth.nonneg) (norm_nonneg _)
      _ = (L_f * ‖A‖ ^ 2) * ‖x - y‖ := by ring

end PullbackSmoothness

section CondatVuWitnesses

private lemma convexOn_half_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ConvexOn ℝ univ (fun x : H ↦ ‖x‖ ^ 2 / 2) := by
  have heq : (fun x : H ↦ ‖x‖ ^ 2 / 2) = fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    ext x
    ring
  rw [heq]
  exact (convexOn_univ_iff_bregmanDivergence_nonneg
    (fun x ↦ (hasFDerivAt_half_norm_sq x).differentiableAt)).mpr
      fun x y ↦ by rw [bregmanDivergence_half_norm_sq]; positivity

private lemma proximalMap_zero_const {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (σ : ℝ≥0) (hσ : 0 < σ) (x : H) :
    TauCeti.proximalMap (0 : H → EReal) σ x = x := by
  obtain ⟨hprop, hconv, hlsc⟩ := zero_triple_oreal H
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hσ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hσ,
    sub_self, smul_zero, TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ H) hprop]
  exact fun _ ↦ le_rfl

/-- **Positive convergence witness for Condat–Vũ splitting**: on
`H₁ = H₂ = EuclideanSpace ℝ (Fin 1)` with `f x = ‖x‖ ^ 2 / 2` (`L = 1`), `g = 0`,
`h = erealIndicator {0}`, `K = id`, and `σ = τ = 1 / 2`, the Schur complement
`s = 3 / 2 > 1 / 2 = L / 2` satisfies metric positive definiteness, `(3 / 5)`-metric averagedness,
and strong convergence of iterates from a nonzero initial point to the saddle point `0`. -/
private theorem exists_nontrivial_condatVu_convergent_witness :
    let E := EuclideanSpace ℝ (Fin 1)
    ∃ (f : E → ℝ) (gradf : E → E) (g h : E → EReal) (K : E →L[ℝ] E)
      (σ τ : ℝ≥0) (z₀ : WithLp 2 (E × E)),
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f gradf ∧
      TauCeti.IsProper g ∧ Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
      TauCeti.IsProper h ∧ Convex ℝ {q : E × ℝ | h q.1 ≤ q.2} ∧ LowerSemicontinuous h ∧
      0 < σ ∧ 0 < τ ∧ (1 : ℝ) / 2 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2 ∧
      z₀ ≠ 0 ∧ Function.IsFixedPt (condatVuStep gradf g h K σ τ) 0 ∧
      ∃ zBar, Function.IsFixedPt (condatVuStep gradf g h K σ τ) zBar ∧
        Tendsto (condatVuIter gradf g h K σ τ z₀) atTop (𝓝 zBar) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let gradf : E → E := id
  let g : E → EReal := 0
  let h : E → EReal := TauCeti.erealIndicator ({0} : Set E)
  let K : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let σ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  let τ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let z₀ : WithLp 2 (E × E) := WithLp.toLp 2 (v, 0)
  have hf_conv : ConvexOn ℝ univ f := convexOn_half_norm_sq
  have hf_smooth : TauCeti.HasLipschitzGrad 1 f gradf := TauCeti.hasLipschitzGrad_half_norm_sq
  obtain ⟨hg_prop, hg_conv, hg_lsc⟩ := zero_triple_oreal E
  have hh_prop : TauCeti.IsProper h :=
    TauCeti.isProper_erealIndicator_iff.mpr (singleton_nonempty 0)
  have hh_conv : Convex ℝ {q : E × ℝ | h q.1 ≤ q.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_singleton 0)
  have hh_lsc : LowerSemicontinuous h :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr isClosed_singleton
  have hσ : 0 < σ := by change (0 : ℝ) < 1 / 2; norm_num
  have hτ : 0 < τ := by change (0 : ℝ) < 1 / 2; norm_num
  have hK : ‖K‖ = 1 := ContinuousLinearMap.norm_id
  have hLs : (1 : ℝ) / 2 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2 := by
    rw [hK]
    change (1 : ℝ) / 2 < (1 / 2 : ℝ)⁻¹ - (1 / 2 : ℝ) * 1 ^ 2
    norm_num
  have hz₀ : z₀ ≠ 0 := by
    intro h0
    exact hv (congrArg (fun q : WithLp 2 (E × E) ↦ q.ofLp.1) h0)
  have hhc_eq : TauCeti.fenchelConjugate (innerₗ E) h = (0 : E → EReal) := funext fun ξ ↦ by
    simp [h]
  have hfix0 : Function.IsFixedPt (condatVuStep gradf g h K σ τ) 0 := by
    change condatVuStep gradf g h K σ τ 0 = 0
    refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
    · rw [condatVuStep_fst]
      simp [gradf, g, K, proximalMap_zero_const σ hσ]
    · rw [condatVuStep_snd, condatVuStep_fst, hhc_eq]
      simp [gradf, g, K, proximalMap_zero_const σ hσ, proximalMap_zero_const τ hτ]
  have hconv := tendsto_condatVuIter_of_finiteDimensional K hf_conv hf_smooth
    hg_prop hg_conv hg_lsc hh_prop hh_conv hh_lsc hσ hτ hLs ⟨0, hfix0⟩ z₀
  exact ⟨f, gradf, g, h, K, σ, τ, z₀, hf_conv, hf_smooth, hg_prop, hg_conv, hg_lsc,
    hh_prop, hh_conv, hh_lsc, hσ, hτ, hLs, hz₀, hfix0, hconv⟩

/-- **Step-size sharpness witness for Condat–Vũ splitting**: on `H₁ = H₂ = EuclideanSpace ℝ (Fin 1)`
with `f x = ‖x‖ ^ 2 / 2` (`L = 1`), `g = 0`, `h = erealIndicator {0}`, `K = 0`, `σ = 3`, and
`τ = 1`, the metric preconditioner `M` is strictly positive definite (`0 < s = 1 / 3`), yet
`s < 1 / 2 = L / 2` causes `condatVuStep` to expand the `M`-norm (`‖T z - T 0‖_M > ‖z - 0‖_M`)
and its iterates `condatVuIter` to diverge. -/
theorem exists_nontrivial_condatVu_not_isMetricNonexpansive_of_lt :
    let E := EuclideanSpace ℝ (Fin 1)
    ∃ (f : E → ℝ) (gradf : E → E) (g h : E → EReal) (K : E →L[ℝ] E)
      (σ τ : ℝ≥0) (z : WithLp 2 (E × E)),
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f gradf ∧
      TauCeti.IsProper g ∧ Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
      TauCeti.IsProper h ∧ Convex ℝ {q : E × ℝ | h q.1 ≤ q.2} ∧ LowerSemicontinuous h ∧
      0 < σ ∧ 0 < τ ∧ 0 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2 ∧
      (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2 < (1 : ℝ) / 2 ∧
      Function.IsFixedPt (condatVuStep gradf g h K σ τ) 0 ∧
      MonotoneOperator.metricNorm (condatVuMetricOp K σ τ) (z - 0) <
        MonotoneOperator.metricNorm (condatVuMetricOp K σ τ)
          (condatVuStep gradf g h K σ τ z - condatVuStep gradf g h K σ τ 0) ∧
      ¬ ∃ zBar, Tendsto (condatVuIter gradf g h K σ τ z) atTop (𝓝 zBar) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let gradf : E → E := id
  let g : E → EReal := 0
  let h : E → EReal := TauCeti.erealIndicator ({0} : Set E)
  let K : E →L[ℝ] E := 0
  let σ : ℝ≥0 := ⟨3, by norm_num⟩
  let τ : ℝ≥0 := ⟨1, by norm_num⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let z : WithLp 2 (E × E) := WithLp.toLp 2 (v, 0)
  have hf_conv : ConvexOn ℝ univ f := convexOn_half_norm_sq
  have hf_smooth : TauCeti.HasLipschitzGrad 1 f gradf := TauCeti.hasLipschitzGrad_half_norm_sq
  obtain ⟨hg_prop, hg_conv, hg_lsc⟩ := zero_triple_oreal E
  have hh_prop : TauCeti.IsProper h :=
    TauCeti.isProper_erealIndicator_iff.mpr (singleton_nonempty 0)
  have hh_conv : Convex ℝ {q : E × ℝ | h q.1 ≤ q.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.mpr (convex_singleton 0)
  have hh_lsc : LowerSemicontinuous h :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr isClosed_singleton
  have hσ : 0 < σ := by change (0 : ℝ) < 3; norm_num
  have hτ : 0 < τ := by change (0 : ℝ) < 1; norm_num
  have hstep : 0 < (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2 := by
    change 0 < (3 : ℝ)⁻¹ - (1 : ℝ) * ‖(0 : E →L[ℝ] E)‖ ^ 2
    norm_num
  have hlt : (σ : ℝ)⁻¹ - (τ : ℝ) * ‖K‖ ^ 2 < (1 : ℝ) / 2 := by
    change (3 : ℝ)⁻¹ - (1 : ℝ) * ‖(0 : E →L[ℝ] E)‖ ^ 2 < 1 / 2
    norm_num
  have hhc_eq : TauCeti.fenchelConjugate (innerₗ E) h = (0 : E → EReal) := funext fun ξ ↦ by
    simp [h]
  have hT_eq : ∀ u : E,
      condatVuStep gradf g h K σ τ (WithLp.toLp 2 (u, 0)) =
        WithLp.toLp 2 ((-(2 : ℝ)) • u, 0) := fun u ↦ by
    refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
    · rw [condatVuStep_fst]
      have harg : u - (σ : ℝ) • (gradf u + ContinuousLinearMap.adjoint K 0) = (-(2 : ℝ)) • u := by
        simp only [gradf, K, id_eq, map_zero, add_zero]
        change u - (3 : ℝ) • u = (-(2 : ℝ)) • u
        module
      rw [harg, proximalMap_zero_const σ hσ]
    · rw [condatVuStep_snd, hhc_eq, proximalMap_zero_const τ hτ]
      simp [K]
  have hfix0 : Function.IsFixedPt (condatVuStep gradf g h K σ τ) 0 := by
    change condatVuStep gradf g h K σ τ 0 = 0
    have h0 : (0 : WithLp 2 (E × E)) = WithLp.toLp 2 (0, 0) := rfl
    rw [h0, hT_eq 0, smul_zero]
  have hM_val : ∀ u : E,
      MonotoneOperator.metricNorm (condatVuMetricOp K σ τ) (WithLp.toLp 2 (u, 0)) ^ 2 =
        (1 / 3 : ℝ) * ‖u‖ ^ 2 := fun u ↦ by
    have hM := isMetricOperator_condatVuMetricOp hσ hτ hstep
    rw [MonotoneOperator.metricNorm_sq hM, condatVuMetricOp_apply, WithLp.prod_inner_apply]
    simp only [K, map_zero, zero_apply, sub_zero, neg_zero, smul_zero,
      inner_zero_right, add_zero, real_inner_smul_right, real_inner_self_eq_norm_sq]
    change (3 : ℝ)⁻¹ * ‖u‖ ^ 2 = (1 / 3 : ℝ) * ‖u‖ ^ 2
    norm_num
  have hgrow : MonotoneOperator.metricNorm (condatVuMetricOp K σ τ) (z - 0) <
      MonotoneOperator.metricNorm (condatVuMetricOp K σ τ)
        (condatVuStep gradf g h K σ τ z - condatVuStep gradf g h K σ τ 0) := by
    rw [sub_zero, hfix0.eq, sub_zero]
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hz_sq : MonotoneOperator.metricNorm (condatVuMetricOp K σ τ) z ^ 2 =
        (1 / 3 : ℝ) * ‖v‖ ^ 2 := hM_val v
    have hTz_sq : MonotoneOperator.metricNorm (condatVuMetricOp K σ τ)
        (condatVuStep gradf g h K σ τ z) ^ 2 = (4 / 3 : ℝ) * ‖v‖ ^ 2 := by
      have hTz_val : condatVuStep gradf g h K σ τ z =
          WithLp.toLp 2 ((-(2 : ℝ)) • v, 0) := hT_eq v
      rw [hTz_val, hM_val ((-(2 : ℝ)) • v), norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
      ring
    nlinarith [MonotoneOperator.metricNorm_nonneg (condatVuMetricOp K σ τ) z,
      MonotoneOperator.metricNorm_nonneg (condatVuMetricOp K σ τ)
        (condatVuStep gradf g h K σ τ z)]
  have hiter : ∀ t : ℕ, condatVuIter gradf g h K σ τ z t =
      WithLp.toLp 2 (((-2 : ℝ) ^ t) • v, 0) := fun t ↦ by
    induction t with
    | zero => simp [z]
    | succ t ih =>
      rw [condatVuIter_succ, ih, hT_eq, smul_smul, pow_succ']
  have hdiv : ¬ ∃ zBar, Tendsto (condatVuIter gradf g h K σ τ z) atTop (𝓝 zBar) := by
    rintro ⟨zBar, hzBar⟩
    have hnorm_lim : Tendsto (fun t ↦ ‖condatVuIter gradf g h K σ τ z t‖) atTop (𝓝 ‖zBar‖) :=
      hzBar.norm
    have hnorm_eq : (fun t ↦ ‖condatVuIter gradf g h K σ τ z t‖) =
        fun t ↦ (2 : ℝ) ^ t * ‖v‖ := by
      funext t
      rw [hiter t]
      have h2_eq : ‖WithLp.toLp 2 (((-2 : ℝ) ^ t) • v, (0 : E))‖ = ‖((-2 : ℝ) ^ t) • v‖ := by
        have hsq : ‖WithLp.toLp 2 (((-2 : ℝ) ^ t) • v, (0 : E))‖ ^ 2 =
            ‖((-2 : ℝ) ^ t) • v‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp
        nlinarith [norm_nonneg (WithLp.toLp 2 (((-2 : ℝ) ^ t) • v, (0 : E))),
          norm_nonneg (((-2 : ℝ) ^ t) • v)]
      rw [h2_eq, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hnorm_eq] at hnorm_lim
    have hpow_lim : Tendsto (fun t : ℕ ↦ (2 : ℝ) ^ t) atTop (𝓝 (‖zBar‖ / ‖v‖)) := by
      have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      simpa [hvn] using hnorm_lim.div_const ‖v‖
    have hpow_top : Tendsto (fun t : ℕ ↦ (2 : ℝ) ^ t) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    exact not_tendsto_atTop_of_tendsto_nhds hpow_lim hpow_top
  exact ⟨f, gradf, g, h, K, σ, τ, z, hf_conv, hf_smooth, hg_prop, hg_conv, hg_lsc,
    hh_prop, hh_conv, hh_lsc, hσ, hτ, hstep, hlt, hfix0, hgrow, hdiv⟩

end CondatVuWitnesses

end PaperLib.Optimization
