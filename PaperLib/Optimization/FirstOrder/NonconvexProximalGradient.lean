/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Existence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonconvex Proximal-Gradient Descent and Limiting Subgradient Complexity

For minimizing a composite objective $F(x) = f(x) + \psi(x)$ on a real inner product space $H$,
where $f : H \to \mathbb{R}$ has an $L$-Lipschitz Fréchet gradient $g : H \to H$ and
$\psi : H \to \overline{\mathbb{R}}$ is a general proper extended-real regularizer without any
convexity assumption on $f$ or $\psi$, this module establishes the variational optimality,
sufficient-descent, and $O(\varepsilon^{-2})$ limiting-subgradient stationarity theory of
forward–backward proximal-gradient splitting (Attouch, Bolte & Svaiter, *Mathematical Programming*
137 (2013), 91–129, Section 5.1; Beck, *First-Order Methods in Optimization* (2017), Chapter 10)
under standard Lean axioms:

1. **Resolvent attainment, regularizer subgradients, and composite subgradient residuals**:
   nonemptiness of `TauCeti.moreauYosidaResolvent` on proper metric spaces for bounded-below lower
   semicontinuous functionals, unconditional finiteness `ψ y ≠ ⊤` for proper `ψ` and positive step
   size, the nonconvex proximal Fermat inclusion
   `(θ : ℝ)⁻¹ • (x - y) ∈ VariationalAnalysis.innerFrechetSubdiff ψ y` (hence in
   `VariationalAnalysis.innerLimitingSubdiff ψ y`), the composite Fréchet/limiting subgradient
   inclusion
   `g xPlus - g x - (θ : ℝ)⁻¹ • (xPlus - x) ∈ innerLimitingSubdiff (erealCompositeObj f ψ) xPlus`,
   and the residual bound
   `‖g xPlus - g x - (θ : ℝ)⁻¹ • (xPlus - x)‖ ≤ (L + (θ : ℝ)⁻¹) * ‖xPlus - x‖`.
2. **Sufficient descent without convexity**: comparing the proximal step against the current iterate
   cancels the quadratic gradient norm term `(θ / 2) * ‖g x‖ ^ 2` and yields
   `compositeObj f ψ xPlus ≤ compositeObj f ψ x - (1 / (2 * θ) - L / 2) * ‖xPlus - x‖ ^ 2`, giving
   monotone objective decrease whenever `(θ : ℝ) * L ≤ 1`.
3. **Telescoping step-length sum and $O(\varepsilon^{-2})$ stationarity complexity**: for both
   general resolvent trajectories and `TauCeti.proxGradIter`, when `(θ : ℝ) * L < 1` and
   `compositeObj f ψ` is bounded below by `QStar`, the squared step norms telescope to
   `compositeObj f ψ (Z 0) - QStar`, the minimum step over `K ≥ 1` iterations decays as
   $O(K^{-1/2})$, and choosing
   `(L + (θ : ℝ)⁻¹) ^ 2 * (compositeObj f ψ (Z 0) - QStar) ≤ (1 / (2 * θ) - L / 2) * ε ^ 2 * K`
   produces `j < K` and `s ∈ innerLimitingSubdiff (erealCompositeObj f ψ) (Z (j + 1))` with
   `‖s‖ ≤ ε` and `compositeObj f ψ (Z (j + 1)) ≤ compositeObj f ψ (Z 0)`.
4. **Nonconvex regularizer witness and large-step sharpness counterexample**: the capped-quadratic
   penalty `cappedQuadReg x = (min (x ^ 2) 1 : EReal)` on `ℝ` (proper, lower semicontinuous,
   bounded below, with nonconvex epigraph) and explicit divergence of `proxGradIter` when
   `(θ : ℝ) * L > 1`.

## Main declarations

* `Optimization.moreauYosidaResolvent_nonempty_of_bddBelow`,
  `Optimization.proximalMap_mem_moreauYosidaResolvent_of_bddBelow`,
  `Optimization.proxGradStep_mem_moreauYosidaResolvent_of_bddBelow`,
  `Optimization.proxGradIter_succ_mem_moreauYosidaResolvent_of_bddBelow`:
  nonemptiness of nonconvex Moreau–Yosida resolvents and proximal-gradient step attainment on
  proper spaces.
* `Optimization.apply_ne_top_of_mem_moreauYosidaResolvent_of_isProper`,
  `Optimization.inv_smul_sub_mem_innerFrechetSubdiff_of_resolvent`,
  `Optimization.inv_smul_sub_mem_innerLimitingSubdiff_of_resolvent`,
  `Optimization.inv_smul_sub_mem_innerLimitingSubdiff_of_isProper`,
  `Optimization.sub_inv_smul_mem_innerFrechetSubdiff_erealCompositeObj`,
  `Optimization.sub_inv_smul_mem_innerLimitingSubdiff_erealCompositeObj`,
  `Optimization.norm_sub_inv_smul_le`,
  `Optimization.sub_inv_smul_mem_innerLimitingSubdiff_and_norm_le`:
  nonconvex proximal Fermat inclusions and composite subgradient residual bounds.
* `Optimization.toReal_add_inner_add_norm_sq_le_of_resolvent`,
  `Optimization.compositeObj_le_sub_of_resolvent`,
  `Optimization.compositeObj_le_sub_of_hasLipschitzGrad`,
  `Optimization.compositeObj_le_of_resolvent`,
  `Optimization.compositeObj_proxGradStep_le_sub`:
  nonconvex proximal-gradient sufficient-descent and objective-monotonicity inequalities.
* `Optimization.apply_ne_top_of_forall_mem_resolvent`,
  `Optimization.antitone_compositeObj_of_forall_mem_resolvent`,
  `Optimization.sum_norm_sub_sq_le_of_forall_mem_resolvent`,
  `Optimization.exists_norm_sub_sq_le_of_forall_mem_resolvent`,
  `Optimization.exists_norm_sub_le_sqrt_of_forall_mem_resolvent`,
  `Optimization.exists_mem_innerLimitingSubdiff_of_forall_mem_resolvent`,
  `Optimization.antitone_compositeObj_proxGradIter`,
  `Optimization.sum_norm_proxGradIter_sub_sq_le`,
  `Optimization.exists_norm_proxGradIter_sub_sq_le`,
  `Optimization.exists_mem_innerLimitingSubdiff_proxGradIter`,
  `Optimization.exists_mem_innerLimitingSubdiff_proxGradIter_of_bddBelow`:
  telescoping sums, $O(K^{-1/2})$ best-step rates, and $O(\varepsilon^{-2})$ limiting-subgradient
  stationarity complexity.
* `Optimization.cappedQuadReg`, `Optimization.not_convex_epigraph_cappedQuadReg`,
  `Optimization.proxGradStep_cappedQuadReg_four`,
  `Optimization.exists_nonconvex_proxGradIter_witness`,
  `Optimization.proxGradIter_large_step_counterexample`:
  nonconvex capped-quadratic witness and large-step divergence counterexample.

## References

* Zih-Syuan Huang, Ching-pei Lee, *Regularized Adaptive Momentum Dual Averaging with an
  Efficient Inexact Subproblem Solver for Training Structured Neural Network*, arXiv:2403.14398
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology TauCeti VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace

namespace Optimization

/-! ### Nonconvex resolvent attainment, Fermat subgradients, and composite residuals -/

section ResolventExistence

/-- On a proper pseudo-metric space, the Moreau–Yosida resolvent of any lower semicontinuous
extended-real functional bounded below by a real constant is nonempty for every step size
`θ : ℝ≥0` and base point `x`. -/
theorem moreauYosidaResolvent_nonempty_of_bddBelow {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] {ψ : X → EReal} (hlsc : LowerSemicontinuous ψ)
    (hbdd : ∃ c : ℝ, ∀ z, (c : EReal) ≤ ψ z) (θ : ℝ≥0) (x : X) :
    (moreauYosidaResolvent ψ θ x).Nonempty := by
  obtain ⟨c, hc⟩ := hbdd
  refine moreauYosidaResolvent_nonempty_of_lowerSemicontinuous (τ₀ := θ + 1) (x₀ := x) hlsc
    (lt_add_one θ) ?_
  have hle : (c : EReal) ≤ moreauYosida ψ (θ + 1) x := by
    rw [moreauYosida_eq_iInf]
    exact le_iInf fun z ↦ (hc z).trans (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))
  intro hbot
  rw [hbot] at hle
  exact EReal.coe_ne_bot c (le_bot_iff.1 hle)

/-- On a proper normed additive group, `proximalMap ψ θ x` belongs to `moreauYosidaResolvent ψ θ x`
whenever `ψ` is lower semicontinuous and bounded below by a real constant. -/
theorem proximalMap_mem_moreauYosidaResolvent_of_bddBelow {H : Type*} [NormedAddCommGroup H]
    [ProperSpace H] {ψ : H → EReal} (hlsc : LowerSemicontinuous ψ)
    (hbdd : ∃ c : ℝ, ∀ z, (c : EReal) ≤ ψ z) (θ : ℝ≥0) (x : H) :
    proximalMap ψ θ x ∈ moreauYosidaResolvent ψ θ x :=
  proximalMap_mem_of_nonempty (moreauYosidaResolvent_nonempty_of_bddBelow hlsc hbdd θ x)

/-- On a proper real normed space, `proxGradStep g ψ θ x` attains the forward–backward
Moreau–Yosida resolvent at `x - (θ : ℝ) • g x` whenever `ψ` is lower semicontinuous and bounded
below by a real constant. -/
theorem proxGradStep_mem_moreauYosidaResolvent_of_bddBelow {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [ProperSpace H] (g : H → H) {ψ : H → EReal}
    (hlsc : LowerSemicontinuous ψ) (hbdd : ∃ c : ℝ, ∀ z, (c : EReal) ≤ ψ z) (θ : ℝ≥0) (x : H) :
    proxGradStep g ψ θ x ∈ moreauYosidaResolvent ψ θ (x - (θ : ℝ) • g x) := by
  rw [proxGradStep_def]
  exact proximalMap_mem_moreauYosidaResolvent_of_bddBelow hlsc hbdd θ (x - (θ : ℝ) • g x)

/-- Every successor iterate of `proxGradIter` on a proper real normed space belongs to the
corresponding forward–backward Moreau–Yosida resolvent whenever `ψ` is lower semicontinuous and
bounded below by a real constant. -/
theorem proxGradIter_succ_mem_moreauYosidaResolvent_of_bddBelow {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [ProperSpace H] (g : H → H) {ψ : H → EReal}
    (hlsc : LowerSemicontinuous ψ) (hbdd : ∃ c : ℝ, ∀ z, (c : EReal) ≤ ψ z) (θ : ℝ≥0) (z₀ : H)
    (k : ℕ) :
    proxGradIter g ψ θ z₀ (k + 1) ∈
      moreauYosidaResolvent ψ θ
        (proxGradIter g ψ θ z₀ k - (θ : ℝ) • g (proxGradIter g ψ θ z₀ k)) := by
  rw [proxGradIter_succ]
  exact proxGradStep_mem_moreauYosidaResolvent_of_bddBelow g hlsc hbdd θ _

/-- For a proper functional `ψ` and positive step size `0 < θ`, any resolvent point
`y ∈ moreauYosidaResolvent ψ θ x` lies in the effective domain `ψ y ≠ ⊤`. -/
theorem apply_ne_top_of_mem_moreauYosidaResolvent_of_isProper {H : Type*} [NormedAddCommGroup H]
    {ψ : H → EReal} {θ : ℝ≥0} {x y : H} (hψ : IsProper ψ) (hθ : 0 < θ)
    (hy : y ∈ moreauYosidaResolvent ψ θ x) : ψ y ≠ ⊤ :=
  apply_ne_top_of_mem_moreauYosidaResolvent hy (moreauYosida_ne_top_of_isProper hψ hθ x)

end ResolventExistence

section ResolventSubgradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasFDerivAt_quadratic_penalty {θ : ℝ≥0} (hθ : 0 < θ) (x y : H) :
    HasFDerivAt (fun z : H ↦ dist x z ^ 2 / (2 * (θ : ℝ)))
      (innerSL ℝ ((θ : ℝ)⁻¹ • (y - x))) y := by
  have hθ0 : (θ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hθ).ne'
  have h_eq : (fun z : H ↦ dist x z ^ 2 / (2 * (θ : ℝ))) =
      fun z : H ↦ (2 * (θ : ℝ))⁻¹ • ‖z - x‖ ^ 2 := by
    ext z
    rw [dist_eq_norm', div_eq_inv_mul, smul_eq_mul]
  rw [h_eq]
  have hd : HasFDerivAt (fun z : H ↦ (2 * (θ : ℝ))⁻¹ • ‖z - x‖ ^ 2)
      ((2 * (θ : ℝ))⁻¹ • (2 • (innerSL ℝ (y - x)).comp (ContinuousLinearMap.id ℝ H))) y :=
    (((hasFDerivAt_id y).sub_const x).norm_sq).const_smul (2 * (θ : ℝ))⁻¹
  refine hd.congr_fderiv ?_
  rw [ContinuousLinearMap.comp_id, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul, ← map_smul]
  congr 2
  field_simp
  norm_num

/-- Nonconvex proximal Fermat rule: if `0 < θ` and `y ∈ moreauYosidaResolvent ψ θ x` with
`ψ y ≠ ⊥` and `ψ y ≠ ⊤`, then `(θ : ℝ)⁻¹ • (x - y)` belongs to the Hilbert Fréchet
subdifferential `innerFrechetSubdiff ψ y`. -/
theorem inv_smul_sub_mem_innerFrechetSubdiff_of_resolvent {ψ : H → EReal} {θ : ℝ≥0} {x y : H}
    (hθ : 0 < θ) (hy : y ∈ moreauYosidaResolvent ψ θ x) (hbot : ψ y ≠ ⊥) (htop : ψ y ≠ ⊤) :
    (θ : ℝ)⁻¹ • (x - y) ∈ innerFrechetSubdiff ψ y := by
  let q : H → ℝ := fun z ↦ dist x z ^ 2 / (2 * (θ : ℝ))
  have hmin : IsLocalMin (fun z ↦ ψ z + (q z : EReal)) y :=
    Filter.Eventually.of_forall fun z ↦ apply_add_le_apply_add_of_mem_moreauYosidaResolvent hθ hy z
  have hsum_bot : ψ y + (q y : EReal) ≠ ⊥ :=
    fun h ↦ (EReal.add_eq_bot_iff.1 h).elim hbot (EReal.coe_ne_bot _)
  have hsum_top : ψ y + (q y : EReal) ≠ ⊤ := EReal.add_ne_top htop (EReal.coe_ne_top _)
  have h0 : (0 : H →L[ℝ] ℝ) ∈ frechetSubdiff (fun z ↦ ψ z + (q z : EReal)) y :=
    zero_mem_frechetSubdiff_of_isLocalMin hsum_bot hsum_top hmin
  have hq : HasFDerivAt q (innerSL ℝ ((θ : ℝ)⁻¹ • (y - x))) y :=
    hasFDerivAt_quadratic_penalty hθ x y
  have hsub := (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hq).1 h0
  rw [mem_innerFrechetSubdiff_iff]
  have hlin : (0 : H →L[ℝ] ℝ) - innerSL ℝ ((θ : ℝ)⁻¹ • (y - x)) =
      innerSL ℝ ((θ : ℝ)⁻¹ • (x - y)) := by
    rw [zero_sub, ← map_neg, ← smul_neg, neg_sub]
  rwa [hlin] at hsub

/-- Nonconvex proximal limiting-subgradient inclusion: if `0 < θ` and
`y ∈ moreauYosidaResolvent ψ θ x` with `ψ y ≠ ⊥` and `ψ y ≠ ⊤`, then
`(θ : ℝ)⁻¹ • (x - y) ∈ innerLimitingSubdiff ψ y`. -/
theorem inv_smul_sub_mem_innerLimitingSubdiff_of_resolvent {ψ : H → EReal} {θ : ℝ≥0} {x y : H}
    (hθ : 0 < θ) (hy : y ∈ moreauYosidaResolvent ψ θ x) (hbot : ψ y ≠ ⊥) (htop : ψ y ≠ ⊤) :
    (θ : ℝ)⁻¹ • (x - y) ∈ innerLimitingSubdiff ψ y :=
  innerFrechetSubdiff_subset_innerLimitingSubdiff ψ y
    (inv_smul_sub_mem_innerFrechetSubdiff_of_resolvent hθ hy hbot htop)

/-- For proper `ψ` and `0 < θ`, any `y ∈ moreauYosidaResolvent ψ θ x` satisfies
`(θ : ℝ)⁻¹ • (x - y) ∈ innerLimitingSubdiff ψ y`. -/
theorem inv_smul_sub_mem_innerLimitingSubdiff_of_isProper {ψ : H → EReal} {θ : ℝ≥0} {x y : H}
    (hψ : IsProper ψ) (hθ : 0 < θ) (hy : y ∈ moreauYosidaResolvent ψ θ x) :
    (θ : ℝ)⁻¹ • (x - y) ∈ innerLimitingSubdiff ψ y :=
  inv_smul_sub_mem_innerLimitingSubdiff_of_resolvent hθ hy (hψ.ne_bot y)
    (apply_ne_top_of_mem_moreauYosidaResolvent_of_isProper hψ hθ hy)

/-- Composite Fréchet subgradient inclusion at a nonconvex forward–backward resolvent step:
if `0 < θ`, `xPlus ∈ moreauYosidaResolvent ψ θ (x - (θ : ℝ) • g x)` with `ψ xPlus` finite, and
`f` has Fréchet gradient `g xPlus` at `xPlus`, then
`g xPlus - g x - (θ : ℝ)⁻¹ • (xPlus - x) ∈ innerFrechetSubdiff (erealCompositeObj f ψ) xPlus`. -/
theorem sub_inv_smul_mem_innerFrechetSubdiff_erealCompositeObj {f : H → ℝ} {g : H → H}
    {ψ : H → EReal} {θ : ℝ≥0} {x xPlus : H} (hθ : 0 < θ)
    (hxPlus : xPlus ∈ moreauYosidaResolvent ψ θ (x - (θ : ℝ) • g x))
    (hbot : ψ xPlus ≠ ⊥) (htop : ψ xPlus ≠ ⊤)
    (hf : HasFDerivAt f (innerSL ℝ (g xPlus)) xPlus) :
    g xPlus - g x - (θ : ℝ)⁻¹ • (xPlus - x) ∈
      innerFrechetSubdiff (erealCompositeObj f ψ) xPlus := by
  have hθ0 : (θ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hθ).ne'
  have hψ_sub : (θ : ℝ)⁻¹ • ((x - (θ : ℝ) • g x) - xPlus) ∈ innerFrechetSubdiff ψ xPlus :=
    inv_smul_sub_mem_innerFrechetSubdiff_of_resolvent hθ hxPlus hbot htop
  rw [mem_innerFrechetSubdiff_iff] at hψ_sub ⊢
  have h_obj : erealCompositeObj f ψ = fun z ↦ ψ z + (f z : EReal) := by
    ext z
    rw [erealCompositeObj_def, add_comm]
  rw [h_obj, mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hf]
  have hvec : innerSL ℝ (g xPlus - g x - (θ : ℝ)⁻¹ • (xPlus - x)) - innerSL ℝ (g xPlus) =
      innerSL ℝ ((θ : ℝ)⁻¹ • ((x - (θ : ℝ) • g x) - xPlus)) := by
    rw [← map_sub]
    congr 1
    rw [smul_sub, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hθ0, one_smul]
    abel
  rwa [hvec]

/-- Composite limiting-subgradient inclusion at a nonconvex forward–backward resolvent step:
if `0 < θ`, `xPlus ∈ moreauYosidaResolvent ψ θ (x - (θ : ℝ) • g x)` with `ψ xPlus` finite, and
`f` has Fréchet gradient `g xPlus` at `xPlus`, then
`g xPlus - g x - (θ : ℝ)⁻¹ • (xPlus - x) ∈ innerLimitingSubdiff (erealCompositeObj f ψ) xPlus`. -/
theorem sub_inv_smul_mem_innerLimitingSubdiff_erealCompositeObj {f : H → ℝ} {g : H → H}
    {ψ : H → EReal} {θ : ℝ≥0} {x xPlus : H} (hθ : 0 < θ)
    (hxPlus : xPlus ∈ moreauYosidaResolvent ψ θ (x - (θ : ℝ) • g x))
    (hbot : ψ xPlus ≠ ⊥) (htop : ψ xPlus ≠ ⊤)
    (hf : HasFDerivAt f (innerSL ℝ (g xPlus)) xPlus) :
    g xPlus - g x - (θ : ℝ)⁻¹ • (xPlus - x) ∈
      innerLimitingSubdiff (erealCompositeObj f ψ) xPlus :=
  innerFrechetSubdiff_subset_innerLimitingSubdiff (erealCompositeObj f ψ) xPlus
    (sub_inv_smul_mem_innerFrechetSubdiff_erealCompositeObj hθ hxPlus hbot htop hf)

/-- Norm bound on the composite proximal-gradient subgradient residual under a pairwise gradient
Lipschitz estimate `‖g xPlus - g x‖ ≤ L * ‖xPlus - x‖`. -/
theorem norm_sub_inv_smul_le {g : H → H} {L : ℝ} {θ : ℝ≥0} {x xPlus : H}
    (hg : ‖g xPlus - g x‖ ≤ L * ‖xPlus - x‖) :
    ‖g xPlus - g x - (θ : ℝ)⁻¹ • (xPlus - x)‖ ≤ (L + (θ : ℝ)⁻¹) * ‖xPlus - x‖ := by
  calc
    ‖g xPlus - g x - (θ : ℝ)⁻¹ • (xPlus - x)‖
        ≤ ‖g xPlus - g x‖ + ‖(θ : ℝ)⁻¹ • (xPlus - x)‖ := norm_sub_le _ _
    _ = ‖g xPlus - g x‖ + (θ : ℝ)⁻¹ * ‖xPlus - x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_nonneg θ))]
    _ ≤ L * ‖xPlus - x‖ + (θ : ℝ)⁻¹ * ‖xPlus - x‖ := by linarith
    _ = (L + (θ : ℝ)⁻¹) * ‖xPlus - x‖ := by ring

/-- Combined composite limiting-subgradient membership and residual norm bound under
`HasLipschitzGrad L f g` and properness of `ψ`. -/
theorem sub_inv_smul_mem_innerLimitingSubdiff_and_norm_le {f : H → ℝ} {g : H → H}
    {ψ : H → EReal} {L : ℝ} {θ : ℝ≥0} {x xPlus : H} (hf : HasLipschitzGrad L f g)
    (hψ : IsProper ψ) (hθ : 0 < θ)
    (hxPlus : xPlus ∈ moreauYosidaResolvent ψ θ (x - (θ : ℝ) • g x)) :
    g xPlus - g x - (θ : ℝ)⁻¹ • (xPlus - x) ∈
        innerLimitingSubdiff (erealCompositeObj f ψ) xPlus ∧
      ‖g xPlus - g x - (θ : ℝ)⁻¹ • (xPlus - x)‖ ≤ (L + (θ : ℝ)⁻¹) * ‖xPlus - x‖ :=
  ⟨sub_inv_smul_mem_innerLimitingSubdiff_erealCompositeObj hθ hxPlus (hψ.ne_bot xPlus)
      (apply_ne_top_of_mem_moreauYosidaResolvent_of_isProper hψ hθ hxPlus) (hf.hasFDerivAt xPlus),
    norm_sub_inv_smul_le (hf.lipschitz xPlus x)⟩

end ResolventSubgradient

/-! ### Sufficient descent without convexity of `f` or `ψ` -/

section SufficientDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nonconvex proximal regularizer decrease: comparing `xPlus ∈ moreauYosidaResolvent ψ θ
(x - (θ : ℝ) • g x)` against `x ∈ dom(ψ)` cancels `(θ / 2) * ‖g x‖ ^ 2` and yields
`(ψ xPlus).toReal + ⟪g x, xPlus - x⟫ + (1 / (2 * θ)) * ‖xPlus - x‖ ^ 2 ≤ (ψ x).toReal`. -/
theorem toReal_add_inner_add_norm_sq_le_of_resolvent {g : H → H} {ψ : H → EReal} {θ : ℝ≥0}
    {x xPlus : H} (hψ : IsProper ψ) (hθ : 0 < θ) (hx : ψ x ≠ ⊤)
    (hxPlus : xPlus ∈ moreauYosidaResolvent ψ θ (x - (θ : ℝ) • g x)) :
    (ψ xPlus).toReal + ⟪g x, xPlus - x⟫ + 1 / (2 * (θ : ℝ)) * ‖xPlus - x‖ ^ 2 ≤
      (ψ x).toReal := by
  have hθ0 : (θ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hθ).ne'
  have hxPlus_top : ψ xPlus ≠ ⊤ :=
    apply_ne_top_of_mem_moreauYosidaResolvent_of_isProper hψ hθ hxPlus
  have hraw := apply_add_le_apply_add_of_mem_moreauYosidaResolvent hθ hxPlus x
  rw [← EReal.coe_toReal hxPlus_top (hψ.ne_bot xPlus), ← EReal.coe_toReal hx (hψ.ne_bot x),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hraw
  have hd_left : dist (x - (θ : ℝ) • g x) xPlus ^ 2 =
      ‖xPlus - x‖ ^ 2 + 2 * (θ : ℝ) * ⟪g x, xPlus - x⟫ + ‖(θ : ℝ) • g x‖ ^ 2 := by
    rw [dist_comm, dist_eq_norm]
    have hv : xPlus - (x - (θ : ℝ) • g x) = (xPlus - x) + (θ : ℝ) • g x := by abel
    rw [hv, @norm_add_sq_real H _ _ (xPlus - x) ((θ : ℝ) • g x), inner_smul_right,
      real_inner_comm]
    ring
  have hd_right : dist (x - (θ : ℝ) • g x) x ^ 2 = ‖(θ : ℝ) • g x‖ ^ 2 := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  rw [hd_left, hd_right] at hraw
  have hdiv : (‖xPlus - x‖ ^ 2 + 2 * (θ : ℝ) * ⟪g x, xPlus - x⟫ + ‖(θ : ℝ) • g x‖ ^ 2) /
        (2 * (θ : ℝ)) =
      1 / (2 * (θ : ℝ)) * ‖xPlus - x‖ ^ 2 + ⟪g x, xPlus - x⟫ +
        ‖(θ : ℝ) • g x‖ ^ 2 / (2 * (θ : ℝ)) := by
    field_simp
  linarith

/-- Nonconvex proximal-gradient sufficient descent: combining the proximal regularizer inequality
with the quadratic upper bound `f xPlus ≤ f x + ⟪g x, xPlus - x⟫ + (L / 2) * ‖xPlus - x‖ ^ 2`
gives `compositeObj f ψ xPlus ≤ compositeObj f ψ x - (1 / (2 * θ) - L / 2) * ‖xPlus - x‖ ^ 2`. -/
theorem compositeObj_le_sub_of_resolvent {f : H → ℝ} {g : H → H} {ψ : H → EReal} {L : ℝ}
    {θ : ℝ≥0} {x xPlus : H} (hψ : IsProper ψ) (hθ : 0 < θ) (hx : ψ x ≠ ⊤)
    (hf : f xPlus ≤ f x + ⟪g x, xPlus - x⟫ + L / 2 * ‖xPlus - x‖ ^ 2)
    (hxPlus : xPlus ∈ moreauYosidaResolvent ψ θ (x - (θ : ℝ) • g x)) :
    compositeObj f ψ xPlus ≤
      compositeObj f ψ x - (1 / (2 * (θ : ℝ)) - L / 2) * ‖xPlus - x‖ ^ 2 := by
  have hreg := toReal_add_inner_add_norm_sq_le_of_resolvent hψ hθ hx hxPlus
  rw [compositeObj_def, compositeObj_def]
  linarith

/-- Nonconvex proximal-gradient sufficient descent under `HasLipschitzGrad L f g`. -/
theorem compositeObj_le_sub_of_hasLipschitzGrad {f : H → ℝ} {g : H → H} {ψ : H → EReal} {L : ℝ}
    {θ : ℝ≥0} {x xPlus : H} (hf : HasLipschitzGrad L f g) (hψ : IsProper ψ) (hθ : 0 < θ)
    (hx : ψ x ≠ ⊤) (hxPlus : xPlus ∈ moreauYosidaResolvent ψ θ (x - (θ : ℝ) • g x)) :
    compositeObj f ψ xPlus ≤
      compositeObj f ψ x - (1 / (2 * (θ : ℝ)) - L / 2) * ‖xPlus - x‖ ^ 2 :=
  compositeObj_le_sub_of_resolvent hψ hθ hx (hf.apply_le_add_inner_add_div_norm_sq x xPlus) hxPlus

private lemma descent_coeff_nonneg {L : ℝ} {θ : ℝ≥0} (hθ : 0 < θ) (hθL : (θ : ℝ) * L ≤ 1) :
    0 ≤ 1 / (2 * (θ : ℝ)) - L / 2 := by
  have hθ_pos : (0 : ℝ) < θ := NNReal.coe_pos.2 hθ
  have h_eq : 1 / (2 * (θ : ℝ)) - L / 2 = (1 - (θ : ℝ) * L) / (2 * (θ : ℝ)) := by
    field_simp
  rw [h_eq]
  exact div_nonneg (sub_nonneg.2 hθL) (by positivity)

private lemma descent_coeff_pos {L : ℝ} {θ : ℝ≥0} (hθ : 0 < θ) (hθL : (θ : ℝ) * L < 1) :
    0 < 1 / (2 * (θ : ℝ)) - L / 2 := by
  have hθ_pos : (0 : ℝ) < θ := NNReal.coe_pos.2 hθ
  have h_eq : 1 / (2 * (θ : ℝ)) - L / 2 = (1 - (θ : ℝ) * L) / (2 * (θ : ℝ)) := by
    field_simp
  rw [h_eq]
  exact div_pos (sub_pos.2 hθL) (by positivity)

/-- Objective monotonicity at a nonconvex forward–backward step whenever `(θ : ℝ) * L ≤ 1`. -/
theorem compositeObj_le_of_resolvent {f : H → ℝ} {g : H → H} {ψ : H → EReal} {L : ℝ} {θ : ℝ≥0}
    {x xPlus : H} (hψ : IsProper ψ) (hθ : 0 < θ) (hθL : (θ : ℝ) * L ≤ 1) (hx : ψ x ≠ ⊤)
    (hf : f xPlus ≤ f x + ⟪g x, xPlus - x⟫ + L / 2 * ‖xPlus - x‖ ^ 2)
    (hxPlus : xPlus ∈ moreauYosidaResolvent ψ θ (x - (θ : ℝ) • g x)) :
    compositeObj f ψ xPlus ≤ compositeObj f ψ x := by
  have hdesc := compositeObj_le_sub_of_resolvent hψ hθ hx hf hxPlus
  have hnonneg : 0 ≤ (1 / (2 * (θ : ℝ)) - L / 2) * ‖xPlus - x‖ ^ 2 :=
    mul_nonneg (descent_coeff_nonneg hθ hθL) (sq_nonneg _)
  linarith

/-- Nonconvex sufficient descent specialized to `proxGradStep g ψ θ x` whenever the resolvent at
`x - (θ : ℝ) • g x` is nonempty. -/
theorem compositeObj_proxGradStep_le_sub {f : H → ℝ} {g : H → H} {ψ : H → EReal} {L : ℝ}
    {θ : ℝ≥0} {x : H} (hψ : IsProper ψ) (hθ : 0 < θ) (hx : ψ x ≠ ⊤)
    (hf : ∀ u v, f v ≤ f u + ⟪g u, v - u⟫ + L / 2 * ‖v - u‖ ^ 2)
    (hne : (moreauYosidaResolvent ψ θ (x - (θ : ℝ) • g x)).Nonempty) :
    compositeObj f ψ (proxGradStep g ψ θ x) ≤
      compositeObj f ψ x - (1 / (2 * (θ : ℝ)) - L / 2) * ‖proxGradStep g ψ θ x - x‖ ^ 2 := by
  refine compositeObj_le_sub_of_resolvent hψ hθ hx (hf x (proxGradStep g ψ θ x)) ?_
  rw [proxGradStep_def]
  exact proximalMap_mem_of_nonempty hne

end SufficientDescent

/-! ### Telescoping step-length sums and $O(\varepsilon^{-2})$ stationarity complexity -/

section Complexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma quad_upper_of_fderiv_and_lipschitz {f : H → ℝ} {g : H → H} {L : ℝ}
    (hf_deriv : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_lip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (u v : H) :
    f v ≤ f u + ⟪g u, v - u⟫ + L / 2 * ‖v - u‖ ^ 2 := by
  by_cases huv : u = v
  · subst huv
    simp
  · have hpos : 0 < ‖u - v‖ := norm_sub_pos_iff.2 huv
    have hL : 0 ≤ L := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg_lip u v)) hpos
    exact (HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq ⟨hL, hf_deriv, hg_lip⟩) u v

/-- Every iterate of a forward–backward resolvent sequence starting in `dom(ψ)` remains in
`dom(ψ)` (`ψ (Z k) ≠ ⊤`) when `ψ` is proper and `0 < θ`. -/
theorem apply_ne_top_of_forall_mem_resolvent {g : H → H} {ψ : H → EReal} {θ : ℝ≥0} {Z : ℕ → H}
    (hψ : IsProper ψ) (hθ : 0 < θ) (hZ0 : ψ (Z 0) ≠ ⊤)
    (hZ : ∀ j, Z (j + 1) ∈ moreauYosidaResolvent ψ θ (Z j - (θ : ℝ) • g (Z j))) (k : ℕ) :
    ψ (Z k) ≠ ⊤ := by
  cases k with
  | zero => exact hZ0
  | succ j => exact apply_ne_top_of_mem_moreauYosidaResolvent_of_isProper hψ hθ (hZ j)

/-- Monotonicity (`Antitone`) of the composite objective `k ↦ compositeObj f ψ (Z k)` along any
nonconvex forward–backward resolvent sequence with `(θ : ℝ) * L ≤ 1`. -/
theorem antitone_compositeObj_of_forall_mem_resolvent {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {L : ℝ} {θ : ℝ≥0} {Z : ℕ → H} (hψ : IsProper ψ) (hθ : 0 < θ) (hθL : (θ : ℝ) * L ≤ 1)
    (hZ0 : ψ (Z 0) ≠ ⊤)
    (hZ : ∀ j, Z (j + 1) ∈ moreauYosidaResolvent ψ θ (Z j - (θ : ℝ) • g (Z j)))
    (hf : ∀ u v, f v ≤ f u + ⟪g u, v - u⟫ + L / 2 * ‖v - u‖ ^ 2) :
    Antitone (fun k ↦ compositeObj f ψ (Z k)) :=
  antitone_nat_of_succ_le fun j ↦
    compositeObj_le_of_resolvent hψ hθ hθL
      (apply_ne_top_of_forall_mem_resolvent hψ hθ hZ0 hZ j) (hf (Z j) (Z (j + 1))) (hZ j)

/-- Telescoping squared-step-length bound along a nonconvex forward–backward resolvent sequence
when `compositeObj f ψ` is bounded below on `dom(ψ)` by `QStar`. -/
theorem sum_norm_sub_sq_le_of_forall_mem_resolvent {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {L QStar : ℝ} {θ : ℝ≥0} {Z : ℕ → H} (hψ : IsProper ψ) (hθ : 0 < θ) (hZ0 : ψ (Z 0) ≠ ⊤)
    (hZ : ∀ j, Z (j + 1) ∈ moreauYosidaResolvent ψ θ (Z j - (θ : ℝ) • g (Z j)))
    (hf : ∀ u v, f v ≤ f u + ⟪g u, v - u⟫ + L / 2 * ‖v - u‖ ^ 2)
    (hQStar : ∀ z, ψ z ≠ ⊤ → QStar ≤ compositeObj f ψ z) (K : ℕ) :
    (1 / (2 * (θ : ℝ)) - L / 2) * ∑ j ∈ Finset.range K, ‖Z (j + 1) - Z j‖ ^ 2 ≤
      compositeObj f ψ (Z 0) - QStar := by
  have htel : (1 / (2 * (θ : ℝ)) - L / 2) * ∑ j ∈ Finset.range K, ‖Z (j + 1) - Z j‖ ^ 2 ≤
      compositeObj f ψ (Z 0) - compositeObj f ψ (Z K) := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hk_top := apply_ne_top_of_forall_mem_resolvent hψ hθ hZ0 hZ k
      have hstep := compositeObj_le_sub_of_resolvent hψ hθ hk_top (hf (Z k) (Z (k + 1))) (hZ k)
      linarith
  have hlow : QStar ≤ compositeObj f ψ (Z K) :=
    hQStar (Z K) (apply_ne_top_of_forall_mem_resolvent hψ hθ hZ0 hZ K)
  linarith

/-- Minimum squared step-length $O(1 / K)$ rate over `j < K` (`1 ≤ K`) for a nonconvex
forward–backward resolvent sequence when `(θ : ℝ) * L < 1`. -/
theorem exists_norm_sub_sq_le_of_forall_mem_resolvent {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {L QStar : ℝ} {θ : ℝ≥0} {Z : ℕ → H} (hψ : IsProper ψ) (hθ : 0 < θ)
    (hθL : (θ : ℝ) * L < 1) (hZ0 : ψ (Z 0) ≠ ⊤)
    (hZ : ∀ j, Z (j + 1) ∈ moreauYosidaResolvent ψ θ (Z j - (θ : ℝ) • g (Z j)))
    (hf : ∀ u v, f v ≤ f u + ⟪g u, v - u⟫ + L / 2 * ‖v - u‖ ^ 2)
    (hQStar : ∀ z, ψ z ≠ ⊤ → QStar ≤ compositeObj f ψ z) {K : ℕ} (hK : 1 ≤ K) :
    ∃ j < K,
      ‖Z (j + 1) - Z j‖ ^ 2 ≤
        (compositeObj f ψ (Z 0) - QStar) / ((1 / (2 * (θ : ℝ)) - L / 2) * (K : ℝ)) := by
  have hc : 0 < 1 / (2 * (θ : ℝ)) - L / 2 := descent_coeff_pos hθ hθL
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hne : (Finset.range K).Nonempty :=
    ⟨0, Finset.mem_range.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)⟩
  obtain ⟨j, hj_mem, hj_min⟩ :=
    Finset.exists_min_image (Finset.range K) (fun i ↦ ‖Z (i + 1) - Z i‖ ^ 2) hne
  refine ⟨j, Finset.mem_range.1 hj_mem, ?_⟩
  have hcard_le : (K : ℝ) * ‖Z (j + 1) - Z j‖ ^ 2 ≤
      ∑ i ∈ Finset.range K, ‖Z (i + 1) - Z i‖ ^ 2 := by
    calc
      (K : ℝ) * ‖Z (j + 1) - Z j‖ ^ 2
          = ∑ _i ∈ Finset.range K, ‖Z (j + 1) - Z j‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range K, ‖Z (i + 1) - Z i‖ ^ 2 :=
            Finset.sum_le_sum fun i hi ↦ hj_min i hi
  have hsum := sum_norm_sub_sq_le_of_forall_mem_resolvent hψ hθ hZ0 hZ hf hQStar K
  rw [le_div_iff₀ (mul_pos hc hK_pos)]
  calc
    ‖Z (j + 1) - Z j‖ ^ 2 * ((1 / (2 * (θ : ℝ)) - L / 2) * (K : ℝ))
        = (1 / (2 * (θ : ℝ)) - L / 2) * ((K : ℝ) * ‖Z (j + 1) - Z j‖ ^ 2) := by ring
    _ ≤ (1 / (2 * (θ : ℝ)) - L / 2) * ∑ i ∈ Finset.range K, ‖Z (i + 1) - Z i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hcard_le hc.le
    _ ≤ compositeObj f ψ (Z 0) - QStar := hsum

/-- Square-root $O(K^{-1/2})$ minimum step-length bound over `j < K` (`1 ≤ K`) for a nonconvex
forward–backward resolvent sequence when `(θ : ℝ) * L < 1`. -/
theorem exists_norm_sub_le_sqrt_of_forall_mem_resolvent {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {L QStar : ℝ} {θ : ℝ≥0} {Z : ℕ → H} (hψ : IsProper ψ) (hθ : 0 < θ)
    (hθL : (θ : ℝ) * L < 1) (hZ0 : ψ (Z 0) ≠ ⊤)
    (hZ : ∀ j, Z (j + 1) ∈ moreauYosidaResolvent ψ θ (Z j - (θ : ℝ) • g (Z j)))
    (hf : ∀ u v, f v ≤ f u + ⟪g u, v - u⟫ + L / 2 * ‖v - u‖ ^ 2)
    (hQStar : ∀ z, ψ z ≠ ⊤ → QStar ≤ compositeObj f ψ z) {K : ℕ} (hK : 1 ≤ K) :
    ∃ j < K,
      ‖Z (j + 1) - Z j‖ ≤
        Real.sqrt
          ((compositeObj f ψ (Z 0) - QStar) / ((1 / (2 * (θ : ℝ)) - L / 2) * (K : ℝ))) := by
  obtain ⟨j, hj, hsq⟩ :=
    exists_norm_sub_sq_le_of_forall_mem_resolvent hψ hθ hθL hZ0 hZ hf hQStar hK
  refine ⟨j, hj, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- $O(\varepsilon^{-2})$ inexact limiting-subgradient stationarity attainment along any nonconvex
forward–backward resolvent sequence: whenever `(θ : ℝ) * L < 1`, `0 < ε`, `1 ≤ K`, and
`(L + (θ : ℝ)⁻¹) ^ 2 * (compositeObj f ψ (Z 0) - QStar) ≤ (1 / (2 * θ) - L / 2) * ε ^ 2 * K`,
there exist `j < K` and `s ∈ innerLimitingSubdiff (erealCompositeObj f ψ) (Z (j + 1))` with
`‖s‖ ≤ ε` and `compositeObj f ψ (Z (j + 1)) ≤ compositeObj f ψ (Z 0)`. -/
theorem exists_mem_innerLimitingSubdiff_of_forall_mem_resolvent {f : H → ℝ} {g : H → H}
    {ψ : H → EReal} {L QStar ε : ℝ} {θ : ℝ≥0} {Z : ℕ → H}
    (hf_deriv : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg_lip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hψ : IsProper ψ) (hθ : 0 < θ) (hθL : (θ : ℝ) * L < 1) (hZ0 : ψ (Z 0) ≠ ⊤)
    (hZ : ∀ j, Z (j + 1) ∈ moreauYosidaResolvent ψ θ (Z j - (θ : ℝ) • g (Z j)))
    (hQStar : ∀ z, ψ z ≠ ⊤ → QStar ≤ compositeObj f ψ z)
    (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K)
    (hK_bound : (L + (θ : ℝ)⁻¹) ^ 2 * (compositeObj f ψ (Z 0) - QStar) ≤
      (1 / (2 * (θ : ℝ)) - L / 2) * ε ^ 2 * (K : ℝ)) :
    ∃ j < K, ∃ s ∈ innerLimitingSubdiff (erealCompositeObj f ψ) (Z (j + 1)),
      ‖s‖ ≤ ε ∧ compositeObj f ψ (Z (j + 1)) ≤ compositeObj f ψ (Z 0) := by
  have hf_quad : ∀ u v, f v ≤ f u + ⟪g u, v - u⟫ + L / 2 * ‖v - u‖ ^ 2 :=
    quad_upper_of_fderiv_and_lipschitz hf_deriv hg_lip
  obtain ⟨j, hj, hstep_sq⟩ :=
    exists_norm_sub_sq_le_of_forall_mem_resolvent hψ hθ hθL hZ0 hZ hf_quad hQStar hK
  let s : H := g (Z (j + 1)) - g (Z j) - (θ : ℝ)⁻¹ • (Z (j + 1) - Z j)
  have hs_mem : s ∈ innerLimitingSubdiff (erealCompositeObj f ψ) (Z (j + 1)) :=
    sub_inv_smul_mem_innerLimitingSubdiff_erealCompositeObj hθ (hZ j) (hψ.ne_bot _)
      (apply_ne_top_of_mem_moreauYosidaResolvent_of_isProper hψ hθ (hZ j))
      (hf_deriv (Z (j + 1)))
  have hs_lip : ‖s‖ ≤ (L + (θ : ℝ)⁻¹) * ‖Z (j + 1) - Z j‖ :=
    norm_sub_inv_smul_le (hg_lip (Z (j + 1)) (Z j))
  have hs_le_ε : ‖s‖ ≤ ε := by
    by_cases hLθ : L + (θ : ℝ)⁻¹ ≤ 0
    · have hnonpos : (L + (θ : ℝ)⁻¹) * ‖Z (j + 1) - Z j‖ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hLθ (norm_nonneg _)
      linarith
    · push Not at hLθ
      have hc : 0 < 1 / (2 * (θ : ℝ)) - L / 2 := descent_coeff_pos hθ hθL
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
      have hcK_pos : 0 < (1 / (2 * (θ : ℝ)) - L / 2) * (K : ℝ) := mul_pos hc hK_pos
      have hs_sq_step : ‖s‖ ^ 2 ≤ (L + (θ : ℝ)⁻¹) ^ 2 * ‖Z (j + 1) - Z j‖ ^ 2 := by
        calc
          ‖s‖ ^ 2 ≤ ((L + (θ : ℝ)⁻¹) * ‖Z (j + 1) - Z j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hs_lip 2
          _ = (L + (θ : ℝ)⁻¹) ^ 2 * ‖Z (j + 1) - Z j‖ ^ 2 := mul_pow _ _ 2
      have hmul_step :
          ((1 / (2 * (θ : ℝ)) - L / 2) * (K : ℝ)) * ‖Z (j + 1) - Z j‖ ^ 2 ≤
            compositeObj f ψ (Z 0) - QStar := by
        rw [mul_comm]
        exact (le_div_iff₀ hcK_pos).1 hstep_sq
      have hprod :
          ((1 / (2 * (θ : ℝ)) - L / 2) * (K : ℝ)) * ‖s‖ ^ 2 ≤
            ((1 / (2 * (θ : ℝ)) - L / 2) * (K : ℝ)) * ε ^ 2 := by
        calc
          ((1 / (2 * (θ : ℝ)) - L / 2) * (K : ℝ)) * ‖s‖ ^ 2
              ≤ ((1 / (2 * (θ : ℝ)) - L / 2) * (K : ℝ)) *
                  ((L + (θ : ℝ)⁻¹) ^ 2 * ‖Z (j + 1) - Z j‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hs_sq_step hcK_pos.le
          _ = (L + (θ : ℝ)⁻¹) ^ 2 *
                (((1 / (2 * (θ : ℝ)) - L / 2) * (K : ℝ)) * ‖Z (j + 1) - Z j‖ ^ 2) := by ring
          _ ≤ (L + (θ : ℝ)⁻¹) ^ 2 * (compositeObj f ψ (Z 0) - QStar) :=
                mul_le_mul_of_nonneg_left hmul_step (sq_nonneg _)
          _ ≤ (1 / (2 * (θ : ℝ)) - L / 2) * ε ^ 2 * (K : ℝ) := hK_bound
          _ = ((1 / (2 * (θ : ℝ)) - L / 2) * (K : ℝ)) * ε ^ 2 := by ring
      have hsq : ‖s‖ ^ 2 ≤ ε ^ 2 := le_of_mul_le_mul_left hprod hcK_pos
      have habs : |‖s‖| ≤ |ε| := sq_le_sq.1 hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hε] at habs
  have hmono := antitone_compositeObj_of_forall_mem_resolvent hψ hθ hθL.le hZ0 hZ hf_quad
    (Nat.zero_le (j + 1))
  exact ⟨j, hj, s, hs_mem, hs_le_ε, hmono⟩

private lemma proxGradIter_succ_mem_of_nonempty {g : H → H} {ψ : H → EReal} {θ : ℝ≥0} {z₀ : H}
    (hne : ∀ j, (moreauYosidaResolvent ψ θ
      (proxGradIter g ψ θ z₀ j - (θ : ℝ) • g (proxGradIter g ψ θ z₀ j))).Nonempty)
    (j : ℕ) :
    proxGradIter g ψ θ z₀ (j + 1) ∈
      moreauYosidaResolvent ψ θ
        (proxGradIter g ψ θ z₀ j - (θ : ℝ) • g (proxGradIter g ψ θ z₀ j)) := by
  rw [proxGradIter_succ, proxGradStep_def]
  exact proximalMap_mem_of_nonempty (hne j)

/-- Monotonicity (`Antitone`) of `k ↦ compositeObj f ψ (proxGradIter g ψ θ z₀ k)` when every
forward–backward resolvent along the trajectory is nonempty and `(θ : ℝ) * L ≤ 1`. -/
theorem antitone_compositeObj_proxGradIter {f : H → ℝ} {g : H → H} {ψ : H → EReal} {L : ℝ}
    {θ : ℝ≥0} {z₀ : H} (hψ : IsProper ψ) (hθ : 0 < θ) (hθL : (θ : ℝ) * L ≤ 1)
    (hz₀ : ψ z₀ ≠ ⊤)
    (hne : ∀ j, (moreauYosidaResolvent ψ θ
      (proxGradIter g ψ θ z₀ j - (θ : ℝ) • g (proxGradIter g ψ θ z₀ j))).Nonempty)
    (hf : ∀ u v, f v ≤ f u + ⟪g u, v - u⟫ + L / 2 * ‖v - u‖ ^ 2) :
    Antitone (fun k ↦ compositeObj f ψ (proxGradIter g ψ θ z₀ k)) :=
  antitone_compositeObj_of_forall_mem_resolvent hψ hθ hθL hz₀
    (proxGradIter_succ_mem_of_nonempty hne) hf

/-- Telescoping squared-step-length bound for `proxGradIter g ψ θ z₀` when every forward–backward
resolvent along the trajectory is nonempty and `compositeObj f ψ` is bounded below by `QStar`. -/
theorem sum_norm_proxGradIter_sub_sq_le {f : H → ℝ} {g : H → H} {ψ : H → EReal} {L QStar : ℝ}
    {θ : ℝ≥0} {z₀ : H} (hψ : IsProper ψ) (hθ : 0 < θ) (hz₀ : ψ z₀ ≠ ⊤)
    (hne : ∀ j, (moreauYosidaResolvent ψ θ
      (proxGradIter g ψ θ z₀ j - (θ : ℝ) • g (proxGradIter g ψ θ z₀ j))).Nonempty)
    (hf : ∀ u v, f v ≤ f u + ⟪g u, v - u⟫ + L / 2 * ‖v - u‖ ^ 2)
    (hQStar : ∀ z, ψ z ≠ ⊤ → QStar ≤ compositeObj f ψ z) (K : ℕ) :
    (1 / (2 * (θ : ℝ)) - L / 2) *
        ∑ j ∈ Finset.range K,
          ‖proxGradIter g ψ θ z₀ (j + 1) - proxGradIter g ψ θ z₀ j‖ ^ 2 ≤
      compositeObj f ψ z₀ - QStar :=
  sum_norm_sub_sq_le_of_forall_mem_resolvent hψ hθ hz₀ (proxGradIter_succ_mem_of_nonempty hne) hf
    hQStar K

/-- Minimum squared step-length $O(1 / K)$ rate for `proxGradIter g ψ θ z₀` when `(θ : ℝ) * L < 1`
and every forward–backward resolvent along the trajectory is nonempty. -/
theorem exists_norm_proxGradIter_sub_sq_le {f : H → ℝ} {g : H → H} {ψ : H → EReal} {L QStar : ℝ}
    {θ : ℝ≥0} {z₀ : H} (hψ : IsProper ψ) (hθ : 0 < θ) (hθL : (θ : ℝ) * L < 1) (hz₀ : ψ z₀ ≠ ⊤)
    (hne : ∀ j, (moreauYosidaResolvent ψ θ
      (proxGradIter g ψ θ z₀ j - (θ : ℝ) • g (proxGradIter g ψ θ z₀ j))).Nonempty)
    (hf : ∀ u v, f v ≤ f u + ⟪g u, v - u⟫ + L / 2 * ‖v - u‖ ^ 2)
    (hQStar : ∀ z, ψ z ≠ ⊤ → QStar ≤ compositeObj f ψ z) {K : ℕ} (hK : 1 ≤ K) :
    ∃ j < K,
      ‖proxGradIter g ψ θ z₀ (j + 1) - proxGradIter g ψ θ z₀ j‖ ^ 2 ≤
        (compositeObj f ψ z₀ - QStar) / ((1 / (2 * (θ : ℝ)) - L / 2) * (K : ℝ)) :=
  exists_norm_sub_sq_le_of_forall_mem_resolvent hψ hθ hθL hz₀
    (proxGradIter_succ_mem_of_nonempty hne) hf hQStar hK

/-- $O(\varepsilon^{-2})$ limiting-subgradient stationarity attainment for `proxGradIter g ψ θ z₀`
under `HasLipschitzGrad L f g` when every forward–backward resolvent along the trajectory is
nonempty. -/
theorem exists_mem_innerLimitingSubdiff_proxGradIter {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {L QStar ε : ℝ} {θ : ℝ≥0} {z₀ : H} (hf : HasLipschitzGrad L f g) (hψ : IsProper ψ)
    (hθ : 0 < θ) (hθL : (θ : ℝ) * L < 1) (hz₀ : ψ z₀ ≠ ⊤)
    (hne : ∀ j, (moreauYosidaResolvent ψ θ
      (proxGradIter g ψ θ z₀ j - (θ : ℝ) • g (proxGradIter g ψ θ z₀ j))).Nonempty)
    (hQStar : ∀ z, ψ z ≠ ⊤ → QStar ≤ compositeObj f ψ z)
    (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K)
    (hK_bound : (L + (θ : ℝ)⁻¹) ^ 2 * (compositeObj f ψ z₀ - QStar) ≤
      (1 / (2 * (θ : ℝ)) - L / 2) * ε ^ 2 * (K : ℝ)) :
    ∃ j < K,
      ∃ s ∈ innerLimitingSubdiff (erealCompositeObj f ψ) (proxGradIter g ψ θ z₀ (j + 1)),
        ‖s‖ ≤ ε ∧ compositeObj f ψ (proxGradIter g ψ θ z₀ (j + 1)) ≤ compositeObj f ψ z₀ :=
  exists_mem_innerLimitingSubdiff_of_forall_mem_resolvent hf.hasFDerivAt hf.lipschitz hψ hθ hθL
    hz₀ (proxGradIter_succ_mem_of_nonempty hne) hQStar hε hK hK_bound

/-- Turnkey $O(\varepsilon^{-2})$ limiting-subgradient stationarity attainment for `proxGradIter`
on a proper inner product space (such as any finite-dimensional Euclidean space) whenever `ψ` is
proper, lower semicontinuous, and bounded below by a real constant. -/
theorem exists_mem_innerLimitingSubdiff_proxGradIter_of_bddBelow [ProperSpace H] {f : H → ℝ}
    {g : H → H} {ψ : H → EReal} {L QStar ε : ℝ} {θ : ℝ≥0} {z₀ : H}
    (hf : HasLipschitzGrad L f g) (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hbdd : ∃ c : ℝ, ∀ z, (c : EReal) ≤ ψ z) (hθ : 0 < θ) (hθL : (θ : ℝ) * L < 1)
    (hz₀ : ψ z₀ ≠ ⊤) (hQStar : ∀ z, ψ z ≠ ⊤ → QStar ≤ compositeObj f ψ z)
    (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K)
    (hK_bound : (L + (θ : ℝ)⁻¹) ^ 2 * (compositeObj f ψ z₀ - QStar) ≤
      (1 / (2 * (θ : ℝ)) - L / 2) * ε ^ 2 * (K : ℝ)) :
    ∃ j < K,
      ∃ s ∈ innerLimitingSubdiff (erealCompositeObj f ψ) (proxGradIter g ψ θ z₀ (j + 1)),
        ‖s‖ ≤ ε ∧ compositeObj f ψ (proxGradIter g ψ θ z₀ (j + 1)) ≤ compositeObj f ψ z₀ :=
  exists_mem_innerLimitingSubdiff_proxGradIter hf hψ hθ hθL hz₀
    (fun _ ↦ moreauYosidaResolvent_nonempty_of_bddBelow hlsc hbdd θ _) hQStar hε hK hK_bound

end Complexity

/-! ### Nonconvex capped-quadratic regularizer witness and large-step sharpness counterexample -/

section Witnesses

/-- The capped-quadratic (Blake–Zisserman) nonconvex regularizer
`cappedQuadReg x = (min (x ^ 2) 1 : EReal)` on `ℝ`. -/
def cappedQuadReg (x : ℝ) : EReal := ((min (x ^ 2) 1 : ℝ) : EReal)

/-- Defining formula for `Optimization.cappedQuadReg`. -/
theorem cappedQuadReg_def : cappedQuadReg = fun x : ℝ ↦ ((min (x ^ 2) 1 : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `Optimization.cappedQuadReg`. -/
@[simp, grind =]
theorem cappedQuadReg_apply (x : ℝ) : cappedQuadReg x = ((min (x ^ 2) 1 : ℝ) : EReal) := by rfl

/-- `cappedQuadReg` is proper on `ℝ`. -/
theorem isProper_cappedQuadReg : IsProper cappedQuadReg := isProper_coe _

/-- `cappedQuadReg` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_cappedQuadReg : LowerSemicontinuous cappedQuadReg :=
  (continuous_coe_real_ereal.comp
    ((continuous_pow 2).min continuous_const)).lowerSemicontinuous

/-- `cappedQuadReg` is bounded below by `0` everywhere on `ℝ`. -/
theorem zero_le_cappedQuadReg (x : ℝ) : (0 : EReal) ≤ cappedQuadReg x := by
  rw [cappedQuadReg_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  exact le_min (sq_nonneg x) zero_le_one

/-- The real epigraph `{p : ℝ × ℝ | cappedQuadReg p.1 ≤ (p.2 : EReal)}` is not convex. -/
theorem not_convex_epigraph_cappedQuadReg :
    ¬ Convex ℝ {p : ℝ × ℝ | cappedQuadReg p.1 ≤ (p.2 : EReal)} := by
  intro hconv
  have hp₀ : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | cappedQuadReg p.1 ≤ (p.2 : EReal)} := by
    simp [cappedQuadReg_apply]
  have hp₁ : ((2 : ℝ), (1 : ℝ)) ∈ {p : ℝ × ℝ | cappedQuadReg p.1 ≤ (p.2 : EReal)} := by
    simp only [Set.mem_ofPred_eq, cappedQuadReg_apply, EReal.coe_le_coe_iff]
    norm_num
  have hmid := hconv hp₀ hp₁ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, cappedQuadReg_apply,
    EReal.coe_le_coe_iff] at hmid
  norm_num at hmid

/-- Explicit nonconvex proximal-gradient step from `x = 4` for `f(x) = x ^ 2 / 2` (`g = id`),
`ψ = cappedQuadReg`, and step size `θ = 1 / 2`: the forward point `4 - (1 / 2) * 4 = 2` lies in
the flat saturation region of `cappedQuadReg` and uniquely attains the Moreau–Yosida resolvent. -/
theorem proxGradStep_cappedQuadReg_four :
    proxGradStep (id : ℝ → ℝ) cappedQuadReg (1 / 2 : ℝ≥0) 4 = 2 := by
  have hθ : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hmin2 : min ((2 : ℝ) ^ 2) 1 = 1 := by norm_num
  have hmem : moreauYosidaResolvent cappedQuadReg (1 / 2 : ℝ≥0) 2 = {2} := by
    ext y
    refine ⟨fun hy ↦ ?_, ?_⟩
    · rw [mem_singleton_iff]
      have hle := apply_add_le_apply_add_of_mem_moreauYosidaResolvent hθ hy 2
      rw [dist_self, cappedQuadReg_apply, cappedQuadReg_apply, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff, Real.dist_eq, sq_abs, hcoe, hmin2] at hle
      rcases le_total (y ^ 2) 1 with hy1 | hy1
      · rw [min_eq_left hy1] at hle
        nlinarith [sq_nonneg (y - 1)]
      · rw [min_eq_right hy1] at hle
        have hsq0 : (2 - y) ^ 2 ≤ 0 := by linarith
        have hsub : 2 - y = 0 := sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
        linarith
    · rintro rfl
      rw [mem_moreauYosidaResolvent_iff]
      refine ⟨edist_ne_top _ _, fun z _ ↦ ?_⟩
      rw [coe_edist_sq_div_eq_coe_dist_sq_div hθ, coe_edist_sq_div_eq_coe_dist_sq_div hθ,
        dist_self, cappedQuadReg_apply, cappedQuadReg_apply, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff, Real.dist_eq, sq_abs, hcoe, hmin2]
      rcases le_total (z ^ 2) 1 with hz1 | hz1
      · rw [min_eq_left hz1]
        nlinarith [sq_nonneg (z - 1)]
      · rw [min_eq_right hz1]
        nlinarith [sq_nonneg (2 - z)]
  rw [proxGradStep_def]
  have harg : (4 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) • (id : ℝ → ℝ) 4 = 2 := by
    rw [hcoe, id_eq, smul_eq_mul]
    norm_num
  rw [harg]
  have hp := proximalMap_mem_of_nonempty (hmem ▸ singleton_nonempty (2 : ℝ))
  rwa [hmem, mem_singleton_iff] at hp

/-- Joint non-vacuity witness on `ℝ`: the smooth objective `f(x) = x ^ 2 / 2` paired with the
nonconvex regularizer `cappedQuadReg` satisfies all hypotheses of
`exists_mem_innerLimitingSubdiff_proxGradIter_of_bddBelow` at `θ = 1 / 2` and `z₀ = 4`, takes a
nontrivial initial step `Z 1 = 2 ≠ 4` with strict objective decrease `3 < 9`, and attains
`ε`-stationarity for every `ε > 0`. -/
theorem exists_nonconvex_proxGradIter_witness :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let θ : ℝ≥0 := 1 / 2
    HasLipschitzGrad 1 f id ∧
      IsProper cappedQuadReg ∧
      LowerSemicontinuous cappedQuadReg ∧
      ¬ Convex ℝ {p : ℝ × ℝ | cappedQuadReg p.1 ≤ (p.2 : EReal)} ∧
      proxGradIter id cappedQuadReg θ 4 1 = 2 ∧
      compositeObj f cappedQuadReg (proxGradIter id cappedQuadReg θ 4 1) <
        compositeObj f cappedQuadReg 4 ∧
      ∀ ε > (0 : ℝ), ∃ K ≥ 1, ∃ j < K,
        ∃ s ∈ innerLimitingSubdiff (erealCompositeObj f cappedQuadReg)
            (proxGradIter id cappedQuadReg θ 4 (j + 1)),
          ‖s‖ ≤ ε ∧
            compositeObj f cappedQuadReg (proxGradIter id cappedQuadReg θ 4 (j + 1)) ≤
              compositeObj f cappedQuadReg 4 := by
  have hf_eq : (fun x : ℝ ↦ x ^ 2 / 2) = fun x : ℝ ↦ ‖x‖ ^ 2 / 2 := by
    ext x
    rw [Real.norm_eq_abs, sq_abs]
  have hf : HasLipschitzGrad 1 (fun x : ℝ ↦ x ^ 2 / 2) id := by
    rw [hf_eq]
    exact hasLipschitzGrad_half_norm_sq
  have hstep1 : proxGradIter (id : ℝ → ℝ) cappedQuadReg (1 / 2 : ℝ≥0) 4 1 = 2 := by
    rw [proxGradIter_succ, proxGradIter_zero, proxGradStep_cappedQuadReg_four]
  refine ⟨hf, isProper_cappedQuadReg, lowerSemicontinuous_cappedQuadReg,
    not_convex_epigraph_cappedQuadReg, hstep1, ?_, ?_⟩
  · rw [hstep1, compositeObj_def, compositeObj_def, cappedQuadReg_apply, cappedQuadReg_apply,
      EReal.toReal_coe, EReal.toReal_coe]
    norm_num
  · intro ε hε
    have hθ : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
    have hθL : ((1 / 2 : ℝ≥0) : ℝ) * 1 < 1 := by
      have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      linarith
    have hc_pos : 0 < (1 / (2 * ((1 / 2 : ℝ≥0) : ℝ)) - 1 / 2) * ε ^ 2 := by
      have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      rw [hcoe]
      positivity
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt
      (((1 + ((1 / 2 : ℝ≥0) : ℝ)⁻¹) ^ 2 *
          (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) cappedQuadReg 4 - 0)) /
        ((1 / (2 * ((1 / 2 : ℝ≥0) : ℝ)) - 1 / 2) * ε ^ 2))
    refine ⟨max K₀ 1, le_max_right _ _, ?_⟩
    refine exists_mem_innerLimitingSubdiff_proxGradIter_of_bddBelow (QStar := 0) hf
      isProper_cappedQuadReg lowerSemicontinuous_cappedQuadReg ⟨0, zero_le_cappedQuadReg⟩ hθ hθL
      (EReal.coe_ne_top _) (fun z _ ↦ ?_) hε (le_max_right _ _) ?_
    · rw [compositeObj_def, cappedQuadReg_apply, EReal.toReal_coe]
      exact add_nonneg (div_nonneg (sq_nonneg z) zero_le_two)
        (le_min (sq_nonneg z) zero_le_one)
    · have hK_le : (K₀ : ℝ) ≤ (max K₀ 1 : ℕ) := Nat.cast_le.2 (le_max_left _ _)
      have hdiv_le := (div_lt_iff₀ hc_pos).1 hK₀
      have hbound1 :
          (1 + ((1 / 2 : ℝ≥0) : ℝ)⁻¹) ^ 2 *
              (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) cappedQuadReg 4 - 0) ≤
            (max K₀ 1 : ℕ) * ((1 / (2 * ((1 / 2 : ℝ≥0) : ℝ)) - 1 / 2) * ε ^ 2) :=
        hdiv_le.le.trans (mul_le_mul_of_nonneg_right hK_le hc_pos.le)
      linarith

/-- Sharpness of the step-size bound `(θ : ℝ) * L < 1`: for `f(x) = x ^ 2 / 2` (`L = 1`),
`ψ = 0`, step size `θ = 3` (`θ * L = 3 > 1`), and `z₀ = 1`, the iterates are
`proxGradIter id 0 3 1 j = (-2) ^ j`, the composite objective strictly increases at every step,
step norms satisfy `‖Z (j + 1) - Z j‖ ≥ 3`, and every limiting subgradient at `Z (j + 1)` has
norm at least `2`. -/
theorem proxGradIter_large_step_counterexample :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let Z : ℕ → ℝ := proxGradIter id 0 3 1
    HasLipschitzGrad 1 f id ∧
      ((3 : ℝ≥0) : ℝ) * 1 > 1 ∧
      (∀ j, Z j = (-2 : ℝ) ^ j) ∧
      (∀ j, compositeObj f 0 (Z j) < compositeObj f 0 (Z (j + 1))) ∧
      (∀ j, 3 ≤ ‖Z (j + 1) - Z j‖) ∧
      ∀ j, ∀ s ∈ innerLimitingSubdiff (erealCompositeObj f 0) (Z (j + 1)), 2 ≤ ‖s‖ := by
  intro f Z
  have hf_eq : f = fun x : ℝ ↦ ‖x‖ ^ 2 / 2 := by
    ext x
    change x ^ 2 / 2 = ‖x‖ ^ 2 / 2
    rw [Real.norm_eq_abs, sq_abs]
  have hf : HasLipschitzGrad 1 f id := by
    rw [hf_eq]
    exact hasLipschitzGrad_half_norm_sq
  have hZ : ∀ j, Z j = (-2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp [Z]
    | succ k ih =>
      change proxGradIter id 0 3 1 (k + 1) = (-2 : ℝ) ^ (k + 1)
      rw [proxGradIter_zero_regularizer_succ]
      change Z k - ((3 : ℝ≥0) : ℝ) • id (Z k) = (-2 : ℝ) ^ (k + 1)
      have hcoe : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
      rw [ih, hcoe, id_eq, smul_eq_mul, pow_succ]
      ring
  refine ⟨hf, by norm_num, hZ, ?_, ?_, ?_⟩
  · intro j
    rw [compositeObj_zero_right, compositeObj_zero_right, hZ j, hZ (j + 1)]
    change ((-2 : ℝ) ^ j) ^ 2 / 2 < ((-2 : ℝ) ^ (j + 1)) ^ 2 / 2
    have hpos : (0 : ℝ) < ((-2 : ℝ) ^ j) ^ 2 := by
      have hne : (-2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      exact sq_pos_of_ne_zero hne
    have hpow : ((-2 : ℝ) ^ (j + 1)) ^ 2 = 4 * ((-2 : ℝ) ^ j) ^ 2 := by
      rw [pow_succ]
      ring
    linarith
  · intro j
    rw [hZ (j + 1), hZ j]
    have hsub : (-2 : ℝ) ^ (j + 1) - (-2 : ℝ) ^ j = (-3 : ℝ) * (-2 : ℝ) ^ j := by
      rw [pow_succ]
      ring
    have h2 : (1 : ℝ) ≤ ‖(-2 : ℝ)‖ ^ j := one_le_pow₀ (by norm_num)
    have h3 : ‖(-3 : ℝ)‖ = 3 := by norm_num
    rw [hsub, norm_mul, norm_pow, h3]
    linarith
  · intro j s hs
    have hcont : ContDiff ℝ 1 f := (contDiff_id.pow 2).div_const 2
    have h_obj : erealCompositeObj f 0 = fun z : ℝ ↦ (f z : EReal) := by
      ext z
      exact erealCompositeObj_zero_right f z
    rw [h_obj, mem_innerLimitingSubdiff_iff,
      limitingSubdiff_coe_eq_singleton_of_contDiffAt hcont.contDiffAt, mem_singleton_iff,
      (hf.hasFDerivAt (Z (j + 1))).fderiv] at hs
    have hs_eq : s = Z (j + 1) := by
      have h1 := ContinuousLinearMap.ext_iff.1 hs 1
      simpa [innerSL_apply_apply] using h1
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hnorm2 : ‖(-2 : ℝ)‖ = 2 := by norm_num
    rw [hs_eq, hZ (j + 1), pow_succ, norm_mul, norm_pow, hnorm2]
    linarith

end Witnesses

end Optimization
