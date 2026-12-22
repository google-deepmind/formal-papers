module

public import PaperLib.Optimization.FirstOrder.TikhonovReg
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Optimization.FirstOrder.LipschitzCurve
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Attouch–Cominetti Strong Convergence and Lipschitz Calculus of Tikhonov Curves

Building on `PaperLib.Optimization.FirstOrder.TikhonovReg` and
`PaperLib.Optimization.FirstOrder.LipschitzCurve`, this module establishes the asymptotic
selection and Lipschitz-differential properties of convex Tikhonov regularization curves
`ε ↦ tikhonovCurve g ε` in arbitrary complete real inner product spaces `H` (without
finite-dimensionality or separability assumptions) under standard Lean axioms:

1. **Attouch–Cominetti strong convergence (`InnerProductSpace.tendsto_tikhonovCurve_nhdsGT_zero`,
   `InnerProductSpace.tendsto_tikhonovCurve_div_rpow_atTop`)**: as `ε → 0⁺` (and along power-law
   schedules `ε(t) = a / t ^ p` as `t → ∞`), `tikhonovCurve g ε` converges strongly in `H` to
   `minNormMinimizer g`, proved via Milman–Pettis reflexivity, Šmulian's weak sequential compactness
   on closed balls, weak lower semicontinuity of `g` and `‖·‖`, and expansion of `‖x_ε - x*‖ ^ 2`.
2. **Resolvent Lipschitz stability and almost-everywhere derivative bound**
   (`InnerProductSpace.norm_tikhonovCurve_sub_le`,
   `InnerProductSpace.lipschitzOnWith_tikhonovCurve_div_rpow_Icc`,
   `InnerProductSpace.norm_deriv_tikhonovCurve_div_rpow_le`,
   `InnerProductSpace.ae_differentiableAt_and_norm_deriv_tikhonovCurve_div_rpow_le`): relative
   stability `‖x_{ε₁} - x_{ε₂}‖ ≤ |ε₂ / ε₁ - 1| * ‖x_{ε₂}‖`, local Lipschitzness of
   `t ↦ tikhonovCurve g (a / t ^ p)` on compact intervals `[c, d] ⊂ (0, ∞)` uniformly in `a > 0`,
   and the sharp almost-everywhere derivative bound
   `‖(d/dt) x_{a / t ^ p}‖ ≤ (p / t) * ‖x_{a / t ^ p}‖` via Hilbert-space Rademacher
   differentiability.
3. **Infinite-dimensional `ℓ²(ℕ, ℝ)` benchmark and `argmin = ∅` sharpness witness**: explicit
   shifted-hyperplane quadratic `g(x) = (⟪e₀, x⟫_ℝ - 1) ^ 2` on `lp (fun _ : ℕ ↦ ℝ) 2` with
   infinitely many global minimizers where `tikhonovCurve g ε = (2 / (2 + ε)) • e₀ → e₀ ≠ 0`, paired
   with `g(x) = -x` on `ℝ` where `argmin g = ∅` and `‖tikhonovCurve g ε‖ = 1 / ε → +∞`.

## Main declarations

- `InnerProductSpace.tendsto_tikhonovCurve_nhdsGT_zero`
- `InnerProductSpace.tendsto_tikhonovCurve_div_rpow_atTop`
- `InnerProductSpace.norm_tikhonovCurve_le_of_le`
- `InnerProductSpace.norm_tikhonovCurve_sub_le`
- `InnerProductSpace.lipschitzOnWith_tikhonovCurve_div_rpow_Icc`
- `InnerProductSpace.norm_deriv_tikhonovCurve_div_rpow_le`
- `InnerProductSpace.ae_differentiableAt_and_norm_deriv_tikhonovCurve_div_rpow_le`
- `InnerProductSpace.shiftedHyperplaneSqL2`
- `InnerProductSpace.shiftedHyperplaneSqL2_def`
- `InnerProductSpace.shiftedHyperplaneSqL2_apply`
- `InnerProductSpace.convexTikhonov_empty_argmin_counterexample`

## References

* Szilárd Csaba László, *On the strong convergence of the trajectories of a Tikhonov regularized
  second order dynamical system with asymptotically vanishing damping*, arXiv:2202.08980 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal

namespace InnerProductSpace

/-! ### 1. Attouch–Cominetti Strong Convergence as `ε → 0⁺` -/

section AttouchCominetti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Attouch–Cominetti strong convergence theorem**: for any differentiable convex functional
`g : H → ℝ` on a complete real inner product space `H` with `{x : H | IsMinOn g Set.univ x}`
nonempty, `tikhonovCurve g ε` converges strongly in `H` to
`minNormMinimizer g hg_conv hg_diff.continuous hne` as `ε → 0⁺`. -/
theorem tendsto_tikhonovCurve_nhdsGT_zero {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hne : {x : H | IsMinOn g Set.univ x}.Nonempty) :
    Filter.Tendsto (tikhonovCurve g) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (minNormMinimizer g hg_conv hg_diff.continuous hne)) := by
  set x_star := minNormMinimizer g hg_conv hg_diff.continuous hne
  by_contra hnot
  rw [Metric.tendsto_nhdsWithin_nhds] at hnot
  push Not at hnot
  obtain ⟨η, hη, hbad⟩ := hnot
  choose ε hε_pos hε_lt hη_le using fun n : ℕ ↦ hbad (1 / (n + 1 : ℝ)) (by positivity)
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ (hε_pos n).le) fun n ↦ ?_
    have hlt := hε_lt n
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hlt
    exact hlt.le
  let u : ℕ → H := fun n ↦ tikhonovCurve g (ε n)
  have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ ‖x_star‖ := fun n ↦
    norm_tikhonovCurve_le_minNormMinimizer hg_conv hg_diff hne (hε_pos n)
  have hu_ball : ∀ n : ℕ, u n ∈ closedBall (0 : H) ‖x_star‖ := fun n ↦ by
    rw [mem_closedBall_zero_iff]
    exact hu_norm n
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' closedBall (0 : H) ‖x_star‖)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl isBounded_closedBall
  obtain ⟨z, τ, hτ, hweak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp hu_ball
  have hinner : ∀ w : H, Tendsto (fun k ↦ ⟪w, u (τ k)⟫_ℝ) atTop (𝓝 ⟪w, z⟫_ℝ) := fun w ↦
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ w)
  have hz_le_xstar : g z ≤ g x_star := by
    have hlhs : Tendsto (fun k ↦ g z + ⟪gradient g z, u (τ k)⟫_ℝ - ⟪gradient g z, z⟫_ℝ)
        atTop (𝓝 (g z)) := by
      simpa only [add_sub_cancel_right] using
        ((tendsto_const_nhds (x := g z)).add (hinner (gradient g z))).sub
          (tendsto_const_nhds (x := ⟪gradient g z, z⟫_ℝ))
    have hrhs : Tendsto (fun k ↦ g x_star + ε (τ k) / 2 * ‖x_star‖ ^ 2) atTop (𝓝 (g x_star)) := by
      have h0 : Tendsto (fun k ↦ ε (τ k) / 2 * ‖x_star‖ ^ 2) atTop (𝓝 (0 / 2 * ‖x_star‖ ^ 2)) :=
        (((hε_tendsto.comp hτ.tendsto_atTop).div_const 2).mul_const (‖x_star‖ ^ 2))
      simpa using (tendsto_const_nhds (x := g x_star)).add h0
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ ?_)
    have htan : ⟪gradient g z, u (τ k) - z⟫_ℝ ≤ g (u (τ k)) - g z :=
      hg_conv.inner_gradient_sub_le (hg_diff z) (u (τ k))
    rw [inner_sub_right] at htan
    have hreg : tikhonovReg g (ε (τ k)) (u (τ k)) ≤ tikhonovReg g (ε (τ k)) x_star :=
      isMinOn_tikhonovCurve hg_conv hg_diff (hε_pos (τ k)) trivial
    have hnn : 0 ≤ ε (τ k) / 2 * ‖u (τ k)‖ ^ 2 :=
      mul_nonneg (half_pos (hε_pos (τ k))).le (sq_nonneg _)
    simp only [tikhonovReg_apply] at hreg
    linarith
  have hz_min : IsMinOn g Set.univ z := fun y hy ↦
    hz_le_xstar.trans (isMinOn_minNormMinimizer hg_conv hg_diff.continuous hne hy)
  have hz_norm_sq : ‖z‖ ^ 2 ≤ ‖z‖ * ‖x_star‖ := by
    have hlim_z : Tendsto (fun k ↦ ⟪z, u (τ k)⟫_ℝ) atTop (𝓝 (‖z‖ ^ 2)) := by
      simpa only [real_inner_self_eq_norm_sq] using hinner z
    refine le_of_tendsto hlim_z (Eventually.of_forall fun k ↦ ?_)
    exact (real_inner_le_norm z (u (τ k))).trans
      (mul_le_mul_of_nonneg_left (hu_norm (τ k)) (norm_nonneg z))
  have hz_norm : ‖z‖ ≤ ‖x_star‖ := by
    by_cases hz0 : ‖z‖ = 0
    · rw [hz0]
      exact norm_nonneg x_star
    · have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
      rw [sq] at hz_norm_sq
      exact le_of_mul_le_mul_left hz_norm_sq hz_pos
  have hz_eq : z = x_star :=
    eq_minNormMinimizer_of_isMinOn_of_norm_le hg_conv hg_diff.continuous hne hz_min hz_norm
  have hsq_tendsto : Tendsto (fun k ↦ ‖u (τ k) - x_star‖ ^ 2) atTop (𝓝 0) := by
    have hupper_tendsto :
        Tendsto (fun k ↦ 2 * ‖x_star‖ ^ 2 - 2 * ⟪x_star, u (τ k)⟫_ℝ) atTop (𝓝 0) := by
      have hix : Tendsto (fun k ↦ ⟪x_star, u (τ k)⟫_ℝ) atTop (𝓝 (‖x_star‖ ^ 2)) := by
        simpa only [hz_eq, real_inner_self_eq_norm_sq] using hinner x_star
      have h0 : (2 : ℝ) * ‖x_star‖ ^ 2 - 2 * ‖x_star‖ ^ 2 = 0 := sub_self _
      rw [← h0]
      exact (tendsto_const_nhds (x := (2 : ℝ) * ‖x_star‖ ^ 2)).sub (hix.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto
      (fun k ↦ sq_nonneg _) fun k ↦ ?_
    have hnsq : ‖u (τ k)‖ ^ 2 ≤ ‖x_star‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hu_norm (τ k)) 2
    rw [norm_sub_sq_real, real_inner_comm (u (τ k)) x_star]
    linarith
  have hdist_tendsto : Tendsto (fun k ↦ dist (u (τ k)) x_star) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖u (τ k) - x_star‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _), dist_eq_norm] using hsqrt
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hdist_tendsto.eventually (Iio_mem_nhds hη))
  linarith [hK K le_rfl, hη_le (τ K)]

/-- Power-law schedule specialization of Attouch–Cominetti strong convergence: for `a > 0` and
`p > 0`, `tikhonovCurve g (a / t ^ p)` converges strongly in `H` to
`minNormMinimizer g hg_conv hg_diff.continuous hne` as `t → ∞`. -/
theorem tendsto_tikhonovCurve_div_rpow_atTop {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hne : {x : H | IsMinOn g Set.univ x}.Nonempty)
    {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    Filter.Tendsto (fun t : ℝ ↦ tikhonovCurve g (a / t ^ p)) Filter.atTop
      (nhds (minNormMinimizer g hg_conv hg_diff.continuous hne)) := by
  refine (tendsto_tikhonovCurve_nhdsGT_zero hg_conv hg_diff hne).comp ?_
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hp), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact div_pos ha (Real.rpow_pos_of_pos ht p)

end AttouchCominetti

/-! ### 2. Resolvent Lipschitz Stability and Almost-Everywhere Derivative Bound -/

section ResolventLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Monotonicity of `tikhonovCurve` norms in the regularization parameter: for `0 < ε₂ ≤ ε₁`,
`‖tikhonovCurve g ε₁‖ ≤ ‖tikhonovCurve g ε₂‖`. -/
theorem norm_tikhonovCurve_le_of_le {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε₁₂ : ε₂ ≤ ε₁) :
    ‖tikhonovCurve g ε₁‖ ≤ ‖tikhonovCurve g ε₂‖ := by
  rcases hε₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hε₁ : 0 < ε₁ := hε₂.trans hlt
    have hm1 : tikhonovReg g ε₁ (tikhonovCurve g ε₁) ≤ tikhonovReg g ε₁ (tikhonovCurve g ε₂) :=
      isMinOn_tikhonovCurve hg_conv hg_diff hε₁ trivial
    have hm2 : tikhonovReg g ε₂ (tikhonovCurve g ε₂) ≤ tikhonovReg g ε₂ (tikhonovCurve g ε₁) :=
      isMinOn_tikhonovCurve hg_conv hg_diff hε₂ trivial
    simp only [tikhonovReg_apply] at hm1 hm2
    have hdiff : 0 < (ε₁ - ε₂) / 2 := by linarith
    have hmul : (ε₁ - ε₂) / 2 * ‖tikhonovCurve g ε₁‖ ^ 2 ≤
        (ε₁ - ε₂) / 2 * ‖tikhonovCurve g ε₂‖ ^ 2 := by linarith
    have hsq : ‖tikhonovCurve g ε₁‖ ^ 2 ≤ ‖tikhonovCurve g ε₂‖ ^ 2 :=
      le_of_mul_le_mul_left hmul hdiff
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

/-- Relative Lipschitz stability of `tikhonovCurve` across regularization parameters `ε₁, ε₂ > 0`:
`‖tikhonovCurve g ε₁ - tikhonovCurve g ε₂‖ ≤ |ε₂ / ε₁ - 1| * ‖tikhonovCurve g ε₂‖`. -/
theorem norm_tikhonovCurve_sub_le {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ‖tikhonovCurve g ε₁ - tikhonovCurve g ε₂‖ ≤ |ε₂ / ε₁ - 1| * ‖tikhonovCurve g ε₂‖ := by
  set x₁ := tikhonovCurve g ε₁
  set x₂ := tikhonovCurve g ε₂
  have h1 := gradient_add_smul_tikhonovCurve hg_conv hg_diff hε₁
  have h2 := gradient_add_smul_tikhonovCurve hg_conv hg_diff hε₂
  have hg1 : gradient g x₁ = -(ε₁ • x₁) := eq_neg_of_add_eq_zero_left h1
  have hg2 : gradient g x₂ = -(ε₂ • x₂) := eq_neg_of_add_eq_zero_left h2
  have hmono : 0 ≤ ⟪gradient g x₁ - gradient g x₂, x₁ - x₂⟫_ℝ := by
    have htan₁ := hg_conv.inner_gradient_sub_le (hg_diff x₁) x₂
    have htan₂ := hg_conv.inner_gradient_sub_le (hg_diff x₂) x₁
    have hrev : x₂ - x₁ = -(x₁ - x₂) := by abel
    rw [hrev, inner_neg_right] at htan₁
    rw [inner_sub_left]
    linarith
  have hdiff_grad : gradient g x₁ - gradient g x₂ = (ε₂ - ε₁) • x₂ - ε₁ • (x₁ - x₂) := by
    rw [hg1, hg2, sub_smul, smul_sub]
    abel
  rw [hdiff_grad, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hmono
  have hprod : ε₁ * ‖x₁ - x₂‖ ^ 2 ≤ |ε₂ - ε₁| * (‖x₂‖ * ‖x₁ - x₂‖) := by
    calc ε₁ * ‖x₁ - x₂‖ ^ 2
        ≤ (ε₂ - ε₁) * ⟪x₂, x₁ - x₂⟫_ℝ := by linarith
      _ ≤ |(ε₂ - ε₁) * ⟪x₂, x₁ - x₂⟫_ℝ| := le_abs_self _
      _ = |ε₂ - ε₁| * |⟪x₂, x₁ - x₂⟫_ℝ| := abs_mul _ _
      _ ≤ |ε₂ - ε₁| * (‖x₂‖ * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x₂ (x₁ - x₂)) (abs_nonneg _)
  have habs_div : |ε₂ - ε₁| / ε₁ = |ε₂ / ε₁ - 1| := by
    have h1 : |(ε₂ - ε₁) / ε₁| = |ε₂ - ε₁| / ε₁ := by
      rw [abs_div, abs_of_pos hε₁]
    rw [← h1, sub_div, div_self hε₁.ne']
  by_cases hzero : ‖x₁ - x₂‖ = 0
  · rw [hzero]
    positivity
  · have hpos : 0 < ‖x₁ - x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hdiv : ‖x₁ - x₂‖ ^ 2 ≤ (|ε₂ / ε₁ - 1| * ‖x₂‖) * ‖x₁ - x₂‖ := by
      rw [← habs_div]
      have hdiv' : ‖x₁ - x₂‖ ^ 2 ≤ (|ε₂ - ε₁| * (‖x₂‖ * ‖x₁ - x₂‖)) / ε₁ :=
        (le_div_iff₀ hε₁).mpr (by linarith)
      exact hdiv'.trans_eq (by ring)
    rw [sq] at hdiv
    exact le_of_mul_le_mul_right hdiv hpos

/-- On every compact subinterval `[c, d]` with `0 < c`, the power-law Tikhonov trajectory
`t ↦ tikhonovCurve g (a / t ^ p)` is Lipschitz with constant depending only on `‖x*‖`, `c`, `d`,
and `p` (uniformly over all `a > 0`). -/
theorem lipschitzOnWith_tikhonovCurve_div_rpow_Icc {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hne : {x : H | IsMinOn g Set.univ x}.Nonempty)
    {a p c : ℝ} (ha : 0 < a) (hp : 0 < p) (hc : 0 < c) (d : ℝ) :
    LipschitzOnWith
      ((‖minNormMinimizer g hg_conv hg_diff.continuous hne‖ / c ^ p) *
        (p * max (c ^ (p - 1)) (d ^ (p - 1)))).toNNReal
      (fun t : ℝ ↦ tikhonovCurve g (a / t ^ p)) (Set.Icc c d) := by
  set x_star := minNormMinimizer g hg_conv hg_diff.continuous hne
  set M := p * max (c ^ (p - 1)) (d ^ (p - 1))
  set L := (‖x_star‖ / c ^ p) * M
  have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  have hM_nn : 0 ≤ M :=
    mul_nonneg hp.le ((Real.rpow_nonneg hc.le (p - 1)).trans (le_max_left _ _))
  have hL_nn : 0 ≤ L := mul_nonneg (div_nonneg (norm_nonneg _) hcp_pos.le) hM_nn
  have hrpow_lip : ∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d, |s ^ p - t ^ p| ≤ M * |s - t| := by
    intro s hs t ht
    have hderiv_le : ∀ u ∈ Set.Icc c d, ‖deriv (fun r : ℝ ↦ r ^ p) u‖ ≤ M := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hc hu.1
      have hd : HasDerivAt (fun r : ℝ ↦ r ^ p) (p * u ^ (p - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
      rw [hd.deriv, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hp.le (Real.rpow_nonneg hu_pos.le _))]
      refine mul_le_mul_of_nonneg_left ?_ hp.le
      rcases le_or_gt 0 (p - 1) with hp1 | hp1
      · exact (Real.rpow_le_rpow hu_pos.le hu.2 hp1).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hc hu.1 hp1.le).trans (le_max_left _ _)
    have hdiff_on : ∀ u ∈ Set.Icc c d, DifferentiableAt ℝ (fun r : ℝ ↦ r ^ p) u := fun u hu ↦
      (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hc hu.1).ne')).differentiableAt
    simpa only [Real.norm_eq_abs] using
      (convex_Icc c d).norm_image_sub_le_of_norm_deriv_le hdiff_on hderiv_le ht hs
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [Real.coe_toNNReal L hL_nn, dist_eq_norm, Real.dist_eq]
  have hs_pos : 0 < s := lt_of_lt_of_le hc hs.1
  have ht_pos : 0 < t := lt_of_lt_of_le hc ht.1
  have hsp_pos : 0 < s ^ p := Real.rpow_pos_of_pos hs_pos p
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
  have hεs : 0 < a / s ^ p := div_pos ha hsp_pos
  have hεt : 0 < a / t ^ p := div_pos ha htp_pos
  have hsub := norm_tikhonovCurve_sub_le hg_conv hg_diff hεs hεt
  have hxt_le : ‖tikhonovCurve g (a / t ^ p)‖ ≤ ‖x_star‖ :=
    norm_tikhonovCurve_le_minNormMinimizer hg_conv hg_diff hne hεt
  have hratio : (a / t ^ p) / (a / s ^ p) - 1 = (s ^ p - t ^ p) / t ^ p := by
    have ha_ne : a ≠ 0 := ha.ne'
    have hsp_ne : s ^ p ≠ 0 := hsp_pos.ne'
    have htp_ne : t ^ p ≠ 0 := htp_pos.ne'
    field_simp
  have htp_ge : c ^ p ≤ t ^ p := Real.rpow_le_rpow hc.le ht.1 hp.le
  calc ‖tikhonovCurve g (a / s ^ p) - tikhonovCurve g (a / t ^ p)‖
      ≤ |(a / t ^ p) / (a / s ^ p) - 1| * ‖tikhonovCurve g (a / t ^ p)‖ := hsub
    _ = (|s ^ p - t ^ p| / t ^ p) * ‖tikhonovCurve g (a / t ^ p)‖ := by
        rw [hratio, abs_div, abs_of_pos htp_pos]
    _ ≤ (|s ^ p - t ^ p| / c ^ p) * ‖x_star‖ := by
        refine mul_le_mul ?_ hxt_le (norm_nonneg _) (div_nonneg (abs_nonneg _) hcp_pos.le)
        exact div_le_div_of_nonneg_left (abs_nonneg _) hcp_pos htp_ge
    _ = (‖x_star‖ / c ^ p) * |s ^ p - t ^ p| := by ring
    _ ≤ (‖x_star‖ / c ^ p) * (M * |s - t|) :=
        mul_le_mul_of_nonneg_left (hrpow_lip s hs t ht) (div_nonneg (norm_nonneg _) hcp_pos.le)
    _ = L * |s - t| := by ring

/-- Pointwise derivative norm bound along `ε(t) = a / t ^ p`: at any `t > 0` where
`s ↦ tikhonovCurve g (a / s ^ p)` is differentiable, its derivative has norm at most
`(p / t) * ‖tikhonovCurve g (a / t ^ p)‖`. -/
theorem norm_deriv_tikhonovCurve_div_rpow_le {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    {a p t : ℝ} (ha : 0 < a) (hp : 0 < p) (ht : 0 < t)
    (hd : DifferentiableAt ℝ (fun s ↦ tikhonovCurve g (a / s ^ p)) t) :
    ‖deriv (fun s ↦ tikhonovCurve g (a / s ^ p)) t‖ ≤
      p / t * ‖tikhonovCurve g (a / t ^ p)‖ := by
  let φ : ℝ → ℝ := fun s ↦ s ^ p / t ^ p
  have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have hφ_deriv : HasDerivAt φ (p / t) t := by
    have hd_rpow : HasDerivAt φ (p * t ^ (p - 1) / t ^ p) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).div_const (t ^ p)
    have hval : p * t ^ (p - 1) / t ^ p = p / t := by
      rw [Real.rpow_sub ht p 1, Real.rpow_one]
      have htp_ne : t ^ p ≠ 0 := htp_pos.ne'
      have ht_ne : t ≠ 0 := ht.ne'
      field_simp
    rwa [hval] at hd_rpow
  have hbound : ∀ s : ℝ, 0 < s →
      ‖tikhonovCurve g (a / s ^ p) - tikhonovCurve g (a / t ^ p)‖ ≤
        |φ s - φ t| * ‖tikhonovCurve g (a / t ^ p)‖ := by
    intro s hs
    have hsp_pos : 0 < s ^ p := Real.rpow_pos_of_pos hs p
    have hsub := norm_tikhonovCurve_sub_le hg_conv hg_diff (div_pos ha hsp_pos) (div_pos ha htp_pos)
    have hratio : (a / t ^ p) / (a / s ^ p) - 1 = φ s - φ t := by
      dsimp only [φ]
      have ha_ne : a ≠ 0 := ha.ne'
      have hsp_ne : s ^ p ≠ 0 := hsp_pos.ne'
      have htp_ne : t ^ p ≠ 0 := htp_pos.ne'
      field_simp
    rwa [hratio] at hsub
  have hmain := norm_deriv_le_of_norm_sub_le_abs_sub_mul ht hd hφ_deriv (norm_nonneg _) hbound
  rwa [abs_of_pos (div_pos hp ht)] at hmain

/-- **Almost-everywhere differentiability and sharp derivative bound along `ε(t) = a / t ^ p`**:
for any differentiable convex functional `g : H → ℝ` on a complete real inner product space `H`
with `{x : H | IsMinOn g Set.univ x}` nonempty, and any `a > 0`, `p > 0`, the curve
`t ↦ tikhonovCurve g (a / t ^ p)` is differentiable at almost every `t > 0` with
`‖deriv (fun s ↦ tikhonovCurve g (a / s ^ p)) t‖ ≤ (p / t) * ‖tikhonovCurve g (a / t ^ p)‖`. -/
theorem ae_differentiableAt_and_norm_deriv_tikhonovCurve_div_rpow_le {g : H → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g)
    (hne : {x : H | IsMinOn g Set.univ x}.Nonempty)
    {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    ∀ᵐ t ∂MeasureTheory.volume, 0 < t →
      DifferentiableAt ℝ (fun s ↦ tikhonovCurve g (a / s ^ p)) t ∧
        ‖deriv (fun s ↦ tikhonovCurve g (a / s ^ p)) t‖ ≤
          p / t * ‖tikhonovCurve g (a / t ^ p)‖ := by
  have hae : ∀ᵐ t ∂MeasureTheory.volume, 0 < t →
      DifferentiableAt ℝ (fun s ↦ tikhonovCurve g (a / s ^ p)) t :=
    ae_differentiableAt_of_locally_lipschitzOn_Ioi fun c d hc _ ↦
      ⟨_, lipschitzOnWith_tikhonovCurve_div_rpow_Icc hg_conv hg_diff hne ha hp hc d⟩
  filter_upwards [hae] with t ht hpos
  exact ⟨ht hpos, norm_deriv_tikhonovCurve_div_rpow_le hg_conv hg_diff ha hp hpos (ht hpos)⟩

end ResolventLipschitz

/-! ### 3. Concrete Infinite-Dimensional Benchmark and Sharpness Witnesses -/

section Witnesses

/-- Shifted-hyperplane quadratic `g(x) := (⟪e₀, x⟫_ℝ - 1) ^ 2` on the infinite-dimensional Hilbert
space `lp (fun _ : ℕ ↦ ℝ) 2`, where `e₀ := lp.single 2 0 1`. Its global minimizer set is the
infinite-dimensional affine hyperplane `{x | ⟪e₀, x⟫_ℝ = 1}`. -/
noncomputable def shiftedHyperplaneSqL2 (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  (⟪(lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2), x⟫_ℝ - 1) ^ 2

/-- Function-level defining formula for `InnerProductSpace.shiftedHyperplaneSqL2`. -/
theorem shiftedHyperplaneSqL2_def :
    shiftedHyperplaneSqL2 =
      fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        (⟪(lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2), x⟫_ℝ - 1) ^ 2 := by
  rfl

@[simp, grind =]
theorem shiftedHyperplaneSqL2_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    shiftedHyperplaneSqL2 x =
      (⟪(lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2), x⟫_ℝ - 1) ^ 2 := by
  rfl

private lemma convexOn_shiftedHyperplaneSqL2 :
    ConvexOn ℝ Set.univ shiftedHyperplaneSqL2 := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
  let A : lp (fun _ : ℕ ↦ ℝ) 2 →ᵃ[ℝ] ℝ :=
    (innerSL ℝ e₀).toLinearMap.toAffineMap - AffineMap.const ℝ _ (1 : ℝ)
  have hsq : ConvexOn ℝ Set.univ (fun r : ℝ ↦ r ^ 2) := Even.convexOn_pow ⟨1, rfl⟩
  exact (hsq.comp_affineMap A).congr fun x _ ↦ rfl

private lemma hasGradientAt_shiftedHyperplaneSqL2 (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
    HasGradientAt shiftedHyperplaneSqL2 ((2 * (⟪e₀, x⟫_ℝ - 1)) • e₀) x := by
  intro e₀
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ⟪e₀, y⟫_ℝ - 1) (innerSL ℝ e₀) x :=
    (innerSL ℝ e₀).hasFDerivAt.sub_const 1
  have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * (⟪e₀, x⟫_ℝ - 1)) (⟪e₀, x⟫_ℝ - 1) := by
    simpa using hasDerivAt_pow 2 (⟪e₀, x⟫_ℝ - 1)
  have hcomp := hsq.comp_hasFDerivAt x hf
  rw [map_smul]
  exact hcomp

/- Non-vacuity benchmark on infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2`:
`shiftedHyperplaneSqL2` is convex and differentiable, has infinitely many global minimizers, has
strictly nonzero minimum-norm minimizer `e₀ = lp.single 2 0 1`, and satisfies
`tikhonovCurve shiftedHyperplaneSqL2 ε = (2 / (2 + ε)) • e₀ → e₀` strongly as `ε → 0⁺`. -/
example :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
    ∃ (hg_conv : ConvexOn ℝ Set.univ shiftedHyperplaneSqL2)
      (hg_diff : Differentiable ℝ shiftedHyperplaneSqL2)
      (hne : {x : lp (fun _ : ℕ ↦ ℝ) 2 | IsMinOn shiftedHyperplaneSqL2 Set.univ x}.Nonempty),
      e₀ ≠ 0 ∧
      {x : lp (fun _ : ℕ ↦ ℝ) 2 | IsMinOn shiftedHyperplaneSqL2 Set.univ x}.Infinite ∧
      minNormMinimizer shiftedHyperplaneSqL2 hg_conv hg_diff.continuous hne = e₀ ∧
      (∀ ε : ℝ, 0 < ε →
        tikhonovCurve shiftedHyperplaneSqL2 ε = (2 / (2 + ε)) • e₀) ∧
      Filter.Tendsto (tikhonovCurve shiftedHyperplaneSqL2) (nhdsWithin 0 (Set.Ioi 0))
        (nhds e₀) := by
  intro e₀
  have hg_conv : ConvexOn ℝ Set.univ shiftedHyperplaneSqL2 := convexOn_shiftedHyperplaneSqL2
  have hg_diff : Differentiable ℝ shiftedHyperplaneSqL2 :=
    fun x ↦ (hasGradientAt_shiftedHyperplaneSqL2 x).differentiableAt
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he₀_norm
    norm_num at he₀_norm
  have he₀_val : shiftedHyperplaneSqL2 e₀ = 0 := by
    change (⟪e₀, e₀⟫_ℝ - 1) ^ 2 = 0
    rw [he₀_inner]
    norm_num
  have he₀_min : IsMinOn shiftedHyperplaneSqL2 Set.univ e₀ := fun y _ ↦ by
    change shiftedHyperplaneSqL2 e₀ ≤ shiftedHyperplaneSqL2 y
    rw [he₀_val, shiftedHyperplaneSqL2_apply]
    exact sq_nonneg _
  have hne : {x : lp (fun _ : ℕ ↦ ℝ) 2 | IsMinOn shiftedHyperplaneSqL2 Set.univ x}.Nonempty :=
    ⟨e₀, he₀_min⟩
  have hinf : {x : lp (fun _ : ℕ ↦ ℝ) 2 | IsMinOn shiftedHyperplaneSqL2 Set.univ x}.Infinite := by
    let f : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ e₀ + lp.single 2 (n + 1) (1 : ℝ)
    have hf_inj : Function.Injective f := by
      intro m n hmn
      have hsub : (lp.single 2 (m + 1) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) =
          lp.single 2 (n + 1) (1 : ℝ) := add_left_cancel hmn
      by_contra hne_mn
      have hne_succ : m + 1 ≠ n + 1 := fun h ↦ hne_mn (Nat.succ.inj h)
      have hinn : ⟪(lp.single 2 (m + 1) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
          (lp.single 2 (m + 1) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ =
          ⟪(lp.single 2 (m + 1) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
          (lp.single 2 (n + 1) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ := by
        rw [hsub]
      rw [real_inner_self_eq_norm_sq, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one,
        one_pow, lp.inner_single_left,
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 (n + 1) (1 : ℝ) hne_succ,
        inner_zero_right] at hinn
      norm_num at hinn
    have hf_mem : ∀ n : ℕ,
        f n ∈ {x : lp (fun _ : ℕ ↦ ℝ) 2 | IsMinOn shiftedHyperplaneSqL2 Set.univ x} := by
      intro n y _
      change shiftedHyperplaneSqL2 (f n) ≤ shiftedHyperplaneSqL2 y
      have horth : ⟪e₀, (lp.single 2 (n + 1) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ = 0 := by
        change ⟪(lp.single 2 (0 : ℕ) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2),
          (lp.single 2 (n + 1) (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ = 0
        rw [lp.inner_single_left,
          lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 (n + 1) (1 : ℝ) (Nat.succ_ne_zero n).symm,
          inner_zero_right]
      have hval : shiftedHyperplaneSqL2 (f n) = 0 := by
        change (⟪e₀, e₀ + lp.single 2 (n + 1) (1 : ℝ)⟫_ℝ - 1) ^ 2 = 0
        rw [inner_add_right, he₀_inner, horth]
        norm_num
      rw [hval, shiftedHyperplaneSqL2_apply]
      exact sq_nonneg _
    exact Set.infinite_of_injective_forall_mem hf_inj hf_mem
  have hmin_eq : minNormMinimizer shiftedHyperplaneSqL2 hg_conv hg_diff.continuous hne = e₀ := by
    symm
    rw [eq_minNormMinimizer_iff hg_conv hg_diff.continuous hne]
    refine ⟨he₀_min, fun z hz ↦ ?_⟩
    have hgz : shiftedHyperplaneSqL2 z ≤ 0 := by
      have hle : shiftedHyperplaneSqL2 z ≤ shiftedHyperplaneSqL2 e₀ := hz (Set.mem_univ e₀)
      rwa [he₀_val] at hle
    have hsq0 : (⟪e₀, z⟫_ℝ - 1) ^ 2 = 0 := le_antisymm hgz (sq_nonneg _)
    have hiz : ⟪e₀, z⟫_ℝ = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hcs := real_inner_le_norm e₀ z
    rw [hiz, he₀_norm, one_mul] at hcs
    rwa [he₀_norm]
  have hcurve_eq : ∀ ε : ℝ, 0 < ε →
      tikhonovCurve shiftedHyperplaneSqL2 ε = (2 / (2 + ε)) • e₀ := by
    intro ε hε
    symm
    rw [eq_tikhonovCurve_iff_gradient_eq hg_conv hg_diff hε]
    rw [(hasGradientAt_shiftedHyperplaneSqL2 ((2 / (2 + ε)) • e₀)).gradient]
    rw [inner_smul_right, he₀_inner, mul_one, smul_smul, ← add_smul]
    have hcoef : 2 * (2 / (2 + ε) - 1) + ε * (2 / (2 + ε)) = 0 := by
      have hpos : (2 + ε : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [hcoef, zero_smul]
  have htendsto : Filter.Tendsto (tikhonovCurve shiftedHyperplaneSqL2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds e₀) := by
    simpa only [hmin_eq] using tendsto_tikhonovCurve_nhdsGT_zero hg_conv hg_diff hne
  exact ⟨hg_conv, hg_diff, hne, he₀_ne, hinf, hmin_eq, hcurve_eq, htendsto⟩

/-- Sharpness of `{x | IsMinOn g Set.univ x}.Nonempty` in `tendsto_tikhonovCurve_nhdsGT_zero`:
for `g(x) = -x` on `ℝ`, `g` is convex and differentiable, `{x | IsMinOn g Set.univ x} = ∅`, and
`‖tikhonovCurve g ε‖ = 1 / ε → +∞` as `ε → 0⁺`, so `tikhonovCurve g` admits no finite limit as
`ε → 0⁺`. -/
theorem convexTikhonov_empty_argmin_counterexample :
    let g : ℝ → ℝ := fun x ↦ -x
    ConvexOn ℝ Set.univ g ∧
      Differentiable ℝ g ∧
      {x : ℝ | IsMinOn g Set.univ x} = ∅ ∧
      (∀ ε : ℝ, 0 < ε → ‖tikhonovCurve g ε‖ = 1 / ε) ∧
      Filter.Tendsto (fun ε : ℝ ↦ ‖tikhonovCurve g ε‖) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      ¬ ∃ x_star : ℝ,
        Filter.Tendsto (tikhonovCurve g) (nhdsWithin 0 (Set.Ioi 0)) (nhds x_star) := by
  intro g
  have hg_conv : ConvexOn ℝ Set.univ g := (-LinearMap.id).convexOn convex_univ
  have hg_diff : Differentiable ℝ g := differentiable_id.neg
  have hempty : {x : ℝ | IsMinOn g Set.univ x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hmin
    have hle : g x ≤ g (x + 1) := hmin trivial
    dsimp [g] at hle
    linarith
  have hnorm : ∀ ε : ℝ, 0 < ε → ‖tikhonovCurve g ε‖ = 1 / ε := fun ε hε ↦ by
    rw [tikhonovCurve_neg_id_real hε, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hε)]
  have htop : Filter.Tendsto (fun ε : ℝ ↦ ‖tikhonovCurve g ε‖)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    refine tendsto_inv_nhdsGT_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hnorm ε hε, one_div]
  have hnolim : ¬ ∃ x_star : ℝ,
      Filter.Tendsto (tikhonovCurve g) (nhdsWithin 0 (Set.Ioi 0)) (nhds x_star) := by
    rintro ⟨x_star, hx⟩
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
    exact not_tendsto_nhds_of_tendsto_atTop htop ‖x_star‖ hx.norm
  exact ⟨hg_conv, hg_diff, hempty, hnorm, htop, hnolim⟩

end Witnesses

end InnerProductSpace
