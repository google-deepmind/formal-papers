/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Zoutendijk's Theorem for Wolfe Line-Search Methods

Coordinate-free Hilbert-space theory of directional-ray Wolfe conditions, sublevel-set and
Lipschitz-gradient geometry, and Zoutendijk's global convergence condition for weak and strong
Wolfe line-search methods:

1. **Directional-ray Wolfe bridges**:
   chain-rule derivative along a line `t ↦ f (x + t • d)` in terms of the Hilbert-space gradient
   `∇ f` (`Optimization.hasDerivAt_line_eq_inner_gradient`), and exact inner-product
   characterizations of `Optimization.SatisfiesWeakWolfe` and `Optimization.SatisfiesStrongWolfe`
   along directional rays (`Optimization.satisfiesWeakWolfe_line_iff`,
   `Optimization.satisfiesStrongWolfe_line_iff`).
2. **Sublevel-set and Lipschitz-gradient geometry**:
   initial sublevel set `Optimization.sublevelSet` (`_def`, `@[simp, grind =] mem_sublevelSet_iff`,
   `self_mem_sublevelSet`), Armijo descent antitonicity and sublevel invariance
   (`Optimization.antitone_of_armijo_descent`), uniform gradient bound on a bounded sublevel set
   (`Optimization.norm_gradient_le_of_lipschitzOn_sublevel`), the convex-domain descent lemma and
   two-sided quadratic Taylor sandwich (`Optimization.abs_sub_sub_inner_le_of_lipschitzOn`,
   `Optimization.sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn`), and lower-boundedness of `f`
   on bounded sublevel sets via convex Lipschitz gradients on arbitrary real Hilbert spaces
   (`Optimization.bddBelow_sublevelSet_of_isBounded_of_convex_lipschitzGrad`) or via compactness
   in finite-dimensional spaces (`Optimization.isCompact_sublevelSet_of_isBounded_of_continuous`,
   `Optimization.bddBelow_sublevelSet_of_isBounded_of_continuous`,
   `Optimization.bddBelow_sublevelSet_of_isBounded_of_continuousOn_closure`).
3. **Zoutendijk's theorem**:
   single-step objective decrease bound (`Optimization.zoutendijk_step_le`), telescoping partial-sum
   bound (`Optimization.sum_zoutendijk_le`), global summability and vanishing limit of the squared
   directional cosine numerator `⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2` under weak Wolfe
   (`Optimization.summable_sq_div_norm_sq_of_weakWolfe`,
   `Optimization.tendsto_sq_div_norm_sq_zero_of_weakWolfe`), strong Wolfe on a sublevel-containing
   domain (`Optimization.summable_sq_div_norm_sq_of_strongWolfe`,
   `Optimization.tendsto_sq_div_norm_sq_zero_of_strongWolfe`), and finite-dimensional continuous
   bounded-sublevel objectives (`Optimization.summable_sq_div_norm_sq_of_strongWolfe_continuous`,
   `Optimization.tendsto_sq_div_norm_sq_zero_of_strongWolfe_continuous`).
4. **Non-vacuity and sharpness witnesses**:
   a concrete `EuclideanSpace ℝ (Fin 2)` quadratic witness satisfying all hypotheses of the
   finite-dimensional strong-Wolfe Zoutendijk theorem (`Optimization.zoutendijk_half_sq_witness`),
   a bounded-sublevel locally constant `C^∞` counterexample with an open Lipschitz-gradient
   neighborhood whose sublevel image is unbounded below
   (`Optimization.exists_isBounded_open_lipschitzGrad_not_bddBelow`), the linear objective
   `f x = -x` showing failure when `σ ≥ 1` and `f` is unbounded below
   (`Optimization.not_summable_zoutendijk_neg_id`), and a smooth unbounded-below `ℝ²` strong-Wolfe
   zigzag witness with strict `0 < δ < σ < 1`
   (`Optimization.not_summable_zoutendijk_unbounded_strongWolfe`).

## Main declarations

- **Directional-ray Wolfe bridges**:
  `Optimization.hasDerivAt_line_eq_inner_gradient`, `Optimization.satisfiesWeakWolfe_line_iff`,
  `Optimization.satisfiesStrongWolfe_line_iff`.
- **Sublevel-set and Lipschitz-gradient geometry**:
  `Optimization.sublevelSet`, `Optimization.sublevelSet_def`, `Optimization.mem_sublevelSet_iff`,
  `Optimization.self_mem_sublevelSet`, `Optimization.antitone_of_armijo_descent`,
  `Optimization.norm_gradient_le_of_lipschitzOn_sublevel`,
  `Optimization.abs_sub_sub_inner_le_of_lipschitzOn`,
  `Optimization.sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn`,
  `Optimization.bddBelow_sublevelSet_of_isBounded_of_convex_lipschitzGrad`,
  `Optimization.isCompact_sublevelSet_of_isBounded_of_continuous`,
  `Optimization.bddBelow_sublevelSet_of_isBounded_of_continuous`,
  `Optimization.bddBelow_sublevelSet_of_isBounded_of_continuousOn_closure`.
- **Zoutendijk's theorem**:
  `Optimization.zoutendijk_step_le`, `Optimization.sum_zoutendijk_le`,
  `Optimization.summable_sq_div_norm_sq_of_weakWolfe`,
  `Optimization.tendsto_sq_div_norm_sq_zero_of_weakWolfe`,
  `Optimization.summable_sq_div_norm_sq_of_strongWolfe`,
  `Optimization.tendsto_sq_div_norm_sq_zero_of_strongWolfe`,
  `Optimization.summable_sq_div_norm_sq_of_strongWolfe_continuous`,
  `Optimization.tendsto_sq_div_norm_sq_zero_of_strongWolfe_continuous`.
- **Non-vacuity and sharpness witnesses**:
  `Optimization.zoutendijk_half_sq_witness`,
  `Optimization.exists_isBounded_open_lipschitzGrad_not_bddBelow`,
  `Optimization.not_summable_zoutendijk_neg_id`,
  `Optimization.not_summable_zoutendijk_unbounded_strongWolfe`.

## References

* D. R. Sahu, Shikher Sharma, Pankaj Gautam, Simeon Reich, *A Modified Dai-Liao Spectral
  Conjugate Gradient Method with an Application to Signal Processing*, arXiv:2501.15300 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Optimization

section DirectionalRayWolfe

/-! ### 1. Directional-ray Wolfe bridges -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Directional derivative along a line `u ↦ f (x + u • d)` in a real Hilbert space equals the
inner product `⟪∇ f (x + t • d), d⟫_ℝ` whenever `f` is Fréchet differentiable at `x + t • d`. -/
theorem hasDerivAt_line_eq_inner_gradient {f : E → ℝ} {x d : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • d)) :
    HasDerivAt (fun u : ℝ ↦ f (x + u • d)) ⟪∇ f (x + t • d), d⟫_ℝ t := by
  have hline : HasDerivAt (fun u : ℝ ↦ x + u • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have hcomp := hf.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  simpa [Function.comp_def] using hcomp

/-- Inner-product characterization of `SatisfiesWeakWolfe` along a directional ray
`t ↦ f (x + t • d)` at points of Fréchet differentiability `x` and `x + α • d`. -/
theorem satisfiesWeakWolfe_line_iff {f : E → ℝ} {x d : E} {δ σ α : ℝ}
    (hfx : DifferentiableAt ℝ f x) (hfα : DifferentiableAt ℝ f (x + α • d)) :
    SatisfiesWeakWolfe (fun t : ℝ ↦ f (x + t • d)) δ σ α ↔
      0 < α ∧ f (x + α • d) ≤ f x + δ * α * ⟪∇ f x, d⟫_ℝ ∧
        σ * ⟪∇ f x, d⟫_ℝ ≤ ⟪∇ f (x + α • d), d⟫_ℝ := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪∇ f x, d⟫_ℝ 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_line_eq_inner_gradient (x := x) (d := d) (t := 0) (by simpa using hfx)
  have hdα : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪∇ f (x + α • d), d⟫_ℝ α :=
    hasDerivAt_line_eq_inner_gradient hfα
  simpa only [zero_smul, add_zero] using satisfiesWeakWolfe_iff_of_hasDerivAt hd0 hdα

/-- Inner-product characterization of `SatisfiesStrongWolfe` along a directional ray
`t ↦ f (x + t • d)` at points of Fréchet differentiability `x` and `x + α • d` when
`⟪∇ f x, d⟫_ℝ ≤ 0`. -/
theorem satisfiesStrongWolfe_line_iff {f : E → ℝ} {x d : E} {δ σ α : ℝ}
    (hfx : DifferentiableAt ℝ f x) (hfα : DifferentiableAt ℝ f (x + α • d))
    (hdesc : ⟪∇ f x, d⟫_ℝ ≤ 0) :
    SatisfiesStrongWolfe (fun t : ℝ ↦ f (x + t • d)) δ σ α ↔
      0 < α ∧ f (x + α • d) ≤ f x + δ * α * ⟪∇ f x, d⟫_ℝ ∧
        |⟪∇ f (x + α • d), d⟫_ℝ| ≤ -σ * ⟪∇ f x, d⟫_ℝ := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪∇ f x, d⟫_ℝ 0 := by
    simpa only [zero_smul, add_zero] using
      hasDerivAt_line_eq_inner_gradient (x := x) (d := d) (t := 0) (by simpa using hfx)
  have hdα : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪∇ f (x + α • d), d⟫_ℝ α :=
    hasDerivAt_line_eq_inner_gradient hfα
  rw [satisfiesStrongWolfe_iff_of_hasDerivAt hd0 hdα, zero_smul, add_zero, abs_of_nonpos hdesc,
    mul_neg, neg_mul]

end DirectionalRayWolfe

section SublevelGeometry

/-! ### 2. Sublevel-set and Lipschitz-gradient geometry -/

section SublevelDef

variable {E : Type*}

/-- The initial sublevel set `{x : E | f x ≤ f x₀}` of an objective `f : E → ℝ` at `x₀`. -/
def sublevelSet (f : E → ℝ) (x₀ : E) : Set E :=
  {x : E | f x ≤ f x₀}

/-- Definitional unfolding of `Optimization.sublevelSet`. -/
theorem sublevelSet_def (f : E → ℝ) (x₀ : E) :
    sublevelSet f x₀ = {x : E | f x ≤ f x₀} := rfl

@[simp, grind =]
theorem mem_sublevelSet_iff (f : E → ℝ) (x₀ x : E) :
    x ∈ sublevelSet f x₀ ↔ f x ≤ f x₀ := Iff.rfl

/-- Every anchor point `x₀` belongs to its own sublevel set `sublevelSet f x₀`. -/
theorem self_mem_sublevelSet (f : E → ℝ) (x₀ : E) : x₀ ∈ sublevelSet f x₀ :=
  le_rfl (a := f x₀)

end SublevelDef

section HilbertSublevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Armijo sufficient decrease along nonpositive-slope directions produces a nonincreasing
objective sequence whose iterates all stay inside the initial sublevel set
`sublevelSet f (x 0)`. -/
theorem antitone_of_armijo_descent {f : E → ℝ} {x d : ℕ → E} {α : ℕ → ℝ} {δ : ℝ}
    (hstep : ∀ n, x (n + 1) = x n + α n • d n)
    (hα : ∀ n, 0 < α n) (hδ : 0 ≤ δ)
    (hdesc : ∀ n, ⟪∇ f (x n), d n⟫_ℝ ≤ 0)
    (harm : ∀ n, f (x n + α n • d n) ≤ f (x n) + δ * α n * ⟪∇ f (x n), d n⟫_ℝ) :
    Antitone (fun n ↦ f (x n)) ∧ ∀ n, x n ∈ sublevelSet f (x 0) := by
  have hanti : Antitone (fun n ↦ f (x n)) := antitone_nat_of_succ_le fun n ↦ by
    have hprod : δ * α n * ⟪∇ f (x n), d n⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ (hα n).le) (hdesc n)
    rw [hstep n]
    linarith [harm n]
  exact ⟨hanti, fun n ↦ hanti (Nat.zero_le n)⟩

/-- Uniform gradient norm bound on a bounded sublevel set `sublevelSet f x₀ ⊆ Ω` under an
`L`-Lipschitz gradient condition on `Ω`: every `x ∈ sublevelSet f x₀` satisfies
`‖∇ f x‖ ≤ 2 * M * L + ‖∇ f x₀‖`. -/
theorem norm_gradient_le_of_lipschitzOn_sublevel {f : E → ℝ} {x₀ : E} {Ω : Set E} {M L : ℝ}
    (hL : 0 ≤ L) (hbdd : ∀ x ∈ sublevelSet f x₀, ‖x‖ ≤ M)
    (hsub : sublevelSet f x₀ ⊆ Ω)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) :
    ∀ x ∈ sublevelSet f x₀, ‖∇ f x‖ ≤ 2 * M * L + ‖∇ f x₀‖ := by
  intro x hx
  have hx₀ : x₀ ∈ sublevelSet f x₀ := self_mem_sublevelSet f x₀
  have hdist : ‖x - x₀‖ ≤ 2 * M := by
    calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
      _ ≤ M + M := add_le_add (hbdd x hx) (hbdd x₀ hx₀)
      _ = 2 * M := by ring
  have hgrad_diff : ‖∇ f x - ∇ f x₀‖ ≤ 2 * M * L := by
    calc ‖∇ f x - ∇ f x₀‖ ≤ L * ‖x - x₀‖ := hlip x (hsub hx) x₀ (hsub hx₀)
      _ ≤ L * (2 * M) := mul_le_mul_of_nonneg_left hdist hL
      _ = 2 * M * L := by ring
  have htri : ‖∇ f x‖ ≤ ‖∇ f x - ∇ f x₀‖ + ‖∇ f x₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (∇ f x - ∇ f x₀) (∇ f x₀)
  linarith

private lemma hasDerivAt_segment_residual {f : E → ℝ} {Ω : Set E} (hΩ : Convex ℝ Ω)
    (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x)) - s * ⟪∇ f x, y - x⟫_ℝ)
      ⟪∇ f (x + t • (y - x)) - ∇ f x, y - x⟫_ℝ t := by
  have hmem : x + t • (y - x) ∈ Ω := hΩ.add_smul_sub_mem hx hy ht
  have hcomp := hasDerivAt_line_eq_inner_gradient (x := x) (d := y - x) (t := t) (hdiff _ hmem)
  have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪∇ f x, y - x⟫_ℝ) ⟪∇ f x, y - x⟫_ℝ t := by
    simpa using (hasDerivAt_id t).mul_const ⟪∇ f x, y - x⟫_ℝ
  simpa [inner_sub_left] using hcomp.fun_sub hlin

/-- Two-sided quadratic Taylor sandwich on a convex domain `Ω` with `L`-Lipschitz gradient:
`|f y - f x - ⟪∇ f x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ Ω`. -/
theorem abs_sub_sub_inner_le_of_lipschitzOn {f : E → ℝ} {Ω : Set E} {L : ℝ}
    (hΩ : Convex ℝ Ω) (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    |f y - f x - ⟪∇ f x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  by_cases hxy : x = y
  · subst hxy
    simp
  have hL0 : 0 ≤ L := by
    have h0 := hlip x hx y hy
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h0) hpos
  let ψ : ℝ → ℝ := fun s ↦ f (x + s • (y - x)) - s * ⟪∇ f x, y - x⟫_ℝ
  let g : ℝ → ℝ := fun s ↦ ⟪∇ f (x + s • (y - x)) - ∇ f x, y - x⟫_ℝ
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (g t) t := fun t ht ↦
    hasDerivAt_segment_residual hΩ hdiff hx hy (by rwa [uIcc_of_le zero_le_one] at ht)
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have hgrad_cont : ContinuousOn (fun s : ℝ ↦ ∇ f (x + s • (y - x))) (Icc 0 1) := by
      rw [Metric.continuousOn_iff]
      intro s hs ε hε
      refine ⟨ε / ((L + 1) * (‖y - x‖ + 1)), by positivity, fun t ht hst ↦ ?_⟩
      rw [dist_eq_norm] at hst ⊢
      have hlip_st := hlip (x + t • (y - x)) (hΩ.add_smul_sub_mem hx hy ht)
        (x + s • (y - x)) (hΩ.add_smul_sub_mem hx hy hs)
      have hsub_eq : (x + t • (y - x)) - (x + s • (y - x)) = (t - s) • (y - x) := by
        rw [sub_smul]; abel
      rw [hsub_eq, norm_smul, Real.norm_eq_abs] at hlip_st
      have hmul_le : L * (|t - s| * ‖y - x‖) ≤ (L + 1) * (‖y - x‖ + 1) * |t - s| := by
        have h1 : 0 ≤ |t - s| := abs_nonneg _
        have h2 : 0 ≤ ‖y - x‖ := norm_nonneg _
        nlinarith
      have hlt : (L + 1) * (‖y - x‖ + 1) * |t - s| < ε := by
        have hpos : 0 < (L + 1) * (‖y - x‖ + 1) := by positivity
        rw [Real.norm_eq_abs] at hst
        calc (L + 1) * (‖y - x‖ + 1) * |t - s|
            < (L + 1) * (‖y - x‖ + 1) * (ε / ((L + 1) * (‖y - x‖ + 1))) :=
              mul_lt_mul_of_pos_left hst hpos
          _ = ε := mul_div_cancel₀ ε hpos.ne'
      exact hlip_st.trans_lt (hmul_le.trans_lt hlt)
    exact (hgrad_cont.sub continuousOn_const).inner continuousOn_const
  have hg_int : IntervalIntegrable g volume 0 1 :=
    hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, g t = f y - f x - ⟪∇ f x, y - x⟫_ℝ := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_int
    have h2 : ψ 1 - ψ 0 = f y - f x - ⟪∇ f x, y - x⟫_ℝ := by
      simp only [ψ, one_smul, add_sub_cancel, one_mul, zero_smul, add_zero, zero_mul, sub_zero]
      ring
    exact h1.trans h2
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ L * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hcs := abs_real_inner_le_norm (∇ f (x + t • (y - x)) - ∇ f x) (y - x)
    have hlt := hlip (x + t • (y - x)) (hΩ.add_smul_sub_mem hx hy ht) x hx
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hlt
    calc |g t| ≤ ‖∇ f (x + t • (y - x)) - ∇ f x‖ * ‖y - x‖ := hcs
      _ ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ := mul_le_mul_of_nonneg_right hlt (norm_nonneg _)
      _ = L * ‖y - x‖ ^ 2 * t := by ring
  have hmono : ∫ t in (0 : ℝ)..1, |g t| ≤ ∫ t in (0 : ℝ)..1, L * ‖y - x‖ ^ 2 * t :=
    intervalIntegral.integral_mono_on zero_le_one hg_int.abs
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) hbound
  have hrhs : ∫ t in (0 : ℝ)..1, L * ‖y - x‖ ^ 2 * t = (L / 2) * ‖y - x‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  calc |f y - f x - ⟪∇ f x, y - x⟫_ℝ|
      = |∫ t in (0 : ℝ)..1, g t| := by rw [hftc]
    _ ≤ ∫ t in (0 : ℝ)..1, |g t| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, L * ‖y - x‖ ^ 2 * t := hmono
    _ = (L / 2) * ‖y - x‖ ^ 2 := hrhs

/-- **Descent lemma** on a convex domain `Ω` with `L`-Lipschitz gradient:
`f y - f x ≤ ⟪∇ f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ Ω`. -/
theorem sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn {f : E → ℝ} {Ω : Set E} {L : ℝ}
    (hΩ : Convex ℝ Ω) (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    f y - f x ≤ ⟪∇ f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  have h := (abs_le.mp (abs_sub_sub_inner_le_of_lipschitzOn hΩ hdiff hlip hx hy)).2
  linarith

/-- On any real Hilbert space `E`, if `sublevelSet f x₀` is bounded and contained in a convex
domain `Ω` on which `f` is Fréchet differentiable with `L`-Lipschitz gradient, then `f` is bounded
below on `sublevelSet f x₀`. -/
theorem bddBelow_sublevelSet_of_isBounded_of_convex_lipschitzGrad {f : E → ℝ} {x₀ : E} {Ω : Set E}
    {L : ℝ} (hbdd : Bornology.IsBounded (sublevelSet f x₀))
    (hΩ : Convex ℝ Ω) (hsub : sublevelSet f x₀ ⊆ Ω)
    (hdiff : ∀ z ∈ Ω, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) :
    BddBelow (f '' sublevelSet f x₀) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M : ℝ := max R 0
  have hM : 0 ≤ M := le_max_right R 0
  have hx₀_mem : x₀ ∈ sublevelSet f x₀ := self_mem_sublevelSet f x₀
  have hx₀_norm : ‖x₀‖ ≤ M := (hR x₀ hx₀_mem).trans (le_max_left R 0)
  refine ⟨f x₀ - ‖∇ f x₀‖ * (2 * M) - |L| / 2 * (2 * M) ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hsand := (abs_le.mp (abs_sub_sub_inner_le_of_lipschitzOn hΩ hdiff hlip
    (hsub hx₀_mem) (hsub hx))).1
  have hdist : ‖x - x₀‖ ≤ 2 * M := by
    calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
      _ ≤ M + M := add_le_add ((hR x hx).trans (le_max_left R 0)) hx₀_norm
      _ = 2 * M := by ring
  have hinner : -‖∇ f x₀‖ * (2 * M) ≤ ⟪∇ f x₀, x - x₀⟫_ℝ := by
    have hcs := (abs_le.mp (abs_real_inner_le_norm (∇ f x₀) (x - x₀))).1
    have hmul : ‖∇ f x₀‖ * ‖x - x₀‖ ≤ ‖∇ f x₀‖ * (2 * M) :=
      mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
    linarith
  have hquad : L / 2 * ‖x - x₀‖ ^ 2 ≤ |L| / 2 * (2 * M) ^ 2 := by
    have h1 : L / 2 * ‖x - x₀‖ ^ 2 ≤ |L| / 2 * ‖x - x₀‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self L) (by norm_num))
        (sq_nonneg _)
    have h2 : ‖x - x₀‖ ^ 2 ≤ (2 * M) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (x - x₀)]) hdist
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  linarith

end HilbertSublevel

section FiniteDimensionalSublevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, every bounded sublevel set of a continuous function
`f : E → ℝ` is compact. -/
theorem isCompact_sublevelSet_of_isBounded_of_continuous {f : E → ℝ} {x₀ : E}
    (hf : Continuous f) (hbdd : Bornology.IsBounded (sublevelSet f x₀)) :
    IsCompact (sublevelSet f x₀) := by
  have hclosed : IsClosed (sublevelSet f x₀) :=
    isClosed_le hf continuous_const
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- In a finite-dimensional real normed space, a continuous function `f : E → ℝ` with bounded
sublevel set `sublevelSet f x₀` is bounded below on `sublevelSet f x₀`. -/
theorem bddBelow_sublevelSet_of_isBounded_of_continuous {f : E → ℝ} {x₀ : E}
    (hf : Continuous f) (hbdd : Bornology.IsBounded (sublevelSet f x₀)) :
    BddBelow (f '' sublevelSet f x₀) :=
  ((isCompact_sublevelSet_of_isBounded_of_continuous hf hbdd).image hf).bddBelow

/-- In a finite-dimensional real normed space, if `sublevelSet f x₀` is bounded and `f` is
continuous on `closure (sublevelSet f x₀)`, then `f` is bounded below on `sublevelSet f x₀`. -/
theorem bddBelow_sublevelSet_of_isBounded_of_continuousOn_closure {f : E → ℝ} {x₀ : E}
    (hbdd : Bornology.IsBounded (sublevelSet f x₀))
    (hf : ContinuousOn f (closure (sublevelSet f x₀))) :
    BddBelow (f '' sublevelSet f x₀) := by
  have hcomp : IsCompact (closure (sublevelSet f x₀)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  exact (hcomp.image_of_continuousOn hf).bddBelow.mono (Set.image_mono subset_closure)

end FiniteDimensionalSublevel

end SublevelGeometry

section ZoutendijkTheorem

/-! ### 3. Zoutendijk's theorem -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Single-step Zoutendijk inequality**: combining Armijo decrease, the weak Wolfe curvature
condition, and `L`-Lipschitz gradient continuity between `x` and `xNext = x + α • d` yields
`(δ * (1 - σ) / L) * (⟪∇ f x, d⟫_ℝ ^ 2 / ‖d‖ ^ 2) ≤ f x - f xNext`. -/
theorem zoutendijk_step_le {f : E → ℝ} {x xNext d : E} {α δ σ L : ℝ}
    (hδ : 0 < δ) (hσ : σ < 1) (hL : 0 < L) (hα : 0 < α)
    (hstep : xNext = x + α • d) (hdesc : ⟪∇ f x, d⟫_ℝ < 0)
    (harm : f xNext ≤ f x + δ * α * ⟪∇ f x, d⟫_ℝ)
    (hcurv : σ * ⟪∇ f x, d⟫_ℝ ≤ ⟪∇ f xNext, d⟫_ℝ)
    (hlip : ‖∇ f xNext - ∇ f x‖ ≤ L * ‖xNext - x‖) :
    (δ * (1 - σ) / L) * (⟪∇ f x, d⟫_ℝ ^ 2 / ‖d‖ ^ 2) ≤ f x - f xNext := by
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, inner_zero_right] at hdesc
    exact lt_irrefl 0 hdesc
  have hdn_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hdn_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hdn_pos
  have hdiff_inner : (σ - 1) * ⟪∇ f x, d⟫_ℝ ≤ ⟪∇ f xNext - ∇ f x, d⟫_ℝ := by
    rw [inner_sub_left]
    linarith
  have hcs : ⟪∇ f xNext - ∇ f x, d⟫_ℝ ≤ ‖∇ f xNext - ∇ f x‖ * ‖d‖ :=
    real_inner_le_norm _ _
  have hstep_norm : ‖xNext - x‖ = α * ‖d‖ := by
    rw [hstep, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα.le]
  have hlip_d : ‖∇ f xNext - ∇ f x‖ * ‖d‖ ≤ L * α * ‖d‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hlip hdn_pos.le
    rw [hstep_norm] at h1
    linarith [show L * (α * ‖d‖) * ‖d‖ = L * α * ‖d‖ ^ 2 by ring]
  have hα_lower : (1 - σ) * (-⟪∇ f x, d⟫_ℝ) / (L * ‖d‖ ^ 2) ≤ α := by
    rw [div_le_iff₀ (mul_pos hL hdn_sq_pos)]
    linarith
  have hneg_desc : 0 < -⟪∇ f x, d⟫_ℝ := neg_pos.mpr hdesc
  have hmul := mul_le_mul_of_nonneg_left hα_lower (mul_pos hδ hneg_desc).le
  have hlhs_eq : δ * (-⟪∇ f x, d⟫_ℝ) * ((1 - σ) * (-⟪∇ f x, d⟫_ℝ) / (L * ‖d‖ ^ 2)) =
      (δ * (1 - σ) / L) * (⟪∇ f x, d⟫_ℝ ^ 2 / ‖d‖ ^ 2) := by
    field_simp [hL.ne', hdn_pos.ne']
  linarith [hmul, hlhs_eq, harm]

/-- **Partial-sum Zoutendijk inequality**: telescoping `zoutendijk_step_le` over
`k ∈ Finset.range N` bounds `∑ k ∈ Finset.range N, ⟪∇ f (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2` above by
`(L / (δ * (1 - σ))) * (f (x 0) - f (x N))`. -/
theorem sum_zoutendijk_le {f : E → ℝ} {x d : ℕ → E} {α : ℕ → ℝ} {δ σ L : ℝ}
    (hδ : 0 < δ) (hσ : σ < 1) (hL : 0 < L)
    (hstep : ∀ n, x (n + 1) = x n + α n • d n)
    (hα : ∀ n, 0 < α n) (hdesc : ∀ n, ⟪∇ f (x n), d n⟫_ℝ < 0)
    (harm : ∀ n, f (x (n + 1)) ≤ f (x n) + δ * α n * ⟪∇ f (x n), d n⟫_ℝ)
    (hcurv : ∀ n, σ * ⟪∇ f (x n), d n⟫_ℝ ≤ ⟪∇ f (x (n + 1)), d n⟫_ℝ)
    (hlip : ∀ n, ‖∇ f (x (n + 1)) - ∇ f (x n)‖ ≤ L * ‖x (n + 1) - x n‖)
    (N : ℕ) :
    ∑ k ∈ Finset.range N, ⟪∇ f (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2 ≤
      (L / (δ * (1 - σ))) * (f (x 0) - f (x N)) := by
  have hc_pos : 0 < δ * (1 - σ) / L := div_pos (mul_pos hδ (sub_pos.mpr hσ)) hL
  have hsum : ∑ k ∈ Finset.range N,
      (δ * (1 - σ) / L) * (⟪∇ f (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2) ≤ f (x 0) - f (x N) := by
    calc ∑ k ∈ Finset.range N, (δ * (1 - σ) / L) * (⟪∇ f (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2)
        ≤ ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) :=
          Finset.sum_le_sum fun k _ ↦ zoutendijk_step_le hδ hσ hL (hα k) (hstep k) (hdesc k)
            (harm k) (hcurv k) (hlip k)
      _ = f (x 0) - f (x N) := Finset.sum_range_sub' (fun k ↦ f (x k)) N
  rw [← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (div_pos hL (mul_pos hδ (sub_pos.mpr hσ))).le
  have hinv : (L / (δ * (1 - σ))) * (δ * (1 - σ) / L) = 1 := by
    field_simp [hδ.ne', (sub_pos.mpr hσ).ne', hL.ne']
  rwa [← mul_assoc, hinv, one_mul] at hmul

/-- **Zoutendijk's theorem (weak Wolfe form)**: if a weak-Wolfe descent sequence has step-wise
`L`-Lipschitz gradient increments and objective values bounded below along the iterate trajectory,
then `∑ n, ⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2` converges. -/
theorem summable_sq_div_norm_sq_of_weakWolfe {f : E → ℝ} {x d : ℕ → E} {α : ℕ → ℝ} {δ σ L : ℝ}
    (hδ : 0 < δ) (hσ : σ < 1) (hL : 0 < L)
    (hstep : ∀ n, x (n + 1) = x n + α n • d n)
    (hα : ∀ n, 0 < α n) (hdesc : ∀ n, ⟪∇ f (x n), d n⟫_ℝ < 0)
    (harm : ∀ n, f (x (n + 1)) ≤ f (x n) + δ * α n * ⟪∇ f (x n), d n⟫_ℝ)
    (hcurv : ∀ n, σ * ⟪∇ f (x n), d n⟫_ℝ ≤ ⟪∇ f (x (n + 1)), d n⟫_ℝ)
    (hlip : ∀ n, ‖∇ f (x (n + 1)) - ∇ f (x n)‖ ≤ L * ‖x (n + 1) - x n‖)
    (hbdd : BddBelow (f '' Set.range x)) :
    Summable (fun n ↦ ⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2) := by
  obtain ⟨m, hm⟩ := hbdd
  refine summable_of_sum_range_le (c := (L / (δ * (1 - σ))) * (f (x 0) - m))
    (fun n ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) fun N ↦ ?_
  have hpart := sum_zoutendijk_le hδ hσ hL hstep hα hdesc harm hcurv hlip N
  have hmN : m ≤ f (x N) := hm ⟨x N, ⟨N, rfl⟩, rfl⟩
  have hC : 0 ≤ L / (δ * (1 - σ)) := div_nonneg hL.le (mul_pos hδ (sub_pos.mpr hσ)).le
  exact hpart.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hmN _) hC)

/-- **Zoutendijk's vanishing-limit corollary (weak Wolfe form)**: under the hypotheses of
`summable_sq_div_norm_sq_of_weakWolfe`, `⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2 → 0`. -/
theorem tendsto_sq_div_norm_sq_zero_of_weakWolfe {f : E → ℝ} {x d : ℕ → E} {α : ℕ → ℝ} {δ σ L : ℝ}
    (hδ : 0 < δ) (hσ : σ < 1) (hL : 0 < L)
    (hstep : ∀ n, x (n + 1) = x n + α n • d n)
    (hα : ∀ n, 0 < α n) (hdesc : ∀ n, ⟪∇ f (x n), d n⟫_ℝ < 0)
    (harm : ∀ n, f (x (n + 1)) ≤ f (x n) + δ * α n * ⟪∇ f (x n), d n⟫_ℝ)
    (hcurv : ∀ n, σ * ⟪∇ f (x n), d n⟫_ℝ ≤ ⟪∇ f (x (n + 1)), d n⟫_ℝ)
    (hlip : ∀ n, ‖∇ f (x (n + 1)) - ∇ f (x n)‖ ≤ L * ‖x (n + 1) - x n‖)
    (hbdd : BddBelow (f '' Set.range x)) :
    Tendsto (fun n ↦ ⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2) atTop (𝓝 0) :=
  (summable_sq_div_norm_sq_of_weakWolfe hδ hσ hL hstep hα hdesc harm hcurv hlip
    hbdd).tendsto_atTop_zero

/-- **Zoutendijk's theorem (strong Wolfe form on a sublevel-containing domain `Ω`)**: iterates
automatically stay inside `sublevelSet f (x 0) ⊆ Ω`, yielding summability of
`⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2`. -/
theorem summable_sq_div_norm_sq_of_strongWolfe {f : E → ℝ} {Ω : Set E}
    {x d : ℕ → E} {α : ℕ → ℝ} {δ σ L : ℝ}
    (hδ : 0 < δ) (hσ : σ < 1) (hL : 0 < L)
    (hsub : sublevelSet f (x 0) ⊆ Ω)
    (hbdd : BddBelow (f '' sublevelSet f (x 0)))
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ n, x (n + 1) = x n + α n • d n)
    (hα : ∀ n, 0 < α n) (hdesc : ∀ n, ⟪∇ f (x n), d n⟫_ℝ < 0)
    (harm : ∀ n, f (x (n + 1)) ≤ f (x n) + δ * α n * ⟪∇ f (x n), d n⟫_ℝ)
    (hcurv : ∀ n, |⟪∇ f (x (n + 1)), d n⟫_ℝ| ≤ -σ * ⟪∇ f (x n), d n⟫_ℝ) :
    Summable (fun n ↦ ⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2) := by
  have hmem : ∀ n, x n ∈ sublevelSet f (x 0) :=
    (antitone_of_armijo_descent hstep hα hδ.le (fun n ↦ (hdesc n).le)
      (fun n ↦ by rw [← hstep n]; exact harm n)).2
  have hcurv_weak : ∀ n, σ * ⟪∇ f (x n), d n⟫_ℝ ≤ ⟪∇ f (x (n + 1)), d n⟫_ℝ := fun n ↦ by
    have hlow := (abs_le.mp (hcurv n)).1
    linarith
  have hlip_step : ∀ n, ‖∇ f (x (n + 1)) - ∇ f (x n)‖ ≤ L * ‖x (n + 1) - x n‖ := fun n ↦
    hlip (x (n + 1)) (hsub (hmem (n + 1))) (x n) (hsub (hmem n))
  have hbdd_range : BddBelow (f '' Set.range x) :=
    hbdd.mono (Set.image_mono (Set.range_subset_iff.mpr hmem))
  exact summable_sq_div_norm_sq_of_weakWolfe hδ hσ hL hstep hα hdesc harm hcurv_weak hlip_step
    hbdd_range

/-- **Zoutendijk's vanishing-limit corollary (strong Wolfe form)**: under the hypotheses of
`summable_sq_div_norm_sq_of_strongWolfe`, `⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2 → 0`. -/
theorem tendsto_sq_div_norm_sq_zero_of_strongWolfe {f : E → ℝ} {Ω : Set E}
    {x d : ℕ → E} {α : ℕ → ℝ} {δ σ L : ℝ}
    (hδ : 0 < δ) (hσ : σ < 1) (hL : 0 < L)
    (hsub : sublevelSet f (x 0) ⊆ Ω)
    (hbdd : BddBelow (f '' sublevelSet f (x 0)))
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ n, x (n + 1) = x n + α n • d n)
    (hα : ∀ n, 0 < α n) (hdesc : ∀ n, ⟪∇ f (x n), d n⟫_ℝ < 0)
    (harm : ∀ n, f (x (n + 1)) ≤ f (x n) + δ * α n * ⟪∇ f (x n), d n⟫_ℝ)
    (hcurv : ∀ n, |⟪∇ f (x (n + 1)), d n⟫_ℝ| ≤ -σ * ⟪∇ f (x n), d n⟫_ℝ) :
    Tendsto (fun n ↦ ⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2) atTop (𝓝 0) :=
  (summable_sq_div_norm_sq_of_strongWolfe hδ hσ hL hsub hbdd hlip hstep hα hdesc harm
    hcurv).tendsto_atTop_zero

/-- **Finite-dimensional strong-Wolfe Zoutendijk theorem**: on a finite-dimensional real Hilbert
space (such as `EuclideanSpace ℝ (Fin m)`), continuity of `f` and boundedness of
`sublevelSet f (x 0)` automatically guarantee lower-boundedness on `sublevelSet f (x 0)` and yield
summability of `⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2`. -/
theorem summable_sq_div_norm_sq_of_strongWolfe_continuous [FiniteDimensional ℝ E]
    {f : E → ℝ} {Ω : Set E} {x d : ℕ → E} {α : ℕ → ℝ} {δ σ L : ℝ}
    (hδ : 0 < δ) (hσ : σ < 1) (hL : 0 < L)
    (hf : Continuous f) (hbdd : Bornology.IsBounded (sublevelSet f (x 0)))
    (hsub : sublevelSet f (x 0) ⊆ Ω)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ n, x (n + 1) = x n + α n • d n)
    (hα : ∀ n, 0 < α n) (hdesc : ∀ n, ⟪∇ f (x n), d n⟫_ℝ < 0)
    (harm : ∀ n, f (x (n + 1)) ≤ f (x n) + δ * α n * ⟪∇ f (x n), d n⟫_ℝ)
    (hcurv : ∀ n, |⟪∇ f (x (n + 1)), d n⟫_ℝ| ≤ -σ * ⟪∇ f (x n), d n⟫_ℝ) :
    Summable (fun n ↦ ⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2) :=
  summable_sq_div_norm_sq_of_strongWolfe hδ hσ hL hsub
    (bddBelow_sublevelSet_of_isBounded_of_continuous hf hbdd) hlip hstep hα hdesc harm hcurv

/-- **Finite-dimensional strong-Wolfe vanishing-limit corollary**: under the hypotheses of
`summable_sq_div_norm_sq_of_strongWolfe_continuous`, `⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2 → 0`. -/
theorem tendsto_sq_div_norm_sq_zero_of_strongWolfe_continuous [FiniteDimensional ℝ E]
    {f : E → ℝ} {Ω : Set E} {x d : ℕ → E} {α : ℕ → ℝ} {δ σ L : ℝ}
    (hδ : 0 < δ) (hσ : σ < 1) (hL : 0 < L)
    (hf : Continuous f) (hbdd : Bornology.IsBounded (sublevelSet f (x 0)))
    (hsub : sublevelSet f (x 0) ⊆ Ω)
    (hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hstep : ∀ n, x (n + 1) = x n + α n • d n)
    (hα : ∀ n, 0 < α n) (hdesc : ∀ n, ⟪∇ f (x n), d n⟫_ℝ < 0)
    (harm : ∀ n, f (x (n + 1)) ≤ f (x n) + δ * α n * ⟪∇ f (x n), d n⟫_ℝ)
    (hcurv : ∀ n, |⟪∇ f (x (n + 1)), d n⟫_ℝ| ≤ -σ * ⟪∇ f (x n), d n⟫_ℝ) :
    Tendsto (fun n ↦ ⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2) atTop (𝓝 0) :=
  (summable_sq_div_norm_sq_of_strongWolfe_continuous hδ hσ hL hf hbdd hsub hlip hstep hα hdesc
    harm hcurv).tendsto_atTop_zero

end ZoutendijkTheorem

section Witnesses

/-! ### 4. Non-vacuity and hypothesis-sharpness witnesses -/

private lemma hasGradientAt_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  have h1 : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := h1.const_mul (1 / 2 : ℝ)
  have hsmul : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x) = InnerProductSpace.toDual ℝ E x := by
    ext v
    simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hsmul ▸ h2

/-- **Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: for the quadratic objective
`f z = (1 / 2) * ‖z‖ ^ 2`, steepest descent from `x 0 = (1, 0)` with constant step `α = 1 / 2`,
`δ = 1 / 4`, `σ = 3 / 4`, and `L = 1` satisfies every hypothesis of
`summable_sq_div_norm_sq_of_strongWolfe_continuous`, yielding exact summability and vanishing of
`⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2`. -/
theorem zoutendijk_half_sq_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let e₀ : E := EuclideanSpace.single 0 1
    let x : ℕ → E := fun n ↦ ((1 / 2 : ℝ) ^ n) • e₀
    let d : ℕ → E := fun n ↦ -∇ f (x n)
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    Continuous f ∧ Bornology.IsBounded (sublevelSet f (x 0)) ∧
      (∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ (1 : ℝ) * ‖u - v‖) ∧
      (∀ n, x (n + 1) = x n + α n • d n) ∧
      (∀ n, 0 < α n) ∧
      (∀ n, ⟪∇ f (x n), d n⟫_ℝ < 0) ∧
      (∀ n, f (x (n + 1)) ≤ f (x n) + (1 / 4 : ℝ) * α n * ⟪∇ f (x n), d n⟫_ℝ) ∧
      (∀ n, |⟪∇ f (x (n + 1)), d n⟫_ℝ| ≤ -(3 / 4 : ℝ) * ⟪∇ f (x n), d n⟫_ℝ) ∧
      Summable (fun n ↦ ⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let e₀ : E := EuclideanSpace.single 0 1
  let x : ℕ → E := fun n ↦ ((1 / 2 : ℝ) ^ n) • e₀
  let d : ℕ → E := fun n ↦ -∇ f (x n)
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  have hgrad : ∀ z : E, ∇ f z = z := fun z ↦ (hasGradientAt_half_norm_sq z).gradient
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀]
  have hx_norm : ∀ n, ‖x n‖ = (1 / 2 : ℝ) ^ n := fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  have hf_cont : Continuous f := by fun_prop
  have hbdd : Bornology.IsBounded (sublevelSet f (x 0)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun z hz ↦ ?_⟩
    rw [mem_sublevelSet_iff] at hz
    have hx0 : f (x 0) = 1 / 2 := by simp [f, hx_norm 0]
    rw [hx0] at hz
    have hsq : ‖z‖ ^ 2 ≤ 1 := by dsimp [f] at hz; linarith
    nlinarith [norm_nonneg z]
  have hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ (1 : ℝ) * ‖u - v‖ := fun u v ↦ by
    rw [hgrad u, hgrad v, one_mul]
  have hstep : ∀ n, x (n + 1) = x n + α n • d n := fun n ↦ by
    dsimp only [x, d, α]
    rw [hgrad, smul_neg, ← sub_eq_add_neg, smul_smul, ← sub_smul]
    congr 1
    ring
  have hα : ∀ n, 0 < α n := fun _ ↦ by norm_num
  have hdesc : ∀ n, ⟪∇ f (x n), d n⟫_ℝ < 0 := fun n ↦ by
    dsimp only [d]
    rw [hgrad, inner_neg_right, real_inner_self_eq_norm_sq, hx_norm]
    have hpos : (0 : ℝ) < ((1 / 2 : ℝ) ^ n) ^ 2 := by positivity
    linarith
  have harm : ∀ n, f (x (n + 1)) ≤ f (x n) + (1 / 4 : ℝ) * α n * ⟪∇ f (x n), d n⟫_ℝ := fun n ↦ by
    dsimp only [f, d, α]
    rw [hgrad, inner_neg_right, real_inner_self_eq_norm_sq, hx_norm (n + 1), hx_norm n]
    have hpow : ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 := by ring
    have hnn : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := sq_nonneg _
    nlinarith
  have hcurv : ∀ n, |⟪∇ f (x (n + 1)), d n⟫_ℝ| ≤ -(3 / 4 : ℝ) * ⟪∇ f (x n), d n⟫_ℝ := fun n ↦ by
    dsimp only [d]
    rw [hgrad, hgrad, inner_neg_right, inner_neg_right]
    have hinner1 : ⟪x (n + 1), x n⟫_ℝ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 := by
      dsimp only [x]
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
      simp only [conj_trivial, one_pow, mul_one]
      ring
    have hinner0 : ⟪x n, x n⟫_ℝ = ((1 / 2 : ℝ) ^ n) ^ 2 := by
      rw [real_inner_self_eq_norm_sq, hx_norm]
    rw [hinner1, hinner0, abs_neg, abs_of_nonneg (by positivity)]
    have hnn : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := sq_nonneg _
    linarith
  have hsum := summable_sq_div_norm_sq_of_strongWolfe_continuous (Ω := Set.univ)
    (by norm_num) (by norm_num) (by norm_num) hf_cont hbdd (Set.subset_univ _)
    (fun u _ v _ ↦ hlip u v) hstep hα hdesc harm hcurv
  exact ⟨hf_cont, hbdd, hlip, hstep, hα, hdesc, harm, hcurv, hsum⟩

private lemma disjoint_counterexample_intervals {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (Ioo (1 / (2 * (j : ℝ) + 3)) (1 / (2 * (j : ℝ) + 2)))
      (Ioo (1 / (2 * (k : ℝ) + 3)) (1 / (2 * (k : ℝ) + 2))) := by
  rw [Set.disjoint_left]
  intro x hxj hxk
  rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : (2 * (j : ℝ) + 3) ≤ 2 * (k : ℝ) + 2 := by
      have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      linarith
    have hinv : 1 / (2 * (k : ℝ) + 2) ≤ 1 / (2 * (j : ℝ) + 3) :=
      one_div_le_one_div_of_le (by positivity) hle
    linarith [hxj.1, hxk.2]
  · have hle : (2 * (k : ℝ) + 3) ≤ 2 * (j : ℝ) + 2 := by
      have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hgt
      linarith
    have hinv : 1 / (2 * (j : ℝ) + 2) ≤ 1 / (2 * (k : ℝ) + 3) :=
      one_div_le_one_div_of_le (by positivity) hle
    linarith [hxk.1, hxj.2]

/-- **Sharpness counterexample 1 (necessity of lower-boundedness / global continuity / convexity of
`Ω`)**: on `ℝ`, there exist `f : ℝ → ℝ`, `x₀ : ℝ`, and an open neighborhood `Ω` of
`sublevelSet f x₀` such that `sublevelSet f x₀` is bounded, `f` is `C^∞` on `Ω` with identically
zero (`0`-Lipschitz) gradient on `Ω`, yet `f '' sublevelSet f x₀` is not bounded below. -/
theorem exists_isBounded_open_lipschitzGrad_not_bddBelow :
    ∃ (f : ℝ → ℝ) (x₀ : ℝ) (Ω : Set ℝ),
      Bornology.IsBounded (sublevelSet f x₀) ∧
      IsOpen Ω ∧
      sublevelSet f x₀ ⊆ Ω ∧
      ContDiffOn ℝ ⊤ f Ω ∧
      (∀ u ∈ Ω, ∀ v ∈ Ω, ‖∇ f u - ∇ f v‖ ≤ (0 : ℝ) * ‖u - v‖) ∧
      ¬ BddBelow (f '' sublevelSet f x₀) := by
  classical
  let I : ℕ → Set ℝ := fun k ↦ Ioo (1 / (2 * (k : ℝ) + 3)) (1 / (2 * (k : ℝ) + 2))
  let Ω : Set ℝ := ⋃ k : ℕ, I k
  let f : ℝ → ℝ := fun x ↦
    if h : ∃ k : ℕ, x ∈ I k then -(((Classical.choose h : ℕ) : ℝ) + 1) else 1
  have hf_on : ∀ k : ℕ, ∀ x ∈ I k, f x = -((k : ℝ) + 1) := by
    intro k x hx
    have hex : ∃ j : ℕ, x ∈ I j := ⟨k, hx⟩
    have hval : f x = -(((Classical.choose hex : ℕ) : ℝ) + 1) := by
      simp only [f, hex, ↓reduceDIte]
    have heq : Classical.choose hex = k := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_counterexample_intervals hne)
        (Classical.choose_spec hex) hx
    rw [hval, heq]
  have hf_off : ∀ x ∉ Ω, f x = 1 := by
    intro x hx
    have hnex : ¬ ∃ k : ℕ, x ∈ I k := by simpa [Ω] using hx
    simp only [f, hnex, ↓reduceDIte]
  let x₀ : ℝ := 5 / 12
  have hx₀_I0 : x₀ ∈ I 0 := by
    dsimp only [I, x₀]
    constructor <;> norm_num
  have hfx₀ : f x₀ = -1 := by
    simpa using hf_on 0 x₀ hx₀_I0
  have hsub_eq : sublevelSet f x₀ = Ω := by
    ext x
    rw [mem_sublevelSet_iff, hfx₀]
    constructor
    · intro hle
      by_contra hxΩ
      rw [hf_off x hxΩ] at hle
      linarith
    · intro hxΩ
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxΩ
      rw [hf_on k x hk]
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  have hΩ_open : IsOpen Ω := isOpen_iUnion fun _ ↦ isOpen_Ioo
  have hbdd : Bornology.IsBounded (sublevelSet f x₀) := by
    rw [hsub_eq, isBounded_iff_forall_norm_le]
    refine ⟨1 / 2, fun x hx ↦ ?_⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    have hlo : 0 < x := lt_trans (by positivity) hk.1
    have hhi : x < 1 / 2 := by
      have h2 : (2 : ℝ) ≤ 2 * (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact hk.2.trans_le (one_div_le_one_div_of_le (by norm_num) h2)
    rw [Real.norm_of_nonneg hlo.le]
    exact hhi.le
  have hcd : ContDiffOn ℝ ⊤ f Ω := by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    have hev : f =ᶠ[𝓝 x] fun _ ↦ -((k : ℝ) + 1) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨I k, isOpen_Ioo.mem_nhds hk, fun y hy ↦ hf_on k y hy⟩
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hgrad_zero : ∀ u ∈ Ω, ∇ f u = 0 := by
    intro u hu
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hu
    have hev : f =ᶠ[𝓝 u] fun _ ↦ -((k : ℝ) + 1) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨I k, isOpen_Ioo.mem_nhds hk, fun y hy ↦ hf_on k y hy⟩
    have hc : HasGradientAt (fun _ : ℝ ↦ -((k : ℝ) + 1)) (0 : ℝ) u :=
      hasGradientAt_const u (-((k : ℝ) + 1))
    exact (hc.congr_of_eventuallyEq hev).gradient
  have hlip : ∀ u ∈ Ω, ∀ v ∈ Ω, ‖∇ f u - ∇ f v‖ ≤ (0 : ℝ) * ‖u - v‖ := fun u hu v hv ↦ by
    rw [hgrad_zero u hu, hgrad_zero v hv, sub_self, norm_zero, zero_mul]
  have hnot_bdd : ¬ BddBelow (f '' sublevelSet f x₀) := by
    rintro ⟨B, hB⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (-B)
    let y : ℝ := (1 / (2 * (k : ℝ) + 3) + 1 / (2 * (k : ℝ) + 2)) / 2
    have hlt_end : 1 / (2 * (k : ℝ) + 3) < 1 / (2 * (k : ℝ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hy_Ik : y ∈ I k := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
    have hy_sub : y ∈ sublevelSet f x₀ := by
      rw [hsub_eq]
      exact Set.mem_iUnion.mpr ⟨k, hy_Ik⟩
    have hfy : f y = -((k : ℝ) + 1) := hf_on k y hy_Ik
    have hBy : B ≤ f y := hB ⟨y, hy_sub, rfl⟩
    linarith
  exact ⟨f, x₀, Ω, hbdd, hΩ_open, hsub_eq.subset, hcd, hlip, hnot_bdd⟩

/-- **Sharpness counterexample 2 (necessity of `σ < 1` and lower-boundedness for linear
objectives)**: for `f x = -x` on `ℝ`, the gradient is `1`-Lipschitz (`∇ f ≡ -1`), every step
`x n = n` with `d n = 1` and `α n = 1` satisfies descent, Armijo decrease (for `δ ≤ 1`), and weak
Wolfe curvature (for `1 ≤ σ`), yet `⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2 = 1` is not summable. -/
theorem not_summable_zoutendijk_neg_id {δ σ : ℝ} (hδ : δ ≤ 1) (hσ : 1 ≤ σ) :
    let f : ℝ → ℝ := fun z ↦ -z
    let x : ℕ → ℝ := fun n ↦ (n : ℝ)
    let d : ℕ → ℝ := fun _ ↦ 1
    let α : ℕ → ℝ := fun _ ↦ 1
    (∀ u v : ℝ, ‖∇ f u - ∇ f v‖ ≤ (1 : ℝ) * ‖u - v‖) ∧
      (∀ n, x (n + 1) = x n + α n • d n) ∧
      (∀ n, 0 < α n) ∧
      (∀ n, ⟪∇ f (x n), d n⟫_ℝ < 0) ∧
      (∀ n, f (x (n + 1)) ≤ f (x n) + δ * α n * ⟪∇ f (x n), d n⟫_ℝ) ∧
      (∀ n, σ * ⟪∇ f (x n), d n⟫_ℝ ≤ ⟪∇ f (x (n + 1)), d n⟫_ℝ) ∧
      ¬ Summable (fun n ↦ ⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2) := by
  dsimp only
  let f : ℝ → ℝ := fun z ↦ -z
  let x : ℕ → ℝ := fun n ↦ (n : ℝ)
  let d : ℕ → ℝ := fun _ ↦ 1
  let α : ℕ → ℝ := fun _ ↦ 1
  have hgrad : ∀ z : ℝ, ∇ f z = -1 := fun z ↦ ((hasDerivAt_id z).neg).hasGradientAt'.gradient
  have hlip : ∀ u v : ℝ, ‖∇ f u - ∇ f v‖ ≤ (1 : ℝ) * ‖u - v‖ := fun u v ↦ by
    rw [hgrad u, hgrad v, sub_self, norm_zero, one_mul]
    exact norm_nonneg _
  have hstep : ∀ n, x (n + 1) = x n + α n • d n := fun n ↦ by
    simp [x, α, d]
  have hα : ∀ n, 0 < α n := fun _ ↦ by norm_num
  have hdesc : ∀ n, ⟪∇ f (x n), d n⟫_ℝ < 0 := fun n ↦ by
    rw [hgrad]
    simp [d]
  have harm : ∀ n, f (x (n + 1)) ≤ f (x n) + δ * α n * ⟪∇ f (x n), d n⟫_ℝ := fun n ↦ by
    rw [hgrad]
    simp only [f, x, α, d, Nat.cast_add, Nat.cast_one, RCLike.inner_apply, conj_trivial,
      mul_one]
    linarith
  have hcurv : ∀ n, σ * ⟪∇ f (x n), d n⟫_ℝ ≤ ⟪∇ f (x (n + 1)), d n⟫_ℝ := fun n ↦ by
    rw [hgrad, hgrad]
    simp only [d, RCLike.inner_apply, conj_trivial]
    linarith
  have hnot_sum : ¬ Summable (fun n ↦ ⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2) := by
    have hconst : (fun n ↦ ⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext n
      rw [hgrad]
      simp [d]
    rw [hconst]
    intro hsum
    have h0 := hsum.tendsto_atTop_zero
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique h1 h0
    norm_num at h10
  exact ⟨hlip, hstep, hα, hdesc, harm, hcurv, hnot_sum⟩

/-- **Sharpness counterexample 3 (pure necessity of lower-boundedness under strict `0 < δ < σ < 1`
strong Wolfe parameters)**: on `EuclideanSpace ℝ (Fin 2)`, the smooth objective
`f z = -z 0 + (1 / 2) * (z 1) ^ 2` has globally `1`-Lipschitz gradient, and the zigzag trajectory
`x n = (n, (-1) ^ n)` with `d n = (1, -2 * (-1) ^ n)` and `α n = 1` satisfies strict descent,
Armijo decrease with `δ = 1 / 4`, and strong Wolfe curvature with `σ = 1 / 2` (`0 < δ < σ < 1`),
yet `⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2 = 9 / 5` is not summable. -/
theorem not_summable_zoutendijk_unbounded_strongWolfe :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → ℝ := fun z ↦ -z 0 + (1 / 2 : ℝ) * (z 1) ^ 2
    let e₀ : E := EuclideanSpace.single 0 1
    let e₁ : E := EuclideanSpace.single 1 1
    let x : ℕ → E := fun n ↦ (n : ℝ) • e₀ + ((-1 : ℝ) ^ n) • e₁
    let d : ℕ → E := fun n ↦ e₀ + (-2 * (-1 : ℝ) ^ n) • e₁
    let α : ℕ → ℝ := fun _ ↦ 1
    (∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ (1 : ℝ) * ‖u - v‖) ∧
      (∀ n, x (n + 1) = x n + α n • d n) ∧
      (∀ n, 0 < α n) ∧
      (∀ n, ⟪∇ f (x n), d n⟫_ℝ < 0) ∧
      (∀ n, f (x (n + 1)) ≤ f (x n) + (1 / 4 : ℝ) * α n * ⟪∇ f (x n), d n⟫_ℝ) ∧
      (∀ n, |⟪∇ f (x (n + 1)), d n⟫_ℝ| ≤ -(1 / 2 : ℝ) * ⟪∇ f (x n), d n⟫_ℝ) ∧
      ¬ Summable (fun n ↦ ⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → ℝ := fun z ↦ -z 0 + (1 / 2 : ℝ) * (z 1) ^ 2
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  let x : ℕ → E := fun n ↦ (n : ℝ) • e₀ + ((-1 : ℝ) ^ n) • e₁
  let d : ℕ → E := fun n ↦ e₀ + (-2 * (-1 : ℝ) ^ n) • e₁
  let α : ℕ → ℝ := fun _ ↦ 1
  have hinner_coord0 : ∀ w : E, ⟪e₀, w⟫_ℝ = w 0 := fun w ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e₀, Fin.sum_univ_two, dotProduct]
  have hinner_coord1 : ∀ w : E, ⟪e₁, w⟫_ℝ = w 1 := fun w ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e₁, Fin.sum_univ_two, dotProduct]
  have hgrad : ∀ z : E, ∇ f z = -e₀ + (z 1) • e₁ := by
    intro z
    have h0 : HasFDerivAt (fun w : E ↦ -w 0) (-innerSL ℝ e₀) z := by
      have h := (innerSL ℝ e₀).hasFDerivAt (x := z)
      have heq : (fun w : E ↦ -w 0) = fun w ↦ -innerSL ℝ e₀ w := funext fun w ↦ by
        simp [hinner_coord0]
      rw [heq]
      exact h.neg
    have h1 : HasFDerivAt (fun w : E ↦ (w 1) ^ 2) ((2 * z 1) • innerSL ℝ e₁) z := by
      have h : HasFDerivAt (fun w : E ↦ w 1) (innerSL ℝ e₁) z := by
        have heq : (fun w : E ↦ w 1) = fun w ↦ innerSL ℝ e₁ w := funext fun w ↦ by
          simp [hinner_coord1]
        rw [heq]
        exact (innerSL ℝ e₁).hasFDerivAt (x := z)
      have hp := h.pow 2
      have hcoef : (2 : ℕ) • (z 1) ^ (2 - 1) = 2 * z 1 := by simp [two_smul]; ring
      simpa only [hcoef] using hp
    have h1' := h1.const_mul (1 / 2 : ℝ)
    have hf : HasFDerivAt f (-innerSL ℝ e₀ + (1 / 2 : ℝ) • ((2 * z 1) • innerSL ℝ e₁)) z :=
      h0.add h1'
    have hdual : -innerSL ℝ e₀ + (1 / 2 : ℝ) • ((2 * z 1) • innerSL ℝ e₁) =
        InnerProductSpace.toDual ℝ E (-e₀ + (z 1) • e₁) := by
      ext v
      simp only [add_apply, neg_apply, smul_apply, innerSL_apply_apply,
        InnerProductSpace.toDual_apply_apply, inner_add_left, inner_neg_left, inner_smul_left,
        conj_trivial, smul_eq_mul]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ hf)).gradient
  have hlip : ∀ u v : E, ‖∇ f u - ∇ f v‖ ≤ (1 : ℝ) * ‖u - v‖ := fun u v ↦ by
    rw [hgrad u, hgrad v, one_mul]
    have hsub : (-e₀ + u 1 • e₁) - (-e₀ + v 1 • e₁) = (u 1 - v 1) • e₁ := by
      rw [sub_smul]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have he1 : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₁]
    rw [he1, mul_one]
    have hcs := abs_real_inner_le_norm e₁ (u - v)
    rw [he1, one_mul, inner_sub_right, hinner_coord1 u, hinner_coord1 v] at hcs
    exact hcs
  have hstep : ∀ n, x (n + 1) = x n + α n • d n := fun n ↦ by
    dsimp only [x, d, α]
    rw [one_smul, Nat.cast_add, Nat.cast_one, add_smul, one_smul, pow_succ]
    have hcoef : (-1 : ℝ) ^ n * (-1 : ℝ) = (-1 : ℝ) ^ n + -2 * (-1 : ℝ) ^ n := by ring
    rw [hcoef, add_smul]
    abel
  have hα : ∀ n, 0 < α n := fun _ ↦ by norm_num
  have he00 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [hinner_coord0]; simp [e₀]
  have he01 : ⟪e₀, e₁⟫_ℝ = 0 := by rw [hinner_coord0]; simp [e₁]
  have he10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [hinner_coord1]; simp [e₀]
  have he11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [hinner_coord1]; simp [e₁]
  have hx0 : ∀ n, (x n) 0 = (n : ℝ) := fun n ↦ by
    rw [← hinner_coord0]; dsimp only [x]
    rw [inner_add_right, inner_smul_right, inner_smul_right, he00, he01]; ring
  have hx1 : ∀ n, (x n) 1 = (-1 : ℝ) ^ n := fun n ↦ by
    rw [← hinner_coord1]; dsimp only [x]
    rw [inner_add_right, inner_smul_right, inner_smul_right, he10, he11]; ring
  have hd0 : ∀ n, (d n) 0 = 1 := fun n ↦ by
    rw [← hinner_coord0]; dsimp only [d]
    rw [inner_add_right, inner_smul_right, he00, he01]; ring
  have hd1 : ∀ n, (d n) 1 = -2 * (-1 : ℝ) ^ n := fun n ↦ by
    rw [← hinner_coord1]; dsimp only [d]
    rw [inner_add_right, inner_smul_right, he10, he11]; ring
  have hsq1 : ∀ n, ((-1 : ℝ) ^ n) ^ 2 = 1 := fun n ↦ by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hinner_n : ∀ n, ⟪∇ f (x n), d n⟫_ℝ = -3 := fun n ↦ by
    rw [hgrad, inner_add_left, inner_neg_left, inner_smul_left, conj_trivial,
      hinner_coord0, hinner_coord1, hx1, hd0, hd1]
    nlinarith [hsq1 n]
  have hinner_succ : ∀ n, ⟪∇ f (x (n + 1)), d n⟫_ℝ = 1 := fun n ↦ by
    rw [hgrad, inner_add_left, inner_neg_left, inner_smul_left, conj_trivial,
      hinner_coord0, hinner_coord1, hx1, hd0, hd1, pow_succ]
    nlinarith [hsq1 n]
  have hfx : ∀ n, f (x n) = -(n : ℝ) + 1 / 2 := fun n ↦ by
    dsimp only [f]; rw [hx0, hx1, hsq1]; ring
  have hdesc : ∀ n, ⟪∇ f (x n), d n⟫_ℝ < 0 := fun n ↦ by rw [hinner_n]; norm_num
  have harm : ∀ n, f (x (n + 1)) ≤ f (x n) + (1 / 4 : ℝ) * α n * ⟪∇ f (x n), d n⟫_ℝ := fun n ↦ by
    rw [hfx (n + 1), hfx n, hinner_n]; dsimp only [α]; rw [Nat.cast_add, Nat.cast_one]; linarith
  have hcurv : ∀ n, |⟪∇ f (x (n + 1)), d n⟫_ℝ| ≤ -(1 / 2 : ℝ) * ⟪∇ f (x n), d n⟫_ℝ := fun n ↦ by
    rw [hinner_succ, hinner_n]; norm_num
  have hdnorm : ∀ n, ‖d n‖ ^ 2 = 5 := fun n ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hd0, hd1]
    nlinarith [hsq1 n]
  have hnot_sum : ¬ Summable (fun n ↦ ⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2) := by
    have hconst : (fun n ↦ ⟪∇ f (x n), d n⟫_ℝ ^ 2 / ‖d n‖ ^ 2) = fun _ ↦ (9 / 5 : ℝ) := by
      ext n; rw [hinner_n, hdnorm]; norm_num
    rw [hconst]
    intro hsum
    have h10 : (9 / 5 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero
    norm_num at h10
  exact ⟨hlip, hstep, hα, hdesc, harm, hcurv, hnot_sum⟩

end Witnesses

end Optimization
