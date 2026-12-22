/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.TangentSpace
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Tangent Space Membership of Brenier Optimal Transport Maps

On a finite-dimensional real inner product space `E`, the tangent space
`TauCeti.wassersteinTangentSpace μ` (`Tan_μ P₂(E)`) is the `L²(μ; E)`-closure of the gradients of
smooth compactly supported functions. This module establishes Proposition 8.5.2 of
Ambrosio–Gigli–Savaré: for a probability measure `μ` absolutely continuous with respect to an
additive Haar measure and a probability measure `ν` with finite second moment, every quadratic
Kantorovich optimal transport map `T` from `μ` to `ν` satisfies `T ∈ Tan_μ P₂(E)` and
`T - id ∈ Tan_μ P₂(E)`.

## Main declarations

* `MeasureTheory.id_mem_wassersteinTangentSpace`: `id ∈ Tan_μ P₂(E)` whenever `id ∈ L²(μ; E)`.
* `MeasureTheory.memLp_gradient_of_lipschitzWith` and
  `MeasureTheory.gradient_lipschitzWith_mem_wassersteinTangentSpace`: for a finite measure `μ ≪ ρ`,
  the gradient of any globally Lipschitz real function lies in `L²(μ; E)` and in `Tan_μ P₂(E)`.
* `MeasureTheory.mem_wassersteinTangentSpace_of_isKantorovichOptimalTransportMap`: every quadratic
  Kantorovich optimal transport map `T` from `μ` to `ν` lies in `Tan_μ P₂(E)`.
* `MeasureTheory.sub_id_mem_wassersteinTangentSpace_of_isKantorovichOptimalTransportMap`: the
  optimal displacement `T - id` lies in `Tan_μ P₂(E)`.
* `MeasureTheory.exists_optimalTransportMap_sub_id_mem_wassersteinTangentSpace`: for
  `μ, ν ∈ P₂(E)` with `μ ≪ ρ`, there exists a measurable optimal transport map `T` for `‖x - y‖²`
  inducing the unique optimal coupling and satisfying `T - id ∈ Tan_μ P₂(E)`.
* `MeasureTheory.integral_inner_sub_id_eq_zero_of_forall_integral_fderiv_eq_zero`: `T - id` is
  `L²(μ)`-orthogonal to every divergence-free field `v ∈ L²(μ; E)`.
* `MeasureTheory.brenierTangent_two_smul_witness`, `MeasureTheory.rot90`,
  `MeasureTheory.not_mem_wassersteinTangentSpace_rot90`, and
  `MeasureTheory.not_sub_id_mem_wassersteinTangentSpace_rot90`: positive scaling witness and
  sharpness counterexample showing a measure-preserving `90°` rotation on the uniform unit disk
  `TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1` fails tangent-space
  membership.

## References

* Yurii Aveboukh, Aleksei Volkov, *Lyapunov stability of the equilibrium of the non-local
  continuity equation*, arXiv:2410.08913 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace MeasureTheory

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma memLp_of_tendsto_wassersteinTangentSpace {G : Type*} [TopologicalSpace G] [ENorm G]
    [MeasurableSpace E] {μ : Measure E} {f : ℕ → E → E} {g : E → E}
    (hf : ∀ n, MemLp (f n) 2 μ)
    (hmem : ∀ n, (hf n).toLp (f n) ∈ TauCeti.wassersteinTangentSpace μ) (hg : MemLp g 2 μ)
    {bound : E → G} (hb : MemLp bound 2 μ) {C : ℝ≥0}
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x - g x‖ₑ ≤ C * ‖bound x‖ₑ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    hg.toLp g ∈ TauCeti.wassersteinTangentSpace μ := by
  have htend : Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg]
    exact TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top
      (Eventually.of_forall fun n ↦ (hf n).aestronglyMeasurable) hb
      (Eventually.of_forall hbound) hlim
  exact (TauCeti.isClosed_wassersteinTangentSpace μ).mem_of_tendsto htend
    (Eventually.of_forall hmem)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma toLp_eq_toLp_of_ae_eq [MeasurableSpace E] {μ : Measure E}
    {f g : E → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (h : f =ᵐ[μ] g) :
    hf.toLp f = hg.toLp g :=
  Lp.ext (hf.coeFn_toLp.trans (h.trans hg.coeFn_toLp.symm))

private lemma gradient_mul_eq_of_eventuallyEq_one {η ψ : E → ℝ} {x : E}
    (hη : η =ᶠ[𝓝 x] (1 : E → ℝ)) : ∇ (fun y ↦ η y * ψ y) x = ∇ ψ x := by
  have heq : (fun y ↦ η y * ψ y) =ᶠ[𝓝 x] ψ := hη.mono fun y hy ↦ by simp [hy]
  rw [gradient, heq.fderiv_eq, gradient]

private lemma gradient_mul_eq_zero_of_eventuallyEq_zero {η ψ : E → ℝ} {x : E}
    (hη : η =ᶠ[𝓝 x] (0 : E → ℝ)) : ∇ (fun y ↦ η y * ψ y) x = 0 := by
  have heq : (fun y ↦ η y * ψ y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := hη.mono fun y hy ↦ by simp [hy]
  rw [gradient, heq.fderiv_eq, fderiv_const_apply, map_zero]

private lemma hasCompactSupport_of_vanish_outside_ball {η : E → ℝ} {R : ℝ}
    (hη : ∀ x, R < dist x 0 → η x = 0) : HasCompactSupport η :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun x hx ↦
    hη x (lt_of_not_ge fun hle ↦ hx (mem_closedBall.2 hle))

private lemma hasGradientAt_mul {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (g x • f' + f x • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  refine (hf.mul hg).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, toDual_apply_apply, inner_add_left, real_inner_smul_left,
    smul_eq_mul]
  ring

private lemma gradient_mul {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = g x • ∇ f x + f x • ∇ g x :=
  (hasGradientAt_mul hf.hasGradientAt hg.hasGradientAt).gradient

end Helpers

section IdAndLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The identity field `id` belongs to the Wasserstein tangent space
`TauCeti.wassersteinTangentSpace μ` whenever `id ∈ L²(μ; E)`. -/
theorem id_mem_wassersteinTangentSpace {μ : Measure E} (hm : MemLp id 2 μ) :
    hm.toLp id ∈ TauCeti.wassersteinTangentSpace μ := by
  obtain ⟨C, hC0, hcut⟩ := TauCeti.exists_cutoff_fderiv_bound (E := E)
  choose η η' hη_cd hη_range hη_one hη_zero hη_fd hη_bound using
    fun n : ℕ ↦ hcut (0 : E) ((n : ℝ) + 1) (by positivity)
  let φ : ℕ → E → ℝ := fun n x ↦ η n x * (‖x‖ ^ 2 / 2)
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ ‖x‖ ^ 2 / 2) :=
    (contDiff_norm_sq ℝ).div_const 2
  have hφ_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ n) := (hη_cd n ⊤).mul hq_cd
  have hφ_supp (n : ℕ) : HasCompactSupport (φ n) :=
    (hasCompactSupport_of_vanish_outside_ball (hη_zero n)).mul_right
  have hgrad_q (x : E) : ∇ (fun y : E ↦ ‖y‖ ^ 2 / 2) x = x := by
    simpa [div_eq_mul_inv, mul_comm, one_smul] using TauCeti.gradient_mul_norm_sq_add 1 0 x
  have hgrad_formula (n : ℕ) (x : E) :
      ∇ (φ n) x = (‖x‖ ^ 2 / 2) • ∇ (η n) x + η n x • x := by
    have hd1 : DifferentiableAt ℝ (η n) x := (hη_fd n x).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2 / 2) x :=
      (hq_cd.differentiable (by simp)).differentiableAt
    rw [show φ n = fun y ↦ η n y * (‖y‖ ^ 2 / 2) from rfl, gradient_mul hd1 hd2, hgrad_q]
  have hgrad_bound (n : ℕ) (x : E) : ‖∇ (φ n) x‖ ≤ (1 + C) * ‖x‖ := by
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    rcases le_or_gt ‖x‖ (2 * R) with hx | hx
    · rw [hgrad_formula]
      have h1 : ‖∇ (η n) x‖ ≤ C * R⁻¹ := by
        rw [TauCeti.norm_gradient_eq_norm_fderiv, (hη_fd n x).fderiv]
        exact (hη_bound n).1 x
      have h2 : ‖(‖x‖ ^ 2 / 2) • ∇ (η n) x‖ ≤ C * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc (‖x‖ ^ 2 / 2) * ‖∇ (η n) x‖
            ≤ (‖x‖ * (2 * R) / 2) * (C * R⁻¹) := by
              refine mul_le_mul ?_ h1 (norm_nonneg _) (by positivity)
              rw [sq]
              gcongr
          _ = C * ‖x‖ := by
              have hRne : R ≠ 0 := hR.ne'
              field_simp
      have h3 : ‖η n x • x‖ ≤ ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hη_range n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hη_range n x).2
      calc ‖(‖x‖ ^ 2 / 2) • ∇ (η n) x + η n x • x‖
          ≤ ‖(‖x‖ ^ 2 / 2) • ∇ (η n) x‖ + ‖η n x • x‖ := norm_add_le _ _
        _ ≤ C * ‖x‖ + ‖x‖ := add_le_add h2 h3
        _ = (1 + C) * ‖x‖ := by ring
    · have hev : η n =ᶠ[𝓝 x] (0 : E → ℝ) := by
        have hopen : IsOpen {y : E | 2 * R < dist y 0} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        filter_upwards [hopen.mem_nhds (by simpa [dist_zero_right] using hx)] with y hy
        exact hη_zero n y hy
      rw [show φ n = fun y ↦ η n y * (‖y‖ ^ 2 / 2) from rfl,
        gradient_mul_eq_zero_of_eventuallyEq_zero hev, norm_zero]
      positivity
  have hφ_mem (n : ℕ) : MemLp (∇ (φ n)) 2 μ :=
    hm.of_le_mul ((hφ_cd n).continuous_gradient (by simp)).aestronglyMeasurable
      (Eventually.of_forall (hgrad_bound n))
  let M : ℝ≥0 := ⟨2 + C, by positivity⟩
  refine memLp_of_tendsto_wassersteinTangentSpace hφ_mem
    (fun n ↦ TauCeti.toLp_gradient_mem_wassersteinTangentSpace (hφ_cd n) (hφ_supp n) (hφ_mem n))
    hm hm (C := M) (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
  · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal (p := M),
      ← ENNReal.ofReal_mul M.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖∇ (φ n) x - id x‖ ≤ ‖∇ (φ n) x‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ (1 + C) * ‖x‖ + ‖x‖ := add_le_add (hgrad_bound n x) le_rfl
      _ = (M : ℝ) * ‖id x‖ := by
        change (1 + C) * ‖x‖ + ‖x‖ = (2 + C) * ‖x‖
        ring
  · refine Eventually.of_forall fun x ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    have hxR : ‖x‖ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
    have hev : η n =ᶠ[𝓝 x] (1 : E → ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxR)] with y hy
      exact hη_one n y (ball_subset_closedBall hy)
    have hge : ∇ (φ n) x = id x := by
      change ∇ (fun y ↦ η n y * (‖y‖ ^ 2 / 2)) x = x
      rw [gradient_mul_eq_of_eventuallyEq_one hev, hgrad_q]
    exact hge.symm

/-- The gradient of a globally Lipschitz real function on a finite measure space lies in `L²(μ; E)`.
-/
theorem memLp_gradient_of_lipschitzWith {μ : Measure E} [IsFiniteMeasure μ] {K : ℝ≥0}
    {w : E → ℝ} (hw : LipschitzWith K w) : MemLp (∇ w) 2 μ :=
  MemLp.of_bound (TauCeti.measurable_gradient w).aestronglyMeasurable K <|
    Eventually.of_forall fun x ↦ by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      exact norm_fderiv_le_of_lipschitz ℝ hw

private lemma smooth_lipschitz_gradient_mem_wassersteinTangentSpace {μ : Measure E}
    [IsFiniteMeasure μ] {K : ℝ≥0} {ψ : E → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_lip : LipschitzWith K ψ) (hψ_lp : MemLp (∇ ψ) 2 μ) :
    hψ_lp.toLp (∇ ψ) ∈ TauCeti.wassersteinTangentSpace μ := by
  obtain ⟨C, hC0, hcut⟩ := TauCeti.exists_cutoff_fderiv_bound (E := E)
  choose η η' hη_cd hη_range hη_one hη_zero hη_fd hη_bound using
    fun n : ℕ ↦ hcut (0 : E) ((n : ℝ) + 1) (by positivity)
  let φ : ℕ → E → ℝ := fun n x ↦ η n x * (ψ x - ψ 0)
  have hφ_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ n) := (hη_cd n ⊤).mul (hψ_cd.sub contDiff_const)
  have hφ_supp (n : ℕ) : HasCompactSupport (φ n) :=
    (hasCompactSupport_of_vanish_outside_ball (hη_zero n)).mul_right
  have hgrad_sub (x : E) : ∇ (fun y ↦ ψ y - ψ 0) x = ∇ ψ x := by
    rw [gradient, fderiv_sub_const, gradient]
  have hgrad_formula (n : ℕ) (x : E) :
      ∇ (φ n) x = (ψ x - ψ 0) • ∇ (η n) x + η n x • ∇ ψ x := by
    have hd1 : DifferentiableAt ℝ (η n) x := (hη_fd n x).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun y ↦ ψ y - ψ 0) x :=
      ((hψ_cd.differentiable (by simp)).sub (differentiable_const _)).differentiableAt
    rw [show φ n = fun y ↦ η n y * (ψ y - ψ 0) from rfl, gradient_mul hd1 hd2, hgrad_sub]
  have hgrad_psi_le (x : E) : ‖∇ ψ x‖ ≤ K := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ hψ_lip
  have hgrad_bound (n : ℕ) (x : E) : ‖∇ (φ n) x‖ ≤ (1 + 2 * C) * K := by
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    rcases le_or_gt ‖x‖ (2 * R) with hx | hx
    · rw [hgrad_formula]
      have h1 : ‖∇ (η n) x‖ ≤ C * R⁻¹ := by
        rw [TauCeti.norm_gradient_eq_norm_fderiv, (hη_fd n x).fderiv]
        exact (hη_bound n).1 x
      have hpsi : |ψ x - ψ 0| ≤ 2 * K * R := by
        have hdist := hψ_lip.dist_le_mul x 0
        rw [Real.dist_eq, dist_zero_right] at hdist
        calc |ψ x - ψ 0| ≤ (K : ℝ) * ‖x‖ := hdist
          _ ≤ (K : ℝ) * (2 * R) := mul_le_mul_of_nonneg_left hx K.coe_nonneg
          _ = 2 * (K : ℝ) * R := by ring
      have h2 : ‖(ψ x - ψ 0) • ∇ (η n) x‖ ≤ 2 * C * K := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |ψ x - ψ 0| * ‖∇ (η n) x‖
            ≤ (2 * (K : ℝ) * R) * (C * R⁻¹) :=
              mul_le_mul hpsi h1 (norm_nonneg _) (by positivity)
          _ = 2 * C * K := by
              have hRne : R ≠ 0 := hR.ne'
              field_simp
      have h3 : ‖η n x • ∇ ψ x‖ ≤ K := by
        rw [norm_smul, Real.norm_of_nonneg (hη_range n x).1]
        exact (mul_le_mul_of_nonneg_right (hη_range n x).2 (norm_nonneg _)).trans
          (by simpa using hgrad_psi_le x)
      calc ‖(ψ x - ψ 0) • ∇ (η n) x + η n x • ∇ ψ x‖
          ≤ ‖(ψ x - ψ 0) • ∇ (η n) x‖ + ‖η n x • ∇ ψ x‖ := norm_add_le _ _
        _ ≤ 2 * C * K + K := add_le_add h2 h3
        _ = (1 + 2 * C) * K := by ring
    · have hev : η n =ᶠ[𝓝 x] (0 : E → ℝ) := by
        have hopen : IsOpen {y : E | 2 * R < dist y 0} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        filter_upwards [hopen.mem_nhds (by simpa [dist_zero_right] using hx)] with y hy
        exact hη_zero n y hy
      rw [show φ n = fun y ↦ η n y * (ψ y - ψ 0) from rfl,
        gradient_mul_eq_zero_of_eventuallyEq_zero hev, norm_zero]
      positivity
  have hφ_mem (n : ℕ) : MemLp (∇ (φ n)) 2 μ :=
    MemLp.of_bound ((hφ_cd n).continuous_gradient (by simp)).aestronglyMeasurable
      ((1 + 2 * C) * K) (Eventually.of_forall (hgrad_bound n))
  let M : ℝ≥0 := ⟨(2 + 2 * C) * K, by positivity⟩
  refine memLp_of_tendsto_wassersteinTangentSpace hφ_mem
    (fun n ↦ TauCeti.toLp_gradient_mem_wassersteinTangentSpace (hφ_cd n) (hφ_supp n) (hφ_mem n))
    hψ_lp (memLp_const (1 : ℝ)) (C := M)
    (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_
  · rw [← ofReal_norm, show ‖(1 : ℝ)‖ₑ = 1 by simp, mul_one,
      ← ENNReal.ofReal_coe_nnreal (p := M)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖∇ (φ n) x - ∇ ψ x‖ ≤ ‖∇ (φ n) x‖ + ‖∇ ψ x‖ := norm_sub_le _ _
      _ ≤ (1 + 2 * C) * K + K := add_le_add (hgrad_bound n x) (hgrad_psi_le x)
      _ = (M : ℝ) := by
        change (1 + 2 * C) * K + K = (2 + 2 * C) * K
        ring
  · refine Eventually.of_forall fun x ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    have hxR : ‖x‖ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
    have hev : η n =ᶠ[𝓝 x] (1 : E → ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxR)] with y hy
      exact hη_one n y (ball_subset_closedBall hy)
    have hge : ∇ (φ n) x = ∇ ψ x := by
      change ∇ (fun y ↦ η n y * (ψ y - ψ 0)) x = ∇ ψ x
      rw [gradient_mul_eq_of_eventuallyEq_one hev, hgrad_sub]
    exact hge.symm

/-- **Gradients of globally Lipschitz functions lie in the Wasserstein tangent space.**
For a finite Borel measure `μ` absolutely continuous with respect to an additive Haar measure `ρ`,
the gradient `∇ w` of any globally Lipschitz function `w : E → ℝ` lies in
`TauCeti.wassersteinTangentSpace μ`. -/
theorem gradient_lipschitzWith_mem_wassersteinTangentSpace {ρ μ : Measure E}
    [ρ.IsAddHaarMeasure] [IsFiniteMeasure μ] (hμ : μ ≪ ρ) {K : ℝ≥0} {w : E → ℝ}
    (hw : LipschitzWith K w) (hw_lp : MemLp (∇ w) 2 μ := memLp_gradient_of_lipschitzWith hw) :
    hw_lp.toLp (∇ w) ∈ TauCeti.wassersteinTangentSpace μ := by
  let χ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking zero_lt_one
  let ψ : ℕ → E → ℝ := fun n ↦ (χ n).normed ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, ρ] w
  have hψ_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ n) :=
    (χ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (χ n).contDiff_normed hw.continuous.locallyIntegrable
  have hψ_lip (n : ℕ) : LipschitzWith K (ψ n) := hw.normed_convolution (χ n)
  have hψ_lp (n : ℕ) : MemLp (∇ (ψ n)) 2 μ := memLp_gradient_of_lipschitzWith (hψ_lip n)
  have hψ_mem (n : ℕ) : (hψ_lp n).toLp (∇ (ψ n)) ∈ TauCeti.wassersteinTangentSpace μ :=
    smooth_lipschitz_gradient_mem_wassersteinTangentSpace (hψ_cd n) (hψ_lip n) (hψ_lp n)
  let b := stdOrthonormalBasis ℝ E
  have hdir : ∀ᵐ x ∂ρ, ∀ i,
      Tendsto (fun n ↦ fderiv ℝ (ψ n) x (b i)) atTop (𝓝 (lineDeriv ℝ w x (b i))) :=
    ae_all_iff.2 fun i ↦ hw.ae_tendsto_fderiv_normed_convolution_apply
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
      (Eventually.of_forall fun n ↦ by
        rw [ContDiffBump.rOut_shrinking_eq_two_mul_rIn zero_lt_one n])
      (b i)
  have hlim_ρ : ∀ᵐ x ∂ρ, Tendsto (fun n ↦ ∇ (ψ n) x) atTop (𝓝 (∇ w x)) := by
    filter_upwards [hw.ae_differentiableAt (μ := ρ), hdir] with x hdx hxdir
    have hsum_n (n : ℕ) : ∇ (ψ n) x = ∑ i, fderiv ℝ (ψ n) x (b i) • b i := by
      conv_lhs => rw [← b.sum_repr' (∇ (ψ n) x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← toDual_gradient, toDual_apply_apply, real_inner_comm]
    have hsum_w : ∇ w x = ∑ i, lineDeriv ℝ w x (b i) • b i := by
      conv_lhs => rw [← b.sum_repr' (∇ w x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdx.lineDeriv_eq_fderiv, ← toDual_gradient, toDual_apply_apply, real_inner_comm]
    simp_rw [hsum_n]
    rw [hsum_w]
    have hpi : Tendsto (fun n i ↦ fderiv ℝ (ψ n) x (b i) • b i) atTop
        (𝓝 fun i ↦ lineDeriv ℝ w x (b i) • b i) :=
      tendsto_pi_nhds.2 fun i ↦ (hxdir i).smul tendsto_const_nhds
    have hcont_sum : Continuous (fun f : Fin (Module.finrank ℝ E) → E ↦ ∑ i, f i) := by
      fun_prop
    exact hcont_sum.continuousAt.tendsto.comp hpi
  refine memLp_of_tendsto_wassersteinTangentSpace hψ_lp hψ_mem hw_lp
    (memLp_const (1 : ℝ)) (C := 2 * K) (fun n ↦ Eventually.of_forall fun x ↦ ?_)
    (hμ.ae_le hlim_ρ)
  rw [← ofReal_norm, show ‖(1 : ℝ)‖ₑ = 1 by simp, mul_one,
    ← ENNReal.ofReal_coe_nnreal (p := 2 * K)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖∇ (ψ n) x‖ ≤ K := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ (hψ_lip n)
  have h2 : ‖∇ w x‖ ≤ K := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ hw
  calc ‖∇ (ψ n) x - ∇ w x‖ ≤ ‖∇ (ψ n) x‖ + ‖∇ w x‖ := norm_sub_le _ _
    _ ≤ K + K := add_le_add h1 h2
    _ = ((2 * K : ℝ≥0) : ℝ) := by push_cast; ring

end IdAndLipschitz

section BrenierTangent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : Measure E} [ρ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_lipschitz_subdifferential_truncation {u : E → EReal}
    {x₀ y₀ : E} (hx₀_top : u x₀ ≠ ⊤) (hy₀ : y₀ ∈ TauCeti.subdifferential (innerₗ E) u x₀)
    {R : ℝ} (hR : ‖y₀‖ ≤ R) :
    ∃ v : E → EReal, (∀ x, v x ≠ ⊥) ∧ (∀ x, v x ≠ ⊤) ∧
      LipschitzWith ⟨R, (norm_nonneg y₀).trans hR⟩ (fun x ↦ (v x).toReal) ∧
      ∀ x, TauCeti.subdifferential (innerₗ E) u x ∩ Metric.closedBall (0 : E) R ⊆
        TauCeti.subdifferential (innerₗ E) v x := by
  classical
  let K : Set E := Metric.closedBall (0 : E) R
  let φ : E → EReal := fun y ↦ if y ∈ K then TauCeti.fenchelConjugate (innerₗ E) u y else ⊤
  let v : E → EReal := TauCeti.fenchelConjugate (innerₗ E) φ
  have hbot : ∀ x, u x ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ E) hy₀
  have hφ_ge : TauCeti.fenchelConjugate (innerₗ E) u ≤ φ := fun y ↦ by
    dsimp [φ]
    split_ifs <;> simp
  have hφ_in {y : E} (hy : y ∈ K) : φ y = TauCeti.fenchelConjugate (innerₗ E) u y := by
    dsimp [φ]; split_ifs; rfl
  have hφ_out {y : E} (hy : y ∉ K) : φ y = ⊤ := by
    dsimp [φ]; split_ifs; rfl
  have hy₀_mem : y₀ ∈ K := mem_closedBall_zero_iff.2 hR
  have hy₀_top : φ y₀ ≠ ⊤ := by
    rw [hφ_in hy₀_mem]
    exact TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hy₀
  have hv_ne_bot (x : E) : v x ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) hy₀_top x
  have hv_le (x : E) : v x ≤ (((u x₀).toReal + R * ‖x - x₀‖ : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun y ↦ ?_
    by_cases hy : y ∈ K
    · have hy_norm : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 hy
      have hfy : ((innerₗ E x₀ y : ℝ) : EReal) - u x₀ ≤ φ y := by
        rw [hφ_in hy]
        exact TauCeti.sub_le_fenchelConjugate (innerₗ E) u x₀ y
      have hfx₀ : u x₀ = ((u x₀).toReal : EReal) :=
        (EReal.coe_toReal hx₀_top (hbot x₀)).symm
      rw [hfx₀, ← EReal.coe_sub] at hfy
      have hfy' : ((innerₗ E x₀ y - (u x₀).toReal : ℝ) : EReal) ≤ φ y := hfy
      have hsub := EReal.sub_le_sub (le_refl (innerₗ E y x : EReal)) hfy'
      rw [← EReal.coe_sub] at hsub
      refine hsub.trans (EReal.coe_le_coe_iff.2 ?_)
      simp only [innerₗ_apply_apply]
      have hcs : ⟪y, x - x₀⟫_ℝ ≤ R * ‖x - x₀‖ :=
        (real_inner_le_norm y (x - x₀)).trans (mul_le_mul_of_nonneg_right hy_norm (norm_nonneg _))
      rw [inner_sub_right, real_inner_comm x₀ y] at hcs
      linarith
    · rw [hφ_out hy, EReal.sub_top]
      exact bot_le
  have hv_ne_top (x : E) : v x ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hv_le x)
  have hv_lip : LipschitzWith ⟨R, (norm_nonneg y₀).trans hR⟩ (fun x ↦ (v x).toReal) := by
    refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
    have hstep (a b : E) : (v a).toReal - (v b).toReal ≤ R * dist a b := by
      have hv_ab : v a ≤ v b + ((R * dist a b : ℝ) : EReal) := by
        refine TauCeti.fenchelConjugate_le (innerₗ E) fun y ↦ ?_
        by_cases hy : y ∈ K
        · have hy_norm : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 hy
          have hφ_ne_bot : φ y ≠ ⊥ := by
            rw [hφ_in hy]
            exact TauCeti.fenchelConjugate_ne_bot (innerₗ E) hx₀_top y
          have h1 : (innerₗ E y a : EReal) - φ y ≤
              ((innerₗ E y b : EReal) - φ y) + ((R * dist a b : ℝ) : EReal) := by
            have hd : innerₗ E y a ≤ innerₗ E y b + R * dist a b := by
              simp only [innerₗ_apply_apply]
              have hcs : ⟪y, a - b⟫_ℝ ≤ R * ‖a - b‖ :=
                (real_inner_le_norm y (a - b)).trans
                  (mul_le_mul_of_nonneg_right hy_norm (norm_nonneg _))
              rw [inner_sub_right] at hcs
              rw [dist_eq_norm]
              linarith
            rcases eq_or_ne (φ y) ⊤ with hφtop | hφtop
            · simp [hφtop]
            obtain ⟨r, hr⟩ : ∃ r : ℝ, φ y = r :=
              ⟨(φ y).toReal, (EReal.coe_toReal hφtop hφ_ne_bot).symm⟩
            rw [hr, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
            linarith
          exact h1.trans (add_le_add (TauCeti.sub_le_fenchelConjugate (innerₗ E) φ y b) le_rfl)
        · rw [hφ_out hy, EReal.sub_top]
          exact bot_le
      have hreal := EReal.toReal_le_toReal hv_ab (hv_ne_bot a)
        (EReal.add_ne_top (hv_ne_top b) (EReal.coe_ne_top _))
      rw [← EReal.coe_toReal (hv_ne_top b) (hv_ne_bot b), ← EReal.coe_add,
        EReal.toReal_coe] at hreal
      linarith
    have hstep1 := hstep x' x
    change dist (v x).toReal (v x').toReal ≤ R * dist x x'
    rw [Real.dist_eq, abs_le]
    rw [dist_comm x' x] at hstep1
    exact ⟨by linarith, hstep x x'⟩
  refine ⟨v, hv_ne_bot, hv_ne_top, hv_lip, fun x y ⟨hyu, hyK⟩ ↦ ?_⟩
  have hφ_eq : φ y ≤ TauCeti.fenchelConjugate (innerₗ E) u y := (hφ_in hyK).le
  have hflip : (innerₗ E).flip = innerₗ E := by
    ext z w
    exact real_inner_comm z w
  have hres := TauCeti.mem_subdifferential_fenchelConjugate_flip_of_le (innerₗ E) hφ_ge hφ_eq hyu
  rwa [hflip] at hres

/-- **Ambrosio–Gigli–Savaré Proposition 8.5.2 (transport map).** Let `μ` and `ν` be probability
measures with finite second moments on a finite-dimensional real inner product space `E`, with
`μ ≪ ρ` for an additive Haar measure `ρ`. Then every quadratic Kantorovich optimal transport map
`T` from `μ` to `ν` belongs to `L²(μ; E)` and lies in the Wasserstein tangent space
`TauCeti.wassersteinTangentSpace μ`. -/
theorem mem_wassersteinTangentSpace_of_isKantorovichOptimalTransportMap {μ ν : Measure E}
    [IsProbabilityMeasure μ] (hμ : μ ≪ ρ) (hμ2 : TauCeti.HasFiniteMoment 2 μ)
    (hν2 : TauCeti.HasFiniteMoment 2 ν) {T : E → E}
    (hT : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν T) :
    ∃ hT_lp : MemLp T 2 μ, hT_lp.toLp T ∈ TauCeti.wassersteinTangentSpace μ := by
  have : IsProbabilityMeasure ν := hT.toHasLaw.isProbabilityMeasure_iff.1 inferInstance
  have hT_lp : MemLp T 2 μ :=
    TauCeti.memLp_of_hasFiniteMoment_map hT.toHasLaw.aemeasurable (hT.toHasLaw.map_eq ▸ hν2)
  refine ⟨hT_lp, ?_⟩
  have hfin : TauCeti.transportCost
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν ≠ (∞ : ℝ≥0∞) := by
    have hprod : TauCeti.IsCoupling (μ.prod ν) μ ν := TauCeti.isCoupling_prod μ ν
    refine ne_top_of_le_ne_top ?_ (TauCeti.transportCost_le_lintegral hprod _)
    rw [hprod.lintegral_norm_sub_sq_div_two hμ2.memLp_id hν2.memLp_id]
    exact ENNReal.ofReal_ne_top
  obtain ⟨u, hconv, -, hbot, hdiff, -, -, huniq⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (μ := μ) (ν := ν) hμ hfin
  let G : E → E := ∇ (fun x ↦ (u x).toReal)
  have hTG : T =ᵐ[μ] G := huniq T hT
  have hG_lp : MemLp G 2 μ := hT_lp.ae_eq hTG
  rw [toLp_eq_toLp_of_ae_eq hT_lp hG_lp hTG]
  obtain ⟨x₀, hx₀_dom, hx₀_diff⟩ := hdiff.exists
  let y₀ : E := G x₀
  have hy₀_sub : y₀ ∈ TauCeti.subdifferential (innerₗ E) u x₀ :=
    TauCeti.gradient_toReal_mem_subdifferential hconv hbot hx₀_dom.self_of_nhds hx₀_diff
  let R : ℕ → ℝ := fun n ↦ ‖y₀‖ + (n : ℝ) + 1
  have hR_ge (n : ℕ) : ‖y₀‖ ≤ R n := by simp only [R]; linarith
  choose v hv_bot hv_top hv_lip hv_sub using
    fun n : ℕ ↦ exists_lipschitz_subdifferential_truncation hx₀_dom.self_of_nhds hy₀_sub (hR_ge n)
  let w : ℕ → E → ℝ := fun n x ↦ (v n x).toReal
  have hw_lp (n : ℕ) : MemLp (∇ (w n)) 2 μ := memLp_gradient_of_lipschitzWith (hv_lip n)
  have hw_mem (n : ℕ) : (hw_lp n).toLp (∇ (w n)) ∈ TauCeti.wassersteinTangentSpace μ :=
    gradient_lipschitzWith_mem_wassersteinTangentSpace hμ (hv_lip n) (hw_lp n)
  have hw_diff_ae : ∀ᵐ x ∂μ, ∀ n : ℕ, DifferentiableAt ℝ (w n) x :=
    ae_all_iff.2 fun n ↦ hμ.ae_le ((hv_lip n).ae_differentiableAt (μ := ρ))
  have hpointwise : ∀ᵐ x ∂μ, (∀ n : ℕ, ‖∇ (w n) x - G x‖ ≤ 2 * ‖G x‖) ∧
      Tendsto (fun n ↦ ∇ (w n) x) atTop (𝓝 (G x)) := by
    filter_upwards [hdiff, hw_diff_ae] with x ⟨hx_dom, hx_diff⟩ hx_wn
    have hGx_sub : G x ∈ TauCeti.subdifferential (innerₗ E) u x :=
      TauCeti.gradient_toReal_mem_subdifferential hconv hbot hx_dom.self_of_nhds hx_diff
    have heq_of_le (n : ℕ) (hGn : ‖G x‖ ≤ R n) : ∇ (w n) x = G x := by
      have hv_sub_x : G x ∈ TauCeti.subdifferential (innerₗ E) (v n) x :=
        hv_sub n x ⟨hGx_sub, mem_closedBall_zero_iff.2 hGn⟩
      exact TauCeti.gradient_toReal_eq_of_mem_subdifferential hv_sub_x
        (Eventually.of_forall fun z ↦ hv_top n z) (hx_wn n)
    refine ⟨fun n ↦ ?_, ?_⟩
    · rcases le_or_gt ‖G x‖ (R n) with hle | hlt
      · rw [heq_of_le n hle, sub_self, norm_zero]
        positivity
      · have hwn_le : ‖∇ (w n) x‖ ≤ R n := by
          rw [TauCeti.norm_gradient_eq_norm_fderiv]
          exact norm_fderiv_le_of_lipschitz ℝ (hv_lip n)
        calc ‖∇ (w n) x - G x‖ ≤ ‖∇ (w n) x‖ + ‖G x‖ := norm_sub_le _ _
          _ ≤ R n + ‖G x‖ := add_le_add hwn_le le_rfl
          _ ≤ 2 * ‖G x‖ := by linarith
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖G x‖
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
      have hGn : ‖G x‖ ≤ R n := by
        simp only [R]
        have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith [norm_nonneg y₀]
      exact (heq_of_le n hGn).symm
  refine memLp_of_tendsto_wassersteinTangentSpace hw_lp hw_mem hG_lp hG_lp (C := 2)
    (fun n ↦ hpointwise.mono fun x hx ↦ ?_) (hpointwise.mono fun _ hx ↦ hx.2)
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal (p := (2 : ℝ≥0)),
    NNReal.coe_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (hx.1 n)

/-- **Ambrosio–Gigli–Savaré Proposition 8.5.2 (optimal displacement).** Under the hypotheses of
`MeasureTheory.mem_wassersteinTangentSpace_of_isKantorovichOptimalTransportMap`, the displacement
`T - id` belongs to `L²(μ; E)` and lies in `TauCeti.wassersteinTangentSpace μ`. -/
theorem sub_id_mem_wassersteinTangentSpace_of_isKantorovichOptimalTransportMap {μ ν : Measure E}
    [IsProbabilityMeasure μ] (hμ : μ ≪ ρ) (hμ2 : TauCeti.HasFiniteMoment 2 μ)
    (hν2 : TauCeti.HasFiniteMoment 2 ν) {T : E → E}
    (hT : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν T) :
    ∃ hTid : MemLp (fun x ↦ T x - x) 2 μ,
      hTid.toLp (fun x ↦ T x - x) ∈ TauCeti.wassersteinTangentSpace μ := by
  obtain ⟨hT_lp, hT_tan⟩ :=
    mem_wassersteinTangentSpace_of_isKantorovichOptimalTransportMap hμ hμ2 hν2 hT
  have hid_lp : MemLp id 2 μ := hμ2.memLp_id
  have hid_tan : hid_lp.toLp id ∈ TauCeti.wassersteinTangentSpace μ :=
    id_mem_wassersteinTangentSpace hid_lp
  have hTid : MemLp (fun x ↦ T x - x) 2 μ := hT_lp.sub hid_lp
  refine ⟨hTid, ?_⟩
  have heq : hTid.toLp (fun x ↦ T x - x) = hT_lp.toLp T - hid_lp.toLp id := by
    refine Lp.ext ?_
    filter_upwards [hTid.coeFn_toLp, Lp.coeFn_sub (hT_lp.toLp T) (hid_lp.toLp id),
      hT_lp.coeFn_toLp, hid_lp.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4, id_eq]
  rw [heq]
  exact (TauCeti.wassersteinTangentSpace μ).sub_mem hT_tan hid_tan

/-- For any two laws `μ, ν ∈ P₂(E)` with `μ ≪ ρ`, there exists a Borel measurable optimal transport
map `T` for the squared-distance cost `‖x - y‖²` inducing the unique optimal coupling of `μ` and
`ν`, whose displacement `T - id` lies in `TauCeti.wassersteinTangentSpace μ`. -/
theorem exists_optimalTransportMap_sub_id_mem_wassersteinTangentSpace
    (μ ν : TauCeti.WassersteinSpace 2 E)
    (hμ : ((μ : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    ∃ T : E → E, Measurable T ∧
      TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
        (TauCeti.graphPlan T ((μ : ProbabilityMeasure E) : Measure E))
        ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) ∧
      (∀ π, TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) π
          ((μ : ProbabilityMeasure E) : Measure E) ((ν : ProbabilityMeasure E) : Measure E) ↔
        π = TauCeti.graphPlan T ((μ : ProbabilityMeasure E) : Measure E)) ∧
      ∃ hTid : MemLp (fun x ↦ T x - x) 2 ((μ : ProbabilityMeasure E) : Measure E),
        hTid.toLp (fun x ↦ T x - x) ∈
          TauCeti.wassersteinTangentSpace ((μ : ProbabilityMeasure E) : Measure E) := by
  let μ₀ := ((μ : ProbabilityMeasure E) : Measure E)
  let ν₀ := ((ν : ProbabilityMeasure E) : Measure E)
  have hfin : TauCeti.transportCost
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ₀ ν₀ ≠ (∞ : ℝ≥0∞) :=
    TauCeti.transportCost_norm_sub_sq_div_two_ne_top μ ν
  obtain ⟨u, -, -, -, -, hT, huniq, -⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (μ := μ₀) (ν := ν₀) hμ hfin
  let T : E → E := ∇ fun x ↦ (u x).toReal
  have hc : Continuous fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) :=
    TauCeti.continuous_ofReal_norm_sub_sq_div_two
  have hopt_half : TauCeti.IsOptimalCoupling
      (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (TauCeti.graphPlan T μ₀) μ₀ ν₀ :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hT.toHasLaw
      hc.measurable.aemeasurable).1 hT
  refine ⟨T, TauCeti.measurable_gradient _,
    TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two hopt_half, fun π ↦ ?_,
    sub_id_mem_wassersteinTangentSpace_of_isKantorovichOptimalTransportMap
      hμ μ.hasFiniteMoment ν.hasFiniteMoment hT⟩
  exact ⟨fun hπ ↦ (huniq π).1 (TauCeti.isOptimalCoupling_norm_sub_sq_div_two_of_edist_rpow_two hπ),
    fun hπ ↦ TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two ((huniq π).2 hπ)⟩

/-- Any field `T - id ∈ TauCeti.wassersteinTangentSpace μ` is `L²(μ)`-orthogonal to every
divergence-free field `v ∈ L²(μ; E)`. -/
theorem integral_inner_sub_id_eq_zero_of_forall_integral_fderiv_eq_zero {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {T v : E → E}
    (hTid : MemLp (fun x ↦ T x - x) 2 μ)
    (hT_tan : hTid.toLp (fun x ↦ T x - x) ∈ TauCeti.wassersteinTangentSpace μ)
    (hv : MemLp v 2 μ)
    (hdiv : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, fderiv ℝ φ x (v x) ∂μ = 0) :
    ∫ x, ⟪T x - x, v x⟫_ℝ ∂μ = 0 := by
  have hv_orth : hv.toLp v ∈ (TauCeti.wassersteinTangentSpace μ)ᗮ := by
    rw [TauCeti.mem_orthogonal_wassersteinTangentSpace_iff]
    intro φ hφ hφc
    rw [← hdiv φ hφ hφc]
    refine integral_congr_ae (hv.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
  have hinner : ⟪hTid.toLp (fun x ↦ T x - x), hv.toLp v⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).1 hv_orth _ hT_tan
  rw [L2.inner_def] at hinner
  rw [← hinner]
  refine integral_congr_ae ?_
  filter_upwards [hTid.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
  rw [h1, h2]

end BrenierTangent

section Witnesses

/-- **Positive scaling witness.** On `EuclideanSpace ℝ (Fin 2)` with
`TauCeti.Probability.uniformBallMeasure 0 1`, `T x = 2 • x` is an optimal transport map from `μ`
to `μ.map T` for the quadratic cost, and `T - id = id ∈ TauCeti.wassersteinTangentSpace μ`. -/
theorem brenierTangent_two_smul_witness :
    let μ := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ (2 : ℝ) • x
    TauCeti.IsKantorovichOptimalTransportMap
      (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ (μ.map T) T ∧
      ∃ hTid : MemLp (fun x ↦ T x - x) 2 μ,
        hTid.toLp (fun x ↦ T x - x) ∈ TauCeti.wassersteinTangentSpace μ := by
  intro μ T
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hμ2 : TauCeti.HasFiniteMoment 2 μ :=
    TauCeti.hasFiniteMoment_iff_memLp_id.2 (TauCeti.Probability.memLp_id_uniformBallMeasure 0 1 2)
  have hT_meas : Measurable T := measurable_const_smul 2
  have hlaw : HasLaw T (μ.map T) μ := ⟨hT_meas.aemeasurable, rfl⟩
  have hν_prob : IsProbabilityMeasure (μ.map T) :=
    hlaw.isProbabilityMeasure_iff.1 inferInstance
  have hν2 : TauCeti.HasFiniteMoment 2 (μ.map T) := by
    refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : EuclideanSpace ℝ (Fin 2))
      (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)) ?_
    rw [ae_map_iff (p := fun y ↦ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2)
        hT_meas.aemeasurable measurableSet_ball]
    refine (TauCeti.Probability.ae_mem_ball_uniformBallMeasure one_pos).mono fun x hx ↦ ?_
    rw [mem_ball_zero_iff] at hx ⊢
    simpa [T, norm_smul] using by linarith
  have hu_conv : Convex ℝ
      {p : EuclideanSpace ℝ (Fin 2) × ℝ | ((‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    have hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) :=
      (convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2
    simpa only [mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hconv
  have hgrad_eq : (∇ fun x : EuclideanSpace ℝ (Fin 2) ↦ ((‖x‖ ^ 2 : ℝ) : EReal).toReal) = T := by
    ext1 x
    change ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x = T x
    simpa [T, div_eq_mul_inv, mul_comm] using TauCeti.gradient_mul_norm_sq_add 2 0 x
  have hopt : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ (μ.map T) T := by
    have hdiff_sq : ∀ x : EuclideanSpace ℝ (Fin 2),
        DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((‖y‖ ^ 2 : ℝ) : EReal).toReal) x :=
      fun x ↦ by
        change DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x
        exact ((contDiff_norm_sq ℝ (n := (⊤ : ℕ∞))).differentiable (by simp)) x
    have hlaw' : HasLaw (∇ fun x : EuclideanSpace ℝ (Fin 2) ↦ ((‖x‖ ^ 2 : ℝ) : EReal).toReal)
        (μ.map T) μ := by
      simpa only [hgrad_eq] using hlaw
    have hopt' := TauCeti.isKantorovichOptimalTransportMap_gradient hμ2.memLp_id hν2.memLp_id
      hu_conv (fun _ ↦ EReal.coe_ne_bot _)
      (Eventually.of_forall fun x ↦ ⟨EReal.coe_ne_top _, hdiff_sq x⟩) hlaw'
    simpa only [hgrad_eq] using hopt'
  exact ⟨hopt, sub_id_mem_wassersteinTangentSpace_of_isKantorovichOptimalTransportMap
    (TauCeti.Probability.uniformBallMeasure_absolutelyContinuous one_ne_zero) hμ2 hν2 hopt⟩

private noncomputable def rotLin (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

private lemma norm_rotLin (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ‖rotLin θ x‖ = ‖x‖ := by
  have hsq : ‖rotLin θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, rotLin, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 + (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ = 1 * (x 0 ^ 2 + x 1 ^ 2) := by rw [Real.cos_sq_add_sin_sq]
      _ = x 0 ^ 2 + x 1 ^ 2 := one_mul _
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 hsq

private noncomputable def rotIso (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.ofSurjective
    ⟨rotLin θ, norm_rotLin θ⟩
    (fun y ↦ ⟨rotLin (-θ) y, by
      ext i
      have hcs := Real.cos_sq_add_sin_sq θ
      fin_cases i
      · simp only [LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rotLin,
          Real.cos_neg, Real.sin_neg, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue]
        change Real.cos θ * (Real.cos θ * y 0 - -Real.sin θ * y 1) -
            Real.sin θ * (-Real.sin θ * y 0 + Real.cos θ * y 1) = y 0
        calc Real.cos θ * (Real.cos θ * y 0 - -Real.sin θ * y 1) -
              Real.sin θ * (-Real.sin θ * y 0 + Real.cos θ * y 1)
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * y 0 := by ring
          _ = y 0 := by rw [hcs, one_mul]
      · simp only [LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rotLin,
          Real.cos_neg, Real.sin_neg, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue]
        change Real.sin θ * (Real.cos θ * y 0 - -Real.sin θ * y 1) +
            Real.cos θ * (-Real.sin θ * y 0 + Real.cos θ * y 1) = y 1
        calc Real.sin θ * (Real.cos θ * y 0 - -Real.sin θ * y 1) +
              Real.cos θ * (-Real.sin θ * y 0 + Real.cos θ * y 1)
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * y 1 := by ring
          _ = y 1 := by rw [hcs, one_mul]⟩)

private lemma rotIso_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotIso θ x = !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1] :=
  rfl

/-- The `90°` counterclockwise rotation `x ↦ (-x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def rot90 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  rotIso (Real.pi / 2)

theorem rot90_apply (x : EuclideanSpace ℝ (Fin 2)) : rot90 x = !₂[-x 1, x 0] := by
  ext i
  fin_cases i <;> simp [rot90, rotIso_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma rotIso_eq_smul_add_smul (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotIso θ x = Real.cos θ • x + Real.sin θ • rot90 x := by
  ext i
  fin_cases i <;> simp [rotIso_apply, rot90_apply] <;> ring

private lemma measurePreserving_rotIso (θ : ℝ) :
    MeasurePreserving (rotIso θ)
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨(rotIso θ).continuous.measurable, by simpa using (rotIso θ).map_uniformBallMeasure 0 1⟩

/-- **Sharpness counterexample (rotation itself).** On `EuclideanSpace ℝ (Fin 2)` with
`TauCeti.Probability.uniformBallMeasure 0 1`, the `90°` rotation `rot90` is a measure-preserving
linear isometry (`HasLaw rot90 μ μ`), yet `rot90 ∉ TauCeti.wassersteinTangentSpace μ`. -/
theorem not_mem_wassersteinTangentSpace_rot90 :
    HasLaw (rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ∃ hR : MemLp (rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
          (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1),
        hR.toLp (rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∉
          TauCeti.wassersteinTangentSpace
            (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let μ := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hmp : MeasurePreserving
      (rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) μ μ := by
    change MeasurePreserving (rotIso (Real.pi / 2)) μ μ
    exact measurePreserving_rotIso (Real.pi / 2)
  have hlaw : HasLaw (rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) μ μ :=
    ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
  have hR : MemLp (rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 μ := by
    refine MemLp.of_bound hmp.measurable.aestronglyMeasurable 1 ?_
    refine (TauCeti.Probability.ae_mem_ball_uniformBallMeasure one_pos).mono fun x hx ↦ ?_
    rw [LinearIsometryEquiv.norm_map]
    exact (mem_ball_zero_iff.1 hx).le
  refine ⟨hlaw, hR, fun hmem ↦ ?_⟩
  have horth : hR.toLp (rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∈
      (TauCeti.wassersteinTangentSpace μ)ᗮ := by
    rw [TauCeti.mem_orthogonal_wassersteinTangentSpace_iff]
    intro φ hφ hφc
    have hcont_φ : Continuous φ := hφ.continuous
    have hconst (θ : ℝ) : ∫ x, φ (rotIso θ x) ∂μ = ∫ x, φ x ∂μ := by
      rw [← integral_map (rotIso θ).continuous.aemeasurable hcont_φ.aestronglyMeasurable,
        (measurePreserving_rotIso θ).map_eq]
    obtain ⟨M, hM⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (hφc.fderiv ℝ)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hderiv_at (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
        HasDerivAt (fun t ↦ φ (rotIso t x))
          (fderiv ℝ φ (rotIso θ x) (rotIso θ (rot90 x))) θ := by
      have hrot_d : HasDerivAt (fun t ↦ rotIso t x) (rotIso θ (rot90 x)) θ := by
        have hfun : (fun t ↦ rotIso t x) = fun t ↦ Real.cos t • x + Real.sin t • rot90 x := by
          ext t i
          rw [rotIso_eq_smul_add_smul t x]
        have hval : (-Real.sin θ) • x + Real.cos θ • rot90 x = rotIso θ (rot90 x) := by
          ext i
          fin_cases i
          · simp [rotIso_apply, rot90_apply]; ring
          · simp [rotIso_apply, rot90_apply]
        rw [hfun, ← hval]
        convert ((Real.hasDerivAt_cos θ).smul_const x).add
          ((Real.hasDerivAt_sin θ).smul_const (rot90 x)) using 1
      exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hrot_d
    have hbound : ∀ᵐ x ∂μ, ∀ θ ∈ ball (0 : ℝ) 1,
        ‖fderiv ℝ φ (rotIso θ x) (rotIso θ (rot90 x))‖ ≤ M := by
      refine (TauCeti.Probability.ae_mem_ball_uniformBallMeasure one_pos).mono fun x hx θ _ ↦ ?_
      refine ((fderiv ℝ φ (rotIso θ x)).le_opNorm _).trans ?_
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      exact (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)).trans
        (mul_le_of_le_one_right hM0 (mem_ball_zero_iff.1 hx).le)
    have hF_meas : ∀ᶠ θ in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun x ↦ φ (rotIso θ x)) μ :=
      Eventually.of_forall fun θ ↦ (hcont_φ.comp (rotIso θ).continuous).aestronglyMeasurable
    have hF_int : Integrable (fun x ↦ φ (rotIso 0 x)) μ :=
      (hcont_φ.comp (rotIso 0).continuous).integrable_of_hasCompactSupport
        ((hφc.comp_homeomorph (rotIso 0).toHomeomorph))
    have hF'_meas : AEStronglyMeasurable
        (fun x ↦ fderiv ℝ φ (rotIso 0 x) (rotIso 0 (rot90 x))) μ :=
      (((hφ.continuous_fderiv (by simp)).comp (rotIso 0).continuous).clm_apply
        ((rotIso 0).continuous.comp rot90.continuous)).aestronglyMeasurable
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 one_pos)
      hF_meas hF_int hF'_meas hbound (integrable_const M)
      (Eventually.of_forall fun x θ _ ↦ hderiv_at x θ)).2
    have hd0 : HasDerivAt (fun θ : ℝ ↦ ∫ x, φ (rotIso θ x) ∂μ) 0 0 := by
      simpa only [hconst] using hasDerivAt_const (0 : ℝ) (∫ x, φ x ∂μ)
    have heq0 : ∫ x, fderiv ℝ φ (rotIso 0 x) (rotIso 0 (rot90 x)) ∂μ = 0 := hd.unique hd0
    have hrot0 (x : EuclideanSpace ℝ (Fin 2)) : rotIso 0 x = x := by
      ext i
      fin_cases i <;> simp [rotIso_apply]
    simp_rw [hrot0] at heq0
    rw [← heq0]
    refine integral_congr_ae (hR.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
  have hzero : hR.toLp (rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = 0 := by
    have h0 : ⟪hR.toLp (rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        hR.toLp (rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1 horth _ hmem
    exact inner_self_eq_zero.1 h0
  have hae : (rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μ] 0 := by
    have h1 := hR.coeFn_toLp
    have h2 := Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 μ
    filter_upwards [h1, h2] with x hx1 hx2
    rw [← hx1, hzero, hx2, Pi.zero_apply]
  have hnull : μ {0} = 0 := by
    apply TauCeti.Probability.uniformBallMeasure_absolutelyContinuous one_ne_zero
    simp
  have hne_zero : ∀ᵐ x ∂μ, x ≠ 0 := ae_iff.2 (by simpa using hnull)
  have hcontr : ∀ᵐ x ∂μ, False := by
    filter_upwards [hae, hne_zero] with x hx hx0
    have hnorm : ‖x‖ = 0 := by
      rw [← LinearIsometryEquiv.norm_map rot90 x, hx, Pi.zero_apply, norm_zero]
    exact hx0 (norm_eq_zero.1 hnorm)
  exact False.elim (Filter.Eventually.exists hcontr).choose_spec

/-- **Sharpness counterexample (displacement).** On `EuclideanSpace ℝ (Fin 2)` with
`TauCeti.Probability.uniformBallMeasure 0 1`, the measure-preserving `90°` rotation `rot90` fails
`rot90 - id ∈ TauCeti.wassersteinTangentSpace μ`, showing that optimality cannot be omitted from
Ambrosio–Gigli–Savaré Proposition 8.5.2. -/
theorem not_sub_id_mem_wassersteinTangentSpace_rot90 :
    HasLaw (rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ∃ hRid : MemLp (fun x ↦ rot90 x - x) 2
          (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1),
        hRid.toLp (fun x ↦ rot90 x - x) ∉
          TauCeti.wassersteinTangentSpace
            (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let μ := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1
  obtain ⟨hlaw, hR, hnot⟩ := not_mem_wassersteinTangentSpace_rot90
  have hid_lp : MemLp id 2 μ := TauCeti.Probability.memLp_id_uniformBallMeasure 0 1 2
  have hid_tan : hid_lp.toLp id ∈ TauCeti.wassersteinTangentSpace μ :=
    id_mem_wassersteinTangentSpace hid_lp
  have hRid : MemLp (fun x ↦ rot90 x - x) 2 μ := hR.sub hid_lp
  refine ⟨hlaw, hRid, fun hmem ↦ hnot ?_⟩
  have heq : hR.toLp (rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      hRid.toLp (fun x ↦ rot90 x - x) + hid_lp.toLp id := by
    refine Lp.ext ?_
    filter_upwards [hR.coeFn_toLp,
      Lp.coeFn_add (hRid.toLp (fun x ↦ rot90 x - x)) (hid_lp.toLp id),
      hRid.coeFn_toLp, hid_lp.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, id_eq, sub_add_cancel]
  rw [heq]
  exact (TauCeti.wassersteinTangentSpace μ).add_mem hmem hid_tan

end Witnesses

end MeasureTheory
