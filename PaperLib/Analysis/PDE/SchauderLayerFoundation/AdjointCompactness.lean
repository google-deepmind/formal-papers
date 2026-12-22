/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs
public import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularOps
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ChartSurfaceIntegration
import PaperLib.Analysis.PDE.SchauderLayerFoundation.EpigraphDivergence
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularKernels
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Compactness and Fredholm Theory for the Adjoint Double-Layer Operator

Abstract compactness criterion via compact interpolation estimates, quantitative
`C^{0,α} → C⁰` Hölder interpolation for `W^*_{∂Ω}`, compactness of
`W^*_{∂Ω} : C^{0,α}(∂Ω) →L[ℝ] C^{0,α}(∂Ω)` on bounded `C^{1,α}` domains
(`n ≥ 3`, `0 < α < 1`), and Fredholm property of index `0` for `c • id + τ • W^*_{∂Ω}`
(`c ≠ 0`) under standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.isCompactOperator_of_le_eps_add_compact`: abstract
  compactness criterion via `ε`-interpolation against a compact operator.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.exists_adjointDoubleLayerOp_holder_interp`:
  quantitative
  `C^{0,α} → C⁰` interpolation estimate for `W^*_{∂Ω}`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.isCompactOperator_adjointDoubleLayerCLM`:
  compactness of
  `W^*_{∂Ω}` on `C^{0,α}(∂Ω)`.
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.isFredholm_halfId_add_smul_adjointDoubleLayerCLM`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.isFredholm_halfId_add_adjointDoubleLayerCLM`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.isFredholm_negHalfId_add_adjointDoubleLayerCLM`,
  `PaperLib.Analysis.PDE.SchauderLayerFoundation.isFredholm_halfId_sub_adjointDoubleLayerCLM`:
  Fredholm
  index-zero property for `c • id + τ • W^*_{∂Ω}` (`c ≠ 0`).

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., 1995, Ch. 3.
* D. Colton and R. Kress, *Integral Equation Methods in Scattering Theory*, SIAM, 2013, Ch. 2.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open HolderPotential (doubleLayerAdjointBoundaryOp extFrontierFun laplaceFundamentalSolution)
open TauCeti (HolderSpace)
open TauCeti.PDE (IsBoundedCkHolderDomain c1OutwardNormal euclideanSurfaceMeasure)
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

section AbstractCompactCriterion

/-- **Compactness via `ε`-interpolation against a compact operator**: if `K : E →L[𝕜] G` is
compact and `‖T x‖ ≤ ε * ‖x‖ + C * ‖K x‖` holds for every `ε > 0` with a constant `C ≥ 0`
depending on `ε`, then `T : E →L[𝕜] F` is a compact operator whenever `F` is complete. -/
theorem isCompactOperator_of_le_eps_add_compact {𝕜 E F G : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (T : E →L[𝕜] F) (K : E →L[𝕜] G) (hK : IsCompactOperator K)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖T x‖ ≤ ε * ‖x‖ + C * ‖K x‖) :
    IsCompactOperator T := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : E →ₗ[𝕜] F) one_pos).mpr ?_
  have hK_tb : TotallyBounded ((K : E →ₗ[𝕜] G) '' Metric.closedBall 0 1) := by
    obtain ⟨M, hM, hKM⟩ := hK.image_closedBall_subset_compact (𝕜₁ := 𝕜) 1
    exact hM.totallyBounded.subset hKM
  have hT_tb : TotallyBounded ((T : E →ₗ[𝕜] F) '' Metric.closedBall 0 1) := by
    rw [Metric.totallyBounded_iff]
    intro r hr
    obtain ⟨C, hC, hbd⟩ := hT (r / 8) (by positivity)
    set δ : ℝ := r / (4 * (C + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨s, hs_sub, hs_fin, hcover⟩ := Metric.finite_approx_of_totallyBounded hK_tb δ hδ
    have : Finite s := hs_fin.to_subtype
    classical
    let xOf : s → E := fun y ↦ Classical.choose (hs_sub y.property)
    have hxOf_ball : ∀ y : s, xOf y ∈ Metric.closedBall (0 : E) 1 :=
      fun y ↦ (Classical.choose_spec (hs_sub y.property)).1
    have hxOf_eq : ∀ y : s, K (xOf y) = y.val :=
      fun y ↦ (Classical.choose_spec (hs_sub y.property)).2
    refine ⟨Set.range (fun y : s ↦ T (xOf y)), Set.finite_range _, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover ⟨x, hx, rfl⟩)
    let ys : s := ⟨y, hy⟩
    refine Set.mem_iUnion₂.mpr ⟨T (xOf ys), Set.mem_range_self ys, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖T x - T (xOf ys)‖ < r
    rw [← map_sub]
    have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hxi_norm : ‖xOf ys‖ ≤ 1 := mem_closedBall_zero_iff.mp (hxOf_ball ys)
    have hdiff_norm : ‖x - xOf ys‖ ≤ 2 := (norm_sub_le x (xOf ys)).trans (by linarith)
    have hK_dist : ‖K (x - xOf ys)‖ < δ := by
      rw [map_sub, hxOf_eq ys, ← dist_eq_norm]
      exact Metric.mem_ball.mp hxy
    have h1 : (r / 8) * ‖x - xOf ys‖ ≤ r / 4 := by nlinarith
    have h2 : C * ‖K (x - xOf ys)‖ ≤ (C + 1) * δ :=
      mul_le_mul (by linarith) hK_dist.le (norm_nonneg _) (by positivity)
    have h3 : (C + 1) * δ = r / 4 := by
      dsimp only [δ]
      have hC1 : C + 1 ≠ 0 := by positivity
      field_simp [hC1]
    exact ((hbd (x - xOf ys)).trans (add_le_add h1 (h2.trans_eq h3))).trans_lt (by linarith)
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨hT_tb.closure, isClosed_closure.isComplete⟩

end AbstractCompactCriterion

section AdjointInterpolation

private lemma coe_le_one_of_ckDomain {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) : (α : ℝ) ≤ 1 := by
  obtain ⟨_, _, _, _, _, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ
  exact (MeasureTheory.hasCkHolderBoundary_iff.mp hck).2.2.2.1

private def kernelConst (n : ℕ) : ℝ :=
  ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹

private lemma kernelConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < kernelConst n :=
  inv_pos.mpr (mul_pos (by exact_mod_cast hn) (TauCeti.volume_real_unitBall_pos n))

private lemma rpow_div_two_nat_le {r x p : ℝ} {k : ℕ} (hr : 0 < r) (hp : p ≤ 0)
    (hx : r / 2 ≤ x) (hpk : -p = k) : x ^ p ≤ (2 : ℝ) ^ k * r ^ p :=
  (Real.rpow_le_rpow_of_nonpos (half_pos hr) hx hp).trans_eq (by
    rw [Real.div_rpow hr.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, hpk,
      Real.rpow_natCast, mul_comm])

private lemma rpow_mul_rpow_eq {x a b c : ℝ} (hx : 0 < x) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← Real.rpow_add hx, h]

private lemma rpow_one_sub_mul_pow_sub_one {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    r ^ (1 - (n : ℝ)) * r ^ (n - 1) = 1 := by
  rw [← Real.rpow_natCast r (n - 1),
    show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by simpa using Nat.cast_sub hn,
    rpow_mul_rpow_eq hr (by ring : (1 - (n : ℝ)) + ((n : ℝ) - 1) = 0), Real.rpow_zero]

private lemma integrableOn_fderiv_laplaceFundamentalSolution_compl_ball {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y))
      (Metric.ball x r)ᶜ (euclideanSurfaceMeasure Ω) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  refine IntegrableOn.of_bound (measure_lt_top _ _) (by
    rw [show (fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x - y)) =
        fun y ↦ (kernelConst n * ‖x - y‖ ^ (-(n : ℝ))) • innerSL ℝ (x - y) from
      funext fun y ↦ HolderPotential.fderiv_laplaceFundamentalSolution (by omega : n ≠ 2) (x - y)]
    exact (((measurable_const.mul ((continuous_const.sub
      continuous_id).norm.measurable.pow_const _)).smul
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.comp
        (continuous_const.sub continuous_id)).measurable)).aestronglyMeasurable)
    (kernelConst n * r ^ (1 - (n : ℝ))) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy
  rw [HolderPotential.norm_fderiv_laplaceFundamentalSolution (by omega : n ≠ 2)
    (norm_pos_iff.mp (lt_of_lt_of_le hr hy))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hy
    (by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith))
    (kernelConst_pos (by omega : 1 ≤ n)).le

private lemma adjoint_compl_D1_bound {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 3 ≤ n) (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {C_adj_d : ℝ} (hC_adj_d : 0 ≤ C_adj_d)
    (hadj_diff : ∀ x₁ ∈ frontier Ω, ∀ x₂ ∈ frontier Ω, ∀ y ∈ frontier Ω,
      2 * ‖x₁ - x₂‖ ≤ ‖x₂ - y‖ →
        |fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y)
            (c1OutwardNormal (by omega : 0 < n) Ω x₁) -
          fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y)
            (c1OutwardNormal (by omega : 0 < n) Ω x₂)| ≤
          C_adj_d * (‖x₁ - x₂‖ ^ (α : ℝ) * ‖x₂ - y‖ ^ (1 - (n : ℝ)) +
            ‖x₁ - x₂‖ * ‖x₂ - y‖ ^ ((α : ℝ) - (n : ℝ))))
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ frontier Ω) (hx₂ : x₂ ∈ frontier Ω)
    {η : ℝ} (hη : 0 < η) (hd_pos : 0 < ‖x₁ - x₂‖) (hd_lt : 2 * ‖x₁ - x₂‖ < η)
    {D₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hD₁_int : IntegrableOn D₁ (Metric.ball x₂ η)ᶜ (euclideanSurfaceMeasure Ω))
    {μext : EuclideanSpace ℝ (Fin n) → ℝ} {μ₀ M₀ : ℝ}
    (hM₀ : 0 ≤ M₀)
    (hD₁_eq : ∀ y, D₁ y = (fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y)
        (c1OutwardNormal (by omega : 0 < n) Ω x₁) -
      fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y)
        (c1OutwardNormal (by omega : 0 < n) Ω x₂)) * (μext y - μ₀))
    (hμ_two : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μext y - μ₀| ≤ 2 * M₀) :
    |∫ y in (Metric.ball x₂ η)ᶜ, D₁ y ∂(euclideanSurfaceMeasure Ω)| ≤
      4 * C_adj_d * η ^ (1 - (n : ℝ)) *
        ((euclideanSurfaceMeasure Ω) Set.univ).toReal * M₀ * ‖x₁ - x₂‖ ^ (α : ℝ) := by
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  let d := ‖x₁ - x₂‖
  have hd_le_η : d ≤ η := by dsimp [d]; linarith
  have h_ae : ∀ᵐ y ∂((euclideanSurfaceMeasure Ω).restrict (Metric.ball x₂ η)ᶜ),
      |D₁ y| ≤ 4 * C_adj_d * η ^ (1 - (n : ℝ)) * M₀ * d ^ (α : ℝ) := by
    rw [ae_restrict_iff' measurableSet_ball.compl]
    filter_upwards [ae_surface_of_frontier fun _ h ↦ h, hμ_two] with y hy hμy hy_c
    rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev y x₂] at hy_c
    have h2d : 2 * d ≤ ‖x₂ - y‖ := hd_lt.le.trans hy_c
    have hker := hadj_diff x₁ hx₁ x₂ hx₂ y hy h2d
    have hpow1 : ‖x₂ - y‖ ^ (1 - (n : ℝ)) ≤ η ^ (1 - (n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hη hy_c (by linarith)
    have hpow2 : ‖x₂ - y‖ ^ ((α : ℝ) - (n : ℝ)) ≤ η ^ ((α : ℝ) - (n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hη hy_c (by linarith)
    have hd_split : d = d ^ (α : ℝ) * d ^ (1 - (α : ℝ)) := by
      dsimp only [d]
      rw [← Real.rpow_add hd_pos, add_sub_cancel, Real.rpow_one]
    have hd_pow : d ^ (1 - (α : ℝ)) ≤ η ^ (1 - (α : ℝ)) :=
      Real.rpow_le_rpow hd_pos.le hd_le_η (by linarith)
    have hη_mul : η ^ (1 - (α : ℝ)) * η ^ ((α : ℝ) - (n : ℝ)) = η ^ (1 - (n : ℝ)) :=
      rpow_mul_rpow_eq hη (by ring)
    have ht1 : d ^ (α : ℝ) * ‖x₂ - y‖ ^ (1 - (n : ℝ)) ≤ d ^ (α : ℝ) * η ^ (1 - (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow1 (Real.rpow_nonneg hd_pos.le _)
    have ht2 : d * ‖x₂ - y‖ ^ ((α : ℝ) - (n : ℝ)) ≤ d ^ (α : ℝ) * η ^ (1 - (n : ℝ)) := by
      calc d * ‖x₂ - y‖ ^ ((α : ℝ) - (n : ℝ))
          = d ^ (α : ℝ) * d ^ (1 - (α : ℝ)) * ‖x₂ - y‖ ^ ((α : ℝ) - (n : ℝ)) := by
              conv_lhs => rw [hd_split]
        _ = d ^ (α : ℝ) * (d ^ (1 - (α : ℝ)) * ‖x₂ - y‖ ^ ((α : ℝ) - (n : ℝ))) := by ring
        _ ≤ d ^ (α : ℝ) * (η ^ (1 - (α : ℝ)) * η ^ ((α : ℝ) - (n : ℝ))) := by gcongr
        _ = d ^ (α : ℝ) * η ^ (1 - (n : ℝ)) := by rw [hη_mul]
    have hker_le : |fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y)
          (c1OutwardNormal (by omega : 0 < n) Ω x₁) -
        fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y)
          (c1OutwardNormal (by omega : 0 < n) Ω x₂)| ≤
        2 * C_adj_d * η ^ (1 - (n : ℝ)) * d ^ (α : ℝ) :=
      hker.trans ((mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC_adj_d).trans_eq (by ring))
    rw [hD₁_eq y, abs_mul]
    exact (mul_le_mul hker_le hμy (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (abs_setIntegral_le_of_ae_le_const (Set.subset_univ _) hD₁_int
    (by positivity) h_ae le_rfl).trans_eq (by ring)

private lemma adjoint_ball_D1_bound {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    {C_d2 C_loc C_ext : ℝ} {K_ν : ℝ≥0}
    (hC_d2 : 0 ≤ C_d2)
    (hfderiv_diff : ∀ x₁ ∈ frontier Ω, ∀ x₂ ∈ frontier Ω, ∀ y ∈ frontier Ω,
      2 * ‖x₁ - x₂‖ ≤ ‖x₂ - y‖ →
        |fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y)
            (c1OutwardNormal (by omega : 0 < n) Ω x₂) -
          fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y)
            (c1OutwardNormal (by omega : 0 < n) Ω x₂)| ≤
          C_d2 * ‖x₁ - x₂‖ * ‖x₂ - y‖ ^ ((α : ℝ) - (n : ℝ)))
    (hK_ν : HolderOnWith K_ν α (c1OutwardNormal (by omega : 0 < n) Ω) (frontier Ω))
    (hball_int : ∀ x : EuclideanSpace ℝ (Fin n), ∀ {δ : ℝ}, 0 < δ →
      IntegrableOn (fun y ↦ ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ)))) (Metric.ball x δ)
        (euclideanSurfaceMeasure Ω) ∧
      ∫ y in Metric.ball x δ, ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) ∂(euclideanSurfaceMeasure Ω) ≤
        C_loc * δ ^ ((n : ℝ) - 1 - ((n : ℝ) - 1 - (α : ℝ))))
    (hext_int : ∀ x : EuclideanSpace ℝ (Fin n), ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ ‖x - y‖ ^ (-((n : ℝ) - (α : ℝ)))) (Metric.ball x r)ᶜ
        (euclideanSurfaceMeasure Ω) ∧
      ∫ y in (Metric.ball x r)ᶜ, ‖x - y‖ ^ (-((n : ℝ) - (α : ℝ))) ∂(euclideanSurfaceMeasure Ω) ≤
        C_ext * r ^ ((n : ℝ) - 1 - ((n : ℝ) - (α : ℝ))))
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ frontier Ω) (hx₂ : x₂ ∈ frontier Ω)
    {η : ℝ} (hη : 0 < η) (hd_pos : 0 < ‖x₁ - x₂‖)
    {D₂ D₃ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hint_D2 : IntegrableOn D₂ (Metric.ball x₂ (2 * ‖x₁ - x₂‖))ᶜ (euclideanSurfaceMeasure Ω))
    (hint_D3 : IntegrableOn D₃ (Metric.ball x₂ (2 * ‖x₁ - x₂‖))ᶜ (euclideanSurfaceMeasure Ω))
    (hD2_eq : ∀ y, D₂ y = fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y)
      (c1OutwardNormal (by omega : 0 < n) Ω x₁ - c1OutwardNormal (by omega : 0 < n) Ω x₂))
    (hD3_eq : ∀ y, D₃ y = fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y)
        (c1OutwardNormal (by omega : 0 < n) Ω x₂) -
      fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y)
        (c1OutwardNormal (by omega : 0 < n) Ω x₂))
    {μext : EuclideanSpace ℝ (Fin n) → ℝ} (hμ_meas : AEStronglyMeasurable μext
      (euclideanSurfaceMeasure Ω))
    {μ₀ M₀ M_hol : ℝ} (hM₀ : 0 ≤ M₀) (hM_hol : 0 ≤ M_hol)
    (hμ_hold : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μext y - μ₀| ≤ M_hol * ‖x₂ - y‖ ^ (α : ℝ))
    (hμ_two : ∀ᵐ y ∂(euclideanSurfaceMeasure Ω), |μext y - μ₀| ≤ 2 * M₀) :
    |∫ y in Metric.ball x₂ η ∩ (Metric.ball x₂ (2 * ‖x₁ - x₂‖))ᶜ,
        (D₂ y + D₃ y) * (μext y - μ₀) ∂(euclideanSurfaceMeasure Ω)| ≤
      (kernelConst n * (2 : ℝ) ^ (n - 1) * (K_ν : ℝ) * C_loc * η ^ (α : ℝ) * M_hol +
        2 * C_d2 * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1) * M₀) * ‖x₁ - x₂‖ ^ (α : ℝ) := by
  let σ := euclideanSurfaceMeasure Ω
  let d := ‖x₁ - x₂‖
  let S := (Metric.ball x₂ (2 * d))ᶜ
  let A := Metric.ball x₂ η ∩ S
  let Da := fun y ↦ D₂ y * (μext y - μ₀)
  let Db := fun y ↦ D₃ y * (μext y - μ₀)
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hc_n := kernelConst_pos (by omega : 1 ≤ n)
  have hν_diff : ‖c1OutwardNormal (by omega : 0 < n) Ω x₁ -
      c1OutwardNormal (by omega : 0 < n) Ω x₂‖ ≤ (K_ν : ℝ) * d ^ (α : ℝ) := by
    have h := hK_ν.dist_le hx₁ hx₂
    rwa [dist_eq_norm, dist_eq_norm] at h
  have hμ_sub_m : AEStronglyMeasurable (fun y ↦ μext y - μ₀) σ :=
    hμ_meas.sub aestronglyMeasurable_const
  have hDa_pt : ∀ᵐ y ∂(σ.restrict A),
      |Da y| ≤ kernelConst n * (2 : ℝ) ^ (n - 1) * (K_ν : ℝ) * M_hol * d ^ (α : ℝ) *
        ‖x₂ - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) := by
    rw [ae_restrict_iff' (measurableSet_ball.inter measurableSet_ball.compl)]
    filter_upwards [hμ_hold] with y hμy hyA
    have hyS : 2 * d ≤ ‖x₂ - y‖ := by
      have h := hyA.2
      rwa [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at h
    have hpos : 0 < ‖x₂ - y‖ := lt_of_lt_of_le (by positivity) hyS
    have hlow : ‖x₂ - y‖ / 2 ≤ ‖x₁ - y‖ := by
      have htri := norm_add_le (x₂ - x₁) (x₁ - y)
      rw [sub_add_sub_cancel, norm_sub_rev x₂ x₁] at htri
      dsimp only [d] at hyS; linarith
    have hx1y_ne : x₁ - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hpos) hlow)
    have hpow := rpow_div_two_nat_le (k := n - 1) hpos (by linarith : 1 - (n : ℝ) ≤ 0) hlow
      (by rw [neg_sub]; simpa using (Nat.cast_sub (by omega : 1 ≤ n)).symm)
    have hD2_bd : |D₂ y| ≤ kernelConst n * (2 : ℝ) ^ (n - 1) * (K_ν : ℝ) *
        d ^ (α : ℝ) * ‖x₂ - y‖ ^ (1 - (n : ℝ)) := by
      rw [hD2_eq y, ← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [HolderPotential.norm_fderiv_laplaceFundamentalSolution (by omega : n ≠ 2) hx1y_ne]
      change (kernelConst n * ‖x₁ - y‖ ^ (1 - (n : ℝ))) * _ ≤ _
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow hc_n.le) hν_diff (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hpow_add := rpow_mul_rpow_eq hpos
      (show (1 - (n : ℝ)) + (α : ℝ) = -((n : ℝ) - 1 - (α : ℝ)) by ring)
    rw [abs_mul]
    exact (mul_le_mul hD2_bd hμy (abs_nonneg _) (by positivity)).trans_eq (by
      linear_combination (kernelConst n * (2 : ℝ) ^ (n - 1) * (K_ν : ℝ) * M_hol *
        d ^ (α : ℝ)) * hpow_add)
  have hDb_pt : ∀ᵐ y ∂(σ.restrict A),
      |Db y| ≤ 2 * C_d2 * M₀ * d * ‖x₂ - y‖ ^ (-((n : ℝ) - (α : ℝ))) := by
    rw [ae_restrict_iff' (measurableSet_ball.inter measurableSet_ball.compl)]
    filter_upwards [ae_surface_of_frontier fun _ h ↦ h, hμ_two] with y hy hμy hyA
    have hyS : 2 * d ≤ ‖x₂ - y‖ := by
      have h := hyA.2
      rwa [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at h
    rw [abs_mul, hD3_eq y, show -((n : ℝ) - (α : ℝ)) = (α : ℝ) - (n : ℝ) by ring]
    exact (mul_le_mul (hfderiv_diff x₁ hx₁ x₂ hx₂ y hy hyS) hμy (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hint_Da : IntegrableOn Da A σ :=
    Integrable.mono' (((hball_int x₂ hη).1.mono_set Set.inter_subset_left).const_mul
      (kernelConst n * (2 : ℝ) ^ (n - 1) * (K_ν : ℝ) * M_hol * d ^ (α : ℝ)))
      ((hint_D2.mono_set Set.inter_subset_right).1.mul hμ_sub_m.restrict)
      (hDa_pt.mono fun y hy ↦ by
        simpa only [Real.norm_eq_abs,
          Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))]
          using hy)
  have hint_Db : IntegrableOn Db A σ :=
    Integrable.mono' (((hext_int x₂ (by positivity : 0 < 2 * d)).1.mono_set
      Set.inter_subset_right).const_mul (2 * C_d2 * M₀ * d))
      ((hint_D3.mono_set Set.inter_subset_right).1.mul hμ_sub_m.restrict)
      (hDb_pt.mono fun y hy ↦ by
        simpa only [Real.norm_eq_abs,
          Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))]
          using hy)
  have hDa_bd : |∫ y in A, Da y ∂σ| ≤
      kernelConst n * (2 : ℝ) ^ (n - 1) * (K_ν : ℝ) * C_loc * η ^ (α : ℝ) *
        M_hol * d ^ (α : ℝ) := by
    have hT_le : ∫ y in Metric.ball x₂ η, ‖x₂ - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) ∂σ ≤
        C_loc * η ^ (α : ℝ) := by
      have h := (hball_int x₂ hη).2
      rw [show (n : ℝ) - 1 - ((n : ℝ) - 1 - (α : ℝ)) = (α : ℝ) by ring] at h
      exact h
    have hba := abs_setIntegral_mono_rpow (M_T := C_loc * η ^ (α : ℝ))
      (by positivity : 0 ≤ kernelConst n * (2 : ℝ) ^ (n - 1) * (K_ν : ℝ) * M_hol * d ^ (α : ℝ))
      Set.inter_subset_left (hball_int x₂ hη).1 hT_le hint_Da hDa_pt
    exact hba.trans_eq (by ring)
  have hDb_bd : |∫ y in A, Db y ∂σ| ≤
      2 * C_d2 * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1) * M₀ * d ^ (α : ℝ) := by
    have hbb := abs_setIntegral_mono_rpow (by positivity : 0 ≤ 2 * C_d2 * M₀ * d)
      Set.inter_subset_right (hext_int x₂ (by positivity : 0 < 2 * d)).1
      (hext_int x₂ (by positivity : 0 < 2 * d)).2 hint_Db hDb_pt
    rw [show (n : ℝ) - 1 - ((n : ℝ) - (α : ℝ)) = (α : ℝ) - 1 by ring,
      Real.mul_rpow two_pos.le hd_pos.le] at hbb
    have hdp := rpow_mul_rpow_eq hd_pos (show (1 : ℝ) + ((α : ℝ) - 1) = (α : ℝ) by ring)
    rw [Real.rpow_one] at hdp
    exact hbb.trans_eq (by
      linear_combination (2 * C_d2 * M₀ * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1)) * hdp)
  have hadd_eq : ∫ y in A, (D₂ y + D₃ y) * (μext y - μ₀) ∂σ =
      ∫ y in A, Da y ∂σ + ∫ y in A, Db y ∂σ := by
    rw [← integral_add hint_Da hint_Db]
    refine setIntegral_congr_fun (measurableSet_ball.inter measurableSet_ball.compl)
      fun y _ ↦ ?_
    dsimp only [Da, Db]; ring
  rw [hadd_eq]
  exact (abs_add_le _ _).trans ((add_le_add hDa_bd hDb_bd).trans_eq (by ring))

/-- **Quantitative `C^{0,α} → C⁰` interpolation estimate for `W^*_{∂Ω}`**: on any bounded
`C^{1,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`), there exists `C₀ ≥ 0` such that for every
`η > 0` there is `C_η ≥ 0` with `‖W^*_{∂Ω} μ‖_{C^{0,α}} ≤ C₀ η^α ‖μ‖_{C^{0,α}} + C_η ‖μ‖_{C⁰}`
for all `μ ∈ C^{0,α}(∂Ω)`. -/
theorem exists_adjointDoubleLayerOp_holder_interp {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (Wstar : HolderSpace α (frontier Ω) ℝ →L[ℝ] HolderSpace α (frontier Ω) ℝ)
    (hWstar : ∀ μ (z : frontier Ω), Wstar μ z =
      doubleLayerAdjointBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
        (extFrontierFun Ω fun w ↦ μ w) z.val) :
    let : BoundedSpace (frontier Ω) :=
      boundedSpace_induced_iff.mpr (by
        simpa [Subtype.range_coe] using hΩ.isBounded.closure.subset frontier_subset_closure)
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ η : ℝ, 0 < η → ∃ Cη : ℝ, 0 ≤ Cη ∧
      ∀ μ : HolderSpace α (frontier Ω) ℝ,
        ‖Wstar μ‖ ≤ C₀ * η ^ (α : ℝ) * ‖μ‖ +
          Cη * ‖HolderSpace.inclusionL (α := α) (β := 0) (NNReal.coe_le_coe.mp hα₀.le) μ‖ := by
  have : BoundedSpace (frontier Ω) :=
    boundedSpace_induced_iff.mpr (by
      simpa [Subtype.range_coe] using hΩ.isBounded.closure.subset frontier_subset_closure)
  have h3n : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hα_le := coe_le_one_of_ckDomain hΩ
  have hc_n := kernelConst_pos (by omega : 1 ≤ n)
  let ν := c1OutwardNormal (by omega : 0 < n) Ω
  let σ := euclideanSurfaceMeasure Ω
  have := isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedCkHolderDomain hΩ
  obtain ⟨C_k, hC_k, hk_bd⟩ := abs_adjointDoubleLayerKernel_le hn hΩ
  obtain ⟨C_adj_d, hC_adj_d, hadj_diff⟩ :=
    exists_abs_adjointDoubleLayerKernel_sub_le_of_two_mul_le hn hΩ
  obtain ⟨C_d2, hC_d2, hfderiv_diff⟩ :=
    exists_abs_fderiv_laplaceFundamentalSolution_sub_normal_le_of_two_mul_le hn hΩ
  obtain ⟨C_R, hC_R, hriesz⟩ :=
    exists_norm_integral_fderiv_laplaceFundamentalSolution_compl_ball_le hn hα₀ hΩ
  obtain ⟨K_ν, hK_ν⟩ :=
    HolderPotential.holderOnWith_c1OutwardNormal_of_isBoundedCkHolderDomain hα_le hΩ
  obtain ⟨C_σ, _, hσ_ball⟩ := exists_surfaceMeasure_ball_le_of_isBoundedCkHolderDomain hΩ
  obtain ⟨C_loc, _, hball_int⟩ := exists_integral_norm_sub_rpow_neg_ball_le (by omega : 2 ≤ n)
    hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 1 - (α : ℝ)) (by linarith)
  obtain ⟨C_glob, _, hglob_int⟩ := integrable_norm_sub_rpow_neg_surfaceMeasure (by omega : 2 ≤ n)
    hΩ.isBoundedLipschitzDomain (by linarith : 0 ≤ (n : ℝ) - 1 - (α : ℝ)) (by linarith)
  obtain ⟨C_ext, _, hext_int⟩ := exists_integral_norm_sub_rpow_neg_compl_ball_le (by omega : 2 ≤ n)
    hΩ.isBoundedLipschitzDomain (by linarith : (n : ℝ) - 1 < (n : ℝ) - (α : ℝ))
  let C_sup := C_k * C_glob
  let C_ball := C_k * C_loc * ((3 : ℝ) ^ (α : ℝ) + (2 : ℝ) ^ (α : ℝ))
  let C_one := C_d2 * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1) +
    (C_R + kernelConst n * C_σ * (3 : ℝ) ^ (n - 1)) * (K_ν : ℝ)
  let C_in2 := 2 * C_d2 * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1)
  let C₀ := kernelConst n * (2 : ℝ) ^ (n - 1) * (K_ν : ℝ) * C_loc
  refine ⟨C₀, by positivity, fun η hη ↦ ?_⟩
  let C_out := 4 * C_adj_d * η ^ (1 - (n : ℝ)) * (σ Set.univ).toReal
  let C_hol_η := max (2 * C_sup / (η / 2) ^ (α : ℝ)) (C_ball + C_one + C_in2 + C_out)
  refine ⟨C_sup + C_hol_η, by positivity, fun μ ↦ ?_⟩
  let μ0 := HolderSpace.inclusionL (α := α) (β := 0) (NNReal.coe_le_coe.mp hα₀.le) μ
  let M₀ : ℝ := ‖μ0‖
  have hM₀ : 0 ≤ M₀ := norm_nonneg μ0
  have hμ_meas := aestronglyMeasurable_extFrontierFun_of_continuous μ.continuous
  have hμ_pt : ∀ z : frontier Ω, |μ z| ≤ M₀ := fun z ↦ by
    simpa [μ0, M₀, Real.norm_eq_abs,
      HolderSpace.inclusionL_apply] using HolderSpace.norm_apply_le μ0 z
  have hμ_bd : ∀ᵐ y ∂σ, |extFrontierFun Ω (fun w ↦ μ w) y| ≤ M₀ :=
    ae_surface_of_frontier fun y hy ↦ by
      rw [HolderPotential.extFrontierFun_of_mem _ hy]; exact hμ_pt ⟨y, hy⟩
  have hker_pt : ∀ x ∈ frontier Ω, ∀ᵐ y ∂σ,
      |fderiv ℝ (laplaceFundamentalSolution n) (x - y) (ν x) *
          extFrontierFun Ω (fun w ↦ μ w) y| ≤
        (C_k * M₀) * ‖x - y‖ ^ (-((n : ℝ) - 1 - (α : ℝ))) := fun x hx ↦ by
    filter_upwards [hμ_bd, ae_surface_of_frontier fun y hy ↦ hk_bd x hx y hy] with y hμy hky
    rw [abs_mul, show -((n : ℝ) - 1 - (α : ℝ)) = 1 + (α : ℝ) - (n : ℝ) by ring]
    exact (mul_le_mul hky hμy (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hsup : ∀ z : frontier Ω, |Wstar μ z| ≤ C_sup * M₀ := fun z ↦ by
    rw [hWstar, HolderPotential.doubleLayerAdjointBoundaryOp_def, ← setIntegral_univ]
    exact (abs_setIntegral_mono_rpow (M_T := C_glob) (by positivity : 0 ≤ C_k * M₀)
      Set.Subset.rfl (hglob_int z.val).1.integrableOn
      (by rw [setIntegral_univ]; exact (hglob_int z.val).2)
      (integrable_adjointDoubleLayerKernel_mul hn hα₀ hΩ hμ_meas hμ_bd z.property).integrableOn
      (ae_restrict_of_ae (hker_pt z.val z.property))).trans_eq (by dsimp only [C_sup]; ring)
  have hhol : ∀ z₁ z₂ : frontier Ω, |Wstar μ z₁ - Wstar μ z₂| ≤
      (C₀ * η ^ (α : ℝ) * ‖μ‖ + C_hol_η * M₀) * dist z₁ z₂ ^ (α : ℝ) := fun z₁ z₂ ↦ by
    by_cases hx12 : z₁.val = z₂.val
    · have : z₁ = z₂ := Subtype.ext hx12; subst this; simp [Real.zero_rpow hα₀.ne']
    have hd : 0 < ‖z₁.val - z₂.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx12)
    rw [Subtype.dist_eq, dist_eq_norm]
    let x₁ := z₁.val; let x₂ := z₂.val; let d := ‖x₁ - x₂‖
    by_cases hlarge : η ≤ 2 * d
    · have hη_half : (η / 2) ^ (α : ℝ) ≤ d ^ (α : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) α.coe_nonneg
      have hη_pos : 0 < (η / 2) ^ (α : ℝ) := Real.rpow_pos_of_pos (half_pos hη) _
      have hsup_diff : |Wstar μ z₁ - Wstar μ z₂| ≤ 2 * C_sup * M₀ :=
        (abs_sub _ _).trans (by linarith [hsup z₁, hsup z₂])
      have h2C : 2 * C_sup * M₀ = (2 * C_sup / (η / 2) ^ (α : ℝ)) * M₀ * (η / 2) ^ (α : ℝ) := by
        field_simp [hη_pos.ne']
      calc |Wstar μ z₁ - Wstar μ z₂|
          ≤ (2 * C_sup / (η / 2) ^ (α : ℝ)) * M₀ * (η / 2) ^ (α : ℝ) :=
              hsup_diff.trans_eq h2C
        _ ≤ C_hol_η * M₀ * d ^ (α : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hM₀) hη_half
                hη_pos.le (by positivity)
        _ ≤ (C₀ * η ^ (α : ℝ) * ‖μ‖ + C_hol_η * M₀) * d ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
                (Real.rpow_nonneg hd.le _)
    · push Not at hlarge
      let μext := extFrontierFun Ω fun w ↦ μ w; let μ₀ := μ z₂
      let F₁ := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) (ν x₁) * μext y
      let F₂ := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y) (ν x₂) * μext y
      have hint₁ := integrable_adjointDoubleLayerKernel_mul hn hα₀ hΩ hμ_meas hμ_bd z₁.property
      have hint₂ := integrable_adjointDoubleLayerKernel_mul hn hα₀ hΩ hμ_meas hμ_bd z₂.property
      rw [hWstar, hWstar, HolderPotential.doubleLayerAdjointBoundaryOp_def,
        HolderPotential.doubleLayerAdjointBoundaryOp_def]
      change |∫ y, F₁ y ∂σ - ∫ y, F₂ y ∂σ| ≤ _
      rw [← integral_sub hint₁ hint₂, show (fun y ↦ F₁ y - F₂ y) = F₁ - F₂ from rfl,
        ← integral_add_compl (s := Metric.ball x₂ (2 * d)) measurableSet_ball (hint₁.sub hint₂)]
      have hball_bd : |∫ y in Metric.ball x₂ (2 * d), (F₁ - F₂) y ∂σ| ≤
          C_ball * M₀ * d ^ (α : ℝ) :=
        (abs_integral_ball_sub_le_of_rpow_le hball_int (by positivity : 0 ≤ C_k * M₀) hd hint₁
          hint₂ (hker_pt x₁ z₁.property) (hker_pt x₂ z₂.property)).trans_eq
              (by dsimp only [C_ball]; ring)
      let S := (Metric.ball x₂ (2 * d))ᶜ
      have hS_sub1 : S ⊆ (Metric.ball x₁ d)ᶜ := fun y hy ↦ by
        rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy ⊢
        have := norm_sub_le_norm_sub_add_norm_sub y x₁ x₂
        rw [norm_sub_rev y x₂, norm_sub_rev y x₁] at this; dsimp only [d] at hy ⊢; linarith
      have hS_sub3 : (Metric.ball x₁ (3 * d))ᶜ ⊆ S := fun y hy ↦ by
        rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy ⊢
        have := norm_sub_le_norm_sub_add_norm_sub x₁ x₂ y; dsimp only [d] at hy ⊢; linarith
      have hS_subη : (Metric.ball x₂ η)ᶜ ⊆ S :=
        Set.compl_subset_compl.mpr (Metric.ball_subset_ball hlarge.le)
      let D₁ := fun y ↦ (fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) (ν x₁) -
        fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y) (ν x₂)) * (μext y - μ₀)
      let D₂ := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) (ν x₁ - ν x₂)
      let D₃ := fun y ↦ fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) (ν x₂) -
        fderiv ℝ (laplaceFundamentalSolution n) (x₂ - y) (ν x₂)
      have hint_f1 :=
        (integrableOn_fderiv_laplaceFundamentalSolution_compl_ball hn hΩ x₁ hd).mono_set hS_sub1
      have hint_D2 : IntegrableOn D₂ S σ :=
        (ContinuousLinearMap.apply ℝ ℝ (ν x₁ - ν x₂)).integrable_comp hint_f1
      have hint_f2 := integrable_adjointDoubleLayerKernel_mul hn hα₀ hΩ (μ := fun _ ↦ (1 : ℝ))
        (M := 1) aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by norm_num) z₂.property
      simp only [mul_one] at hint_f2
      have hint_D3 : IntegrableOn D₃ S σ :=
        ((ContinuousLinearMap.apply ℝ ℝ (ν x₂)).integrable_comp hint_f1).sub hint_f2.integrableOn
      have hD1_eq (y : EuclideanSpace ℝ (Fin n)) : F₁ y - F₂ y - μ₀ * D₂ y - μ₀ * D₃ y = D₁ y := by
        dsimp only [D₁, D₂, D₃, F₁, F₂]; rw [map_sub]; ring
      have hint_D1 : IntegrableOn D₁ S σ := (((hint₁.sub hint₂).integrableOn.sub
        (hint_D2.const_mul μ₀)).sub (hint_D3.const_mul μ₀)).congr_fun (fun y _ ↦ hD1_eq y)
        measurableSet_ball.compl
      have hμ_hold : ∀ᵐ y ∂σ, |μext y - μ₀| ≤ ‖μ‖ * ‖x₂ - y‖ ^ (α : ℝ) :=
        ae_surface_of_frontier fun y hy ↦ by
          have h := (HolderSpace.holderWith_nnnorm μ).dist_le ⟨y, hy⟩ z₂
          rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at h
          dsimp only [μext, μ₀, x₂]; rwa [HolderPotential.extFrontierFun_of_mem _ hy]
      have hμ_two : ∀ᵐ y ∂σ, |μext y - μ₀| ≤ 2 * M₀ :=
        ae_surface_of_frontier fun y hy ↦ by
          have := hμ_pt ⟨y, hy⟩
          simpa [μext, HolderPotential.extFrontierFun_of_mem _ hy] using
            (abs_sub _ _).trans (by linarith [hμ_pt z₂] : |μ ⟨y, hy⟩| + |μ₀| ≤ 2 * M₀)
      have hD1_split := integral_add_compl (μ := σ.restrict S) (s := Metric.ball x₂ η)
        measurableSet_ball hint_D1
      rw [Measure.restrict_restrict measurableSet_ball.compl, inter_eq_self_of_subset_left hS_subη,
        Measure.restrict_restrict measurableSet_ball] at hD1_split
      have hD1_compl :=
          adjoint_compl_D1_bound hn hα₁ hΩ hC_adj_d.le hadj_diff z₁.property z₂.property hη hd
        hlarge (hint_D1.mono_set hS_subη) hM₀ (fun y ↦ rfl) hμ_two
      have hD1_ball : |∫ y in Metric.ball x₂ η ∩ S, D₁ y ∂σ| ≤
          (C₀ * η ^ (α : ℝ) * ‖μ‖ + C_in2 * M₀) * d ^ (α : ℝ) := by
        have heq_in : ∫ y in Metric.ball x₂ η ∩ S, D₁ y ∂σ =
            ∫ y in Metric.ball x₂ η ∩ S, (D₂ y + D₃ y) * (μext y - μ₀) ∂σ :=
          setIntegral_congr_fun (measurableSet_ball.inter measurableSet_ball.compl)
            fun y _ ↦ by dsimp only [D₁, D₂, D₃]; rw [map_sub]; ring
        rw [heq_in]
        exact adjoint_ball_D1_bound hn hα₀ hα₁ hC_d2.le hfderiv_diff hK_ν hball_int hext_int
          z₁.property z₂.property hη hd hint_D2 hint_D3 (fun y ↦ rfl) (fun y ↦ rfl) hμ_meas hM₀
              (norm_nonneg μ)
          hμ_hold hμ_two
      have hD1_bd : |∫ y in S, D₁ y ∂σ| ≤
          (C₀ * η ^ (α : ℝ) * ‖μ‖ + (C_in2 + C_out) * M₀) * d ^ (α : ℝ) := by
        rw [← hD1_split]
        exact (abs_add_le _ _).trans ((add_le_add hD1_ball hD1_compl).trans_eq (by
          dsimp only [C_out, σ]; ring))
      have hD3_bd : |∫ y in S, D₃ y ∂σ| ≤ C_d2 * C_ext * (2 : ℝ) ^ ((α : ℝ) - 1) * d ^ (α : ℝ) :=
        abs_setIntegral_compl_ball_rpow_le hd hC_d2.le (hext_int x₂ (by positivity : 0 < 2 * d))
          hint_D3 (by
            rw [ae_restrict_iff' measurableSet_ball.compl]
            filter_upwards [ae_surface_of_frontier fun _ h ↦ h] with y hy hyS
            rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm, norm_sub_rev y x₂] at hyS
            rw [show -((n : ℝ) - (α : ℝ)) = (α : ℝ) - (n : ℝ) by ring]
            exact (hfderiv_diff x₁ z₁.property x₂ z₂.property y hy hyS).trans_eq (by ring))
      have hD2_bd : |∫ y in S, D₂ y ∂σ| ≤
          (C_R + kernelConst n * C_σ * (3 : ℝ) ^ (n - 1)) * (K_ν : ℝ) * d ^ (α : ℝ) := by
        have hν_diff : ‖ν x₁ - ν x₂‖ ≤ (K_ν : ℝ) * d ^ (α : ℝ) := by
          have := hK_ν.dist_le z₁.property z₂.property; rwa [dist_eq_norm, dist_eq_norm] at this
        have h_split := integral_add_compl (μ := σ.restrict S) (s := Metric.ball x₁ (3 * d))
          measurableSet_ball hint_D2
        rw [Measure.restrict_restrict measurableSet_ball.compl,
          inter_eq_self_of_subset_left hS_sub3,
          Measure.restrict_restrict measurableSet_ball] at h_split
        have h_ext3 : |∫ y in (Metric.ball x₁ (3 * d))ᶜ, D₂ y ∂σ| ≤
            C_R * ((K_ν : ℝ) * d ^ (α : ℝ)) := by
          rw [show ∫ y in (Metric.ball x₁ (3 * d))ᶜ, D₂ y ∂σ = (∫ y in (Metric.ball x₁ (3 * d))ᶜ,
              fderiv ℝ (laplaceFundamentalSolution n) (x₁ - y) ∂σ) (ν x₁ - ν x₂) from
              (ContinuousLinearMap.integral_apply (hint_f1.mono_set hS_sub3) (ν x₁ - ν x₂)).symm,
              ← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
            (hriesz x₁ z₁.property (3 * d) (by positivity)) hν_diff (norm_nonneg _) hC_R.le)
        have h_ann : |∫ y in Metric.ball x₁ (3 * d) ∩ S, D₂ y ∂σ| ≤
            kernelConst n * C_σ * (3 : ℝ) ^ (n - 1) * (K_ν : ℝ) * d ^ (α : ℝ) := by
          have hbd := abs_setIntegral_le_of_ae_le_const
            (M := kernelConst n * d ^ (1 - (n : ℝ)) * ((K_ν : ℝ) * d ^ (α : ℝ)))
            Set.inter_subset_left (hint_D2.mono_set Set.inter_subset_right) (by positivity) (by
              rw [ae_restrict_iff' (measurableSet_ball.inter measurableSet_ball.compl)]
              filter_upwards with y ⟨_, hyS⟩
              rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm,
                norm_sub_rev y x₂] at hyS
              have hdy : d ≤ ‖x₁ - y‖ := by
                have := norm_sub_le_norm_sub_add_norm_sub x₂ x₁ y
                rw [norm_sub_rev x₂ x₁] at this; dsimp only [d] at hyS ⊢; linarith
              rw [← Real.norm_eq_abs]; exact (ContinuousLinearMap.le_opNorm _ _).trans (by
                rw [HolderPotential.norm_fderiv_laplaceFundamentalSolution (by omega : n ≠ 2)
                  (norm_pos_iff.mp (lt_of_lt_of_le hd hdy))]
                change (((n : ℝ) * volume.real (Metric.ball 0 1))⁻¹ *
                  ‖x₁ - y‖ ^ (1 - (n : ℝ))) * _ ≤ _
                exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hd hdy
                  (by linarith : 1 - (n : ℝ) ≤
                    0)) hc_n.le) hν_diff (norm_nonneg _) (by positivity)))
            (hσ_ball x₁ (by positivity : 0 ≤ 3 * d))
          rw [mul_pow] at hbd; exact hbd.trans_eq (by
            linear_combination (kernelConst n * C_σ * (3 : ℝ) ^ (n - 1) * (K_ν : ℝ) *
              d ^ (α : ℝ)) * rpow_one_sub_mul_pow_sub_one (by omega : 1 ≤ n) hd)
        rw [← h_split]; exact ((abs_add_le _ _).trans (add_le_add h_ann h_ext3)).trans_eq (by ring)
      have hS_bd : |∫ y in S, (F₁ - F₂) y ∂σ| ≤
          (C₀ * η ^ (α : ℝ) * ‖μ‖ + (C_one + C_in2 + C_out) * M₀) * d ^ (α : ℝ) := by
        have h_eq : ∫ y in S, (F₁ - F₂) y ∂σ =
            ∫ y in S, D₁ y ∂σ + μ₀ * (∫ y in S, D₂ y ∂σ + ∫ y in S, D₃ y ∂σ) := by
          have ha := integral_add (hint_D1.add (hint_D2.const_mul μ₀)) (hint_D3.const_mul μ₀)
          simp only [Pi.add_apply] at ha
          rw [setIntegral_congr_fun measurableSet_ball.compl (fun y _ ↦ by
            change F₁ y - F₂ y = D₁ y + μ₀ * D₂ y + μ₀ * D₃ y; linarith [hD1_eq y]), ha,
            integral_add hint_D1 (hint_D2.const_mul μ₀), integral_const_mul, integral_const_mul]
          ring
        have h2_bd : |μ₀ * (∫ y in S, D₂ y ∂σ + ∫ y in S, D₃ y ∂σ)| ≤ C_one * M₀ * d ^ (α : ℝ) := by
          rw [abs_mul]; exact (mul_le_mul (hμ_pt z₂) ((abs_add_le _ _).trans
            (add_le_add hD2_bd hD3_bd)) (abs_nonneg _) hM₀).trans_eq (by
              dsimp only [C_one]; ring)
        rw [h_eq]; exact (abs_add_le _ _).trans ((add_le_add hD1_bd h2_bd).trans_eq (by ring))
      have hC_le : C_ball + C_one + C_in2 + C_out ≤ C_hol_η := le_max_right _ _
      exact (abs_add_le _ _).trans ((add_le_add hball_bd hS_bd).trans (by
        have hsum : C_ball * M₀ * d ^ (α : ℝ) +
            (C₀ * η ^ (α : ℝ) * ‖μ‖ + (C_one + C_in2 + C_out) * M₀) * d ^ (α : ℝ) =
            (C₀ * η ^ (α : ℝ) * ‖μ‖ + (C_ball + C_one + C_in2 + C_out) * M₀) * d ^ (α : ℝ) := by
          ring
        rw [hsum]
        gcongr))
  let K_hol : ℝ≥0 := ⟨C₀ * η ^ (α : ℝ) * ‖μ‖ + C_hol_η * M₀, by positivity⟩
  have hW_hol : HolderWith K_hol α (Wstar μ : frontier Ω → ℝ) := fun z₁ z₂ ↦ by
    simp only [edist_dist]
    rw [ENNReal.coe_nnreal_eq, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_mul K_hol.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (by rw [Real.dist_eq]; exact hhol z₁ z₂)
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := C_sup * M₀) (K := K_hol)
    (by positivity) (fun z ↦ by rw [Real.norm_eq_abs]; exact hsup z) hW_hol).trans_eq ?_
  change C_sup * M₀ + (C₀ * η ^ (α : ℝ) * ‖μ‖ + C_hol_η * M₀) = _
  ring

end AdjointInterpolation

section CompactnessAndFredholm

/-- **Compactness of the adjoint double-layer operator**: on any bounded `C^{1,α}` domain
`Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`), every continuous linear map `Wstar` representing `W^*_{∂Ω}`
on `C^{0,α}(∂Ω)` is a compact operator. -/
theorem isCompactOperator_adjointDoubleLayerCLM {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (Wstar : HolderSpace α (frontier Ω) ℝ →L[ℝ] HolderSpace α (frontier Ω) ℝ)
    (hWstar : ∀ μ (z : frontier Ω), Wstar μ z =
      doubleLayerAdjointBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
        (extFrontierFun Ω fun w ↦ μ w) z.val) :
    IsCompactOperator Wstar := by
  have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp
    (hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have : BoundedSpace (frontier Ω) := boundedSpace_induced_iff.mpr (by
    simpa [Subtype.range_coe] using hΩ.isBounded.closure.subset frontier_subset_closure)
  let K : HolderSpace α (frontier Ω) ℝ →L[ℝ] HolderSpace 0 (frontier Ω) ℝ :=
    HolderSpace.inclusionL (α := α) (β := 0) (NNReal.coe_le_coe.mp hα₀.le)
  have hK : IsCompactOperator K := HolderSpace.isCompactOperator_inclusionL (NNReal.coe_pos.mp hα₀)
  obtain ⟨C₀, hC₀, hinterp⟩ :=
    exists_adjointDoubleLayerOp_holder_interp hn hα₀ hα₁ hΩ Wstar hWstar
  refine isCompactOperator_of_le_eps_add_compact Wstar K hK fun ε hε ↦ ?_
  let η : ℝ := (ε / (C₀ + 1)) ^ (α : ℝ)⁻¹
  have hη : 0 < η := Real.rpow_pos_of_pos (div_pos hε (by linarith)) _
  obtain ⟨Cη, hCη, hbd⟩ := hinterp η hη
  have hη_pow : η ^ (α : ℝ) = ε / (C₀ + 1) := by
    dsimp only [η]
    rw [← Real.rpow_mul (div_pos hε (by linarith)).le, inv_mul_cancel₀ hα₀.ne', Real.rpow_one]
  have hC_le : C₀ * η ^ (α : ℝ) ≤ ε := by
    rw [hη_pow]
    have hC1 : C₀ + 1 ≠ 0 := by positivity
    calc C₀ * (ε / (C₀ + 1)) ≤ (C₀ + 1) * (ε / (C₀ + 1)) := by
          gcongr; linarith
      _ = ε := mul_div_cancel₀ ε hC1
  refine ⟨Cη, hCη, fun μ ↦ (hbd μ).trans (by gcongr)⟩

/-- **Fredholm property of index `0` for `c • id + τ • Wstar`**: for any compact operator
`Wstar` on a real Banach space `E`, `c ≠ 0`, and `τ : ℝ`, the operator `c • id + τ • Wstar` is
Fredholm of index `0`. -/
theorem isFredholm_halfId_add_smul_adjointDoubleLayerCLM {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {c τ : ℝ} (hc : c ≠ 0) {Wstar : E →L[ℝ] E} (hW : IsCompactOperator Wstar) :
    (c • ContinuousLinearMap.id ℝ E + τ • Wstar).IsFredholm ∧
      (c • ContinuousLinearMap.id ℝ E + τ • Wstar).index = 0 := by
  let K : E →L[ℝ] E := (c⁻¹ * τ) • Wstar
  have hK : IsCompactOperator K := by
    simpa [K] using hW.smul (c⁻¹ * τ)
  have heq : c • ContinuousLinearMap.id ℝ E + τ • Wstar = c • (1 + K) := by
    ext x
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, one_apply_eq_self, K,
      smul_add, smul_smul]
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [heq]
  exact ⟨(TauCeti.isFredholm_one_add hK).smul hc,
    (ContinuousLinearMap.index_smul _ hc).trans (ContinuousLinearMap.index_one_add_eq_zero hK)⟩

/-- Specialization to `(2 : ℝ)⁻¹ • id + Wstar` for the adjoint double-layer operator on a bounded
`C^{1,α}` domain. -/
theorem isFredholm_halfId_add_adjointDoubleLayerCLM {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (Wstar : HolderSpace α (frontier Ω) ℝ →L[ℝ] HolderSpace α (frontier Ω) ℝ)
    (hWstar : ∀ μ (z : frontier Ω), Wstar μ z =
      doubleLayerAdjointBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
        (extFrontierFun Ω fun w ↦ μ w) z.val) :
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (HolderSpace α (frontier Ω) ℝ) + Wstar).IsFredholm ∧
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (HolderSpace α (frontier Ω) ℝ) + Wstar).index = 0 := by
  simpa using isFredholm_halfId_add_smul_adjointDoubleLayerCLM (c := (2 : ℝ)⁻¹) (τ := 1)
    (by norm_num) (isCompactOperator_adjointDoubleLayerCLM hn hα₀ hα₁ hΩ Wstar hWstar)

/-- Specialization to `-(2 : ℝ)⁻¹ • id + Wstar` for the adjoint double-layer operator on a
bounded `C^{1,α}` domain. -/
theorem isFredholm_negHalfId_add_adjointDoubleLayerCLM {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (Wstar : HolderSpace α (frontier Ω) ℝ →L[ℝ] HolderSpace α (frontier Ω) ℝ)
    (hWstar : ∀ μ (z : frontier Ω), Wstar μ z =
      doubleLayerAdjointBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
        (extFrontierFun Ω fun w ↦ μ w) z.val) :
    (-(2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (HolderSpace α (frontier Ω) ℝ) + Wstar).IsFredholm ∧
      (-(2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (HolderSpace α (frontier Ω) ℝ) + Wstar).index =
        0 := by
  simpa [neg_smul] using isFredholm_halfId_add_smul_adjointDoubleLayerCLM (c := -(2 : ℝ)⁻¹)
    (τ := 1) (by norm_num) (isCompactOperator_adjointDoubleLayerCLM hn hα₀ hα₁ hΩ Wstar hWstar)

/-- Specialization to `(2 : ℝ)⁻¹ • id - Wstar` for the adjoint double-layer operator on a bounded
`C^{1,α}` domain. -/
theorem isFredholm_halfId_sub_adjointDoubleLayerCLM {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (Wstar : HolderSpace α (frontier Ω) ℝ →L[ℝ] HolderSpace α (frontier Ω) ℝ)
    (hWstar : ∀ μ (z : frontier Ω), Wstar μ z =
      doubleLayerAdjointBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
        (extFrontierFun Ω fun w ↦ μ w) z.val) :
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (HolderSpace α (frontier Ω) ℝ) - Wstar).IsFredholm ∧
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (HolderSpace α (frontier Ω) ℝ) - Wstar).index = 0 := by
  simpa [sub_eq_add_neg, neg_smul] using isFredholm_halfId_add_smul_adjointDoubleLayerCLM
    (c := (2 : ℝ)⁻¹) (τ := -1) (by norm_num)
    (isCompactOperator_adjointDoubleLayerCLM hn hα₀ hα₁ hΩ Wstar hWstar)

end CompactnessAndFredholm

section Ball3Witness

/- Non-degenerate witness on `B = Metric.ball 0 1 ⊆ ℝ³` (`α = 1 / 2`): the adjoint double-layer
operator `Wstar` from `PaperLib.Analysis.PDE.SchauderLayerFoundation.adjointDoubleLayerOp_bounded`
is nonzero,
compact, and `(2 : ℝ)⁻¹ • id + Wstar` is Fredholm of index `0`. -/
example :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let α : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
    0 < (α : ℝ) ∧ (α : ℝ) < 1 ∧ IsBoundedCkHolderDomain 1 (α : ℝ) B ∧
    ∃ (Wstar : HolderSpace α (frontier B) ℝ →L[ℝ] HolderSpace α (frontier B) ℝ)
      (μ : HolderSpace α (frontier B) ℝ),
      (∀ f (z : frontier B), Wstar f z =
        doubleLayerAdjointBoundaryOp (by norm_num : 0 < 3) B
          (extFrontierFun B fun w ↦ f w) z.val) ∧
      Wstar ≠ 0 ∧ Wstar μ ≠ 0 ∧ IsCompactOperator Wstar ∧
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (HolderSpace α (frontier B) ℝ) +
        Wstar).IsFredholm ∧
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (HolderSpace α (frontier B) ℝ) +
        Wstar).index = 0 := by
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  let α : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
  have hα₀ : 0 < (α : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hα₁ : (α : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hB : IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball (by norm_num) (by norm_num) hα₀.le hα₁.le one_pos 0
  obtain ⟨Wstar, hWstar⟩ := adjointDoubleLayerOp_bounded (by norm_num : 3 ≤ 3) hα₀ hα₁ hB
  have hfr_iff (w : EuclideanSpace ℝ (Fin 3)) : w ∈ frontier B ↔ ‖w‖ = 1 := by
    simp [B, frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero]
  let f₀ : frontier B → ℝ := fun z ↦ z.val 0
  have hsup₀ : ∀ z : frontier B, ‖f₀ z‖ ≤ 1 := fun z ↦ by
    simpa [f₀, (hfr_iff z.val).mp z.property] using PiLp.norm_apply_le z.val 0
  let Knn : ℝ≥0 := ⟨2, by norm_num⟩
  have hhol₀ : HolderWith Knn α f₀ := fun z₁ z₂ ↦ by
    have hlin : ‖f₀ z₁ - f₀ z₂‖ ≤ dist z₁ z₂ := by
      dsimp only [f₀]
      rw [Subtype.dist_eq, dist_eq_norm, ← PiLp.sub_apply]
      exact PiLp.norm_apply_le (z₁.val - z₂.val) 0
    have hle : ‖f₀ z₁ - f₀ z₂‖ ≤ (2 : ℝ) * dist z₁ z₂ ^ (α : ℝ) := by
      rcases le_or_gt (dist z₁ z₂) 1 with hle1 | hgt1
      · rcases eq_or_lt_of_le (dist_nonneg (x := z₁) (y := z₂)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hα₀.ne', mul_zero]; exact hlin.trans (by linarith)
        · have hpow := Real.rpow_le_rpow_of_exponent_ge hpos hle1 hα₁.le
          rw [Real.rpow_one] at hpow
          linarith [Real.rpow_nonneg (dist_nonneg (x := z₁) (y := z₂)) (α : ℝ)]
      · have hdiam : dist z₁ z₂ ≤ 2 := by
          rw [Subtype.dist_eq, dist_eq_norm]
          exact (norm_sub_le z₁.val z₂.val).trans
            (by rw [(hfr_iff z₁.val).mp z₁.property, (hfr_iff z₂.val).mp z₂.property]; norm_num)
        have h1 : (1 : ℝ) ≤ dist z₁ z₂ ^ (α : ℝ) := Real.one_le_rpow hgt1.le hα₀.le
        linarith
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, show (Knn : ℝ) = 2 from rfl,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [dist_eq_norm] using hle)
  let μ : HolderSpace α (frontier B) ℝ := HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup f₀ (hhol₀.continuous hα₀) 1 hsup₀)
    (by simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hhol₀.memHolder)
  have hμ_apply : ∀ z : frontier B, μ z = z.val 0 := fun z ↦ by
    dsimp only [μ]; rw [HolderSpace.ofBoundedContinuousFunction_apply]
    exact congrFun (BoundedContinuousFunction.coe_ofNormedAddCommGroup f₀ _ 1 hsup₀) z
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : e₀ ∈ frontier B := (hfr_iff e₀).mpr (by simp [e₀, PiLp.norm_single])
  have hne_pt : doubleLayerAdjointBoundaryOp (by norm_num : 0 < 3) B
      (extFrontierFun B fun w ↦ μ w) e₀ ≠ 0 := by
    change doubleLayerAdjointBoundaryOp (by norm_num : 0 < 3)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (extFrontierFun (Metric.ball 0 1) fun w ↦ μ w) (EuclideanSpace.single 0 (1 : ℝ)) ≠ 0
    exact doubleLayerAdjointBoundaryOp_ball3_coord_ne_zero hα₀ hα₁.le μ hμ_apply
  have hW_ne : Wstar μ ≠ 0 := fun h0 ↦ by
    have hz : Wstar μ ⟨e₀, he₀⟩ = 0 := by rw [h0]; rfl
    rw [hWstar μ ⟨e₀, he₀⟩] at hz
    exact hne_pt hz
  have hcomp :=
    isCompactOperator_adjointDoubleLayerCLM (by norm_num : 3 ≤ 3) hα₀ hα₁ hB Wstar hWstar
  obtain ⟨hfred, hidx⟩ :=
    isFredholm_halfId_add_adjointDoubleLayerCLM (by norm_num : 3 ≤ 3) hα₀ hα₁ hB Wstar hWstar
  exact ⟨hα₀, hα₁, hB, Wstar, μ, hWstar, fun h0 ↦ hW_ne (by rw [h0]; rfl), hW_ne, hcomp,
    hfred, hidx⟩

end Ball3Witness

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
