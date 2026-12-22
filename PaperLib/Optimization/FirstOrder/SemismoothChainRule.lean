/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.SemismoothNewton
public import PaperLib.Optimization.FirstOrder.SemismoothProjection

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Strong

/-!
# Nonlinear Semismooth Chain Rule and Sublevel-Set Semismooth Newton Convergence

Smooth-to-semismooth bridge (`ContDiffAt ℝ 2` implies strong semismoothness), nonlinear
composition chain rule for multifunction-relative strong semismoothness, and sublevel-set global
and local Q-superlinear convergence of the damped inexact Semismooth Newton (`SSN`) method under
standard Lean axioms (Facchinei and Pang, *Finite-Dimensional Variational Inequalities and
Complementarity Problems*, Vol. II, Springer, 2003, Proposition 7.4.4, Theorem 7.5.17, and
Section 7.5; Qi and Sun, *Mathematical Programming* 58, 1993, 353–367).

## Main declarations

- Smooth bridge: `isStronglySemismoothWrtAt_of_contDiffAt`, `isStronglySemismoothWrtAt_of_contDiff`.
- Chain rule: `compJacobianSet`, `compJacobianSet_def`, `mem_compJacobianSet_iff`,
  `IsCompactUSCAt.comp`, `HasRightDirDerivAt.comp_of_lipschitzOnWith`,
  `IsStronglySemismoothWrtAt.comp`.
- Sublevel `SSN`: `armijo_sublevel_invariant`, `ssn_global_convergence_sublevel`,
  `ssn_eventually_unit_step_sublevel`, `ssn_superlinear_convergence_sublevel`,
  `ssn_superlinear_convergence_galerkin_sublevel`.
- Witnesses on `EuclideanSpace ℝ (Fin 2)`: `exists_stronglySemismooth_comp_nonsmooth_fin2`,
  `exists_sublevel_strongConvex_not_univ_fin2`.

## References

* Chengjing Wang, Peipei Tang, Wenling He, Meixia Lin, *Learning the Hub Graphical Lasso Model
  with the Structured Sparsity via an Efficient Algorithm*, arXiv:2308.08852 (2023) (source
  licensed under CC0 1.0).
-/

public section

open Filter Set MeasureTheory
open scoped Topology NNReal RealInnerProductSpace

namespace Optimization

section C2StrongSemismooth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma isCompactUSCAt_singleton_of_continuousAt {L : E → E →L[ℝ] F} {x : E}
    (hL : ContinuousAt L x) : IsCompactUSCAt (fun y ↦ {L y}) x := by
  rw [isCompactUSCAt_iff]; refine ⟨isCompact_singleton, fun ε hε ↦ ?_⟩
  filter_upwards [Metric.continuousAt_iff'.1 hL ε hε] with y hy
  exact ⟨singleton_nonempty _, fun M hM ↦
    ⟨L x, mem_singleton _, by simpa [mem_singleton_iff.1 hM, dist_eq_norm] using hy⟩⟩

/-- Every map `G : E → F` twice continuously Fréchet differentiable at `x` (`ContDiffAt ℝ 2 G x`)
is strongly semismooth at `x` with respect to `y ↦ {fderiv ℝ G y}`. -/
theorem isStronglySemismoothWrtAt_of_contDiffAt {G : E → F} {x : E} (hG : ContDiffAt ℝ 2 G x) :
    IsStronglySemismoothWrtAt G (fun y ↦ {fderiv ℝ G y}) x := by
  have hG1 : ContDiffAt ℝ 1 G x := hG.of_le (by norm_num)
  have hDG : ContDiffAt ℝ 1 (fderiv ℝ G) x := hG.fderiv_right (by norm_num)
  have hDDG : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ G)) x := hDG.fderiv_right (by norm_num)
  let K : ℝ≥0 := ‖fderiv ℝ G x‖₊ + 1; let C : ℝ≥0 := ‖fderiv ℝ (fderiv ℝ G) x‖₊ + 1
  have hevG : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ G z :=
    (hG1.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt one_ne_zero
  have hevDG : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (fderiv ℝ G) z :=
    (hDG.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt one_ne_zero
  have hevK : ∀ᶠ z in 𝓝 x, ‖fderiv ℝ G z‖₊ ≤ K :=
    (hDG.continuousAt.nnNorm.eventually
      (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ hz ↦ hz.le
  have hevC : ∀ᶠ z in 𝓝 x, ‖fderiv ℝ (fderiv ℝ G) z‖₊ ≤ C :=
    (hDDG.continuousAt.nnNorm.eventually
      (Iio_mem_nhds (lt_add_of_pos_right _ zero_lt_one))).mono fun _ hz ↦ hz.le
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hevG.and (hevDG.and (hevK.and hevC)))
  set B := Metric.ball x r
  have hLipG : LipschitzOnWith K G B := (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun z hz ↦ (hball hz).1) (fun z hz ↦ (hball hz).2.2.1)
  have hLipDG : LipschitzOnWith C (fderiv ℝ G) B :=
    (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz ↦ (hball hz).2.1) (fun z hz ↦ (hball hz).2.2.2)
  rw [isStronglySemismoothWrtAt_iff]
  refine ⟨⟨K, B, Metric.ball_mem_nhds x hr, hLipG⟩,
    isCompactUSCAt_singleton_of_continuousAt hDG.continuousAt,
    ⟨fderiv ℝ G x, (hG1.differentiableAt one_ne_zero).hasFDerivAt.hasRightDirDerivAt⟩,
    (C : ℝ), C.coe_nonneg, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with h hh M hM
  rw [mem_singleton_iff.1 hM]
  have hxhB : x + h ∈ B := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa [Metric.mem_ball, dist_zero_right] using hh
  let s : Set E := segment ℝ x (x + h)
  have hsB : s ⊆ B := (convex_ball x r).segment_subset (Metric.mem_ball_self hr) hxhB
  let φ : E → F := fun z ↦ G z - fderiv ℝ G (x + h) z
  have hφ_deriv (z : E) (hz : z ∈ s) :
      HasFDerivWithinAt φ (fderiv ℝ G z - fderiv ℝ G (x + h)) s z :=
    (((hball (hsB hz)).1).hasFDerivAt.sub (fderiv ℝ G (x + h)).hasFDerivAt).hasFDerivWithinAt
  have hφ_bound (z : E) (hz : z ∈ s) : ‖fderiv ℝ G z - fderiv ℝ G (x + h)‖ ≤ (C : ℝ) * ‖h‖ := by
    have hlip := (lipschitzOnWith_iff_dist_le_mul.1 hLipDG) z (hsB hz) (x + h) hxhB
    rw [dist_eq_norm, dist_eq_norm] at hlip
    obtain ⟨a, b, ha, _, hab, rfl⟩ := hz
    have hseg : a • x + b • (x + h) - (x + h) = -(a • h) := by
      rw [show a • x + b • (x + h) - (x + h) = a • x + b • (x + h) - (a + b) • (x + h) by
        rw [hab, one_smul], add_smul, smul_add, smul_add]; abel
    have hnorm_le : ‖a • x + b • (x + h) - (x + h)‖ ≤ ‖h‖ := by
      rw [hseg, norm_neg, norm_smul, Real.norm_of_nonneg ha]
      exact mul_le_of_le_one_left (norm_nonneg h) (by linarith)
    exact hlip.trans (mul_le_mul_of_nonneg_left hnorm_le C.coe_nonneg)
  have hmvt := (convex_segment x (x + h)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hφ_deriv hφ_bound (left_mem_segment ℝ x (x + h)) (right_mem_segment ℝ x (x + h))
  rw [show φ (x + h) - φ x = G (x + h) - G x - fderiv ℝ G (x + h) h by simp only [φ, map_add]; abel,
    add_sub_cancel_left] at hmvt
  exact hmvt.trans_eq (by ring)

/-- Every globally `C²` map `G : E → F` (`ContDiff ℝ 2 G`) is strongly semismooth at every `x : E`
with respect to `y ↦ {fderiv ℝ G y}`. -/
theorem isStronglySemismoothWrtAt_of_contDiff {G : E → F} (hG : ContDiff ℝ 2 G) (x : E) :
    IsStronglySemismoothWrtAt G (fun y ↦ {fderiv ℝ G y}) x :=
  isStronglySemismoothWrtAt_of_contDiffAt hG.contDiffAt

end C2StrongSemismooth

section ChainRule

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pointwise operator-composition generalized-Jacobian multifunction
`x ↦ {M₂.comp M₁ | M₂ ∈ 𝓜₂ (G₁ x), M₁ ∈ 𝓜₁ x}` associated with `G₂ ∘ G₁`. -/
def compJacobianSet (𝓜₂ : F → Set (F →L[ℝ] G)) (𝓜₁ : E → Set (E →L[ℝ] F)) (G₁ : E → F)
    (x : E) : Set (E →L[ℝ] G) :=
  {L | ∃ M₂ ∈ 𝓜₂ (G₁ x), ∃ M₁ ∈ 𝓜₁ x, M₂.comp M₁ = L}

theorem compJacobianSet_def (𝓜₂ : F → Set (F →L[ℝ] G)) (𝓜₁ : E → Set (E →L[ℝ] F))
    (G₁ : E → F) (x : E) :
    compJacobianSet 𝓜₂ 𝓜₁ G₁ x = {L | ∃ M₂ ∈ 𝓜₂ (G₁ x), ∃ M₁ ∈ 𝓜₁ x, M₂.comp M₁ = L} := by rfl

@[grind =]
theorem mem_compJacobianSet_iff {𝓜₂ : F → Set (F →L[ℝ] G)} {𝓜₁ : E → Set (E →L[ℝ] F)}
    {G₁ : E → F} {x : E} {L : E →L[ℝ] G} :
    L ∈ compJacobianSet 𝓜₂ 𝓜₁ G₁ x ↔ ∃ M₂ ∈ 𝓜₂ (G₁ x), ∃ M₁ ∈ 𝓜₁ x, M₂.comp M₁ = L := by rfl

private lemma norm_comp_sub_comp_le (M₂ M₂₀ : F →L[ℝ] G) (M₁ M₁₀ : E →L[ℝ] F) :
    ‖M₂.comp M₁ - M₂₀.comp M₁₀‖ ≤ ‖M₂ - M₂₀‖ * ‖M₁‖ + ‖M₂₀‖ * ‖M₁ - M₁₀‖ := by
  have hsplit : M₂.comp M₁ - M₂₀.comp M₁₀ =
      (M₂ - M₂₀).comp M₁ + M₂₀.comp (M₁ - M₁₀) := by ext v; simp [sub_eq_add_neg, add_assoc]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _))

/-- Closure of `IsCompactUSCAt` under pointwise operator composition along continuous `G₁`. -/
theorem IsCompactUSCAt.comp {𝓜₂ : F → Set (F →L[ℝ] G)} {𝓜₁ : E → Set (E →L[ℝ] F)}
    {G₁ : E → F} {x : E} (h₂ : IsCompactUSCAt 𝓜₂ (G₁ x)) (h₁ : IsCompactUSCAt 𝓜₁ x)
    (hG₁ : ContinuousAt G₁ x) : IsCompactUSCAt (compJacobianSet 𝓜₂ 𝓜₁ G₁) x := by
  rw [isCompactUSCAt_iff]
  have hprod_eq : compJacobianSet 𝓜₂ 𝓜₁ G₁ x =
      (fun p : (F →L[ℝ] G) × (E →L[ℝ] F) ↦ p.1.comp p.2) '' (𝓜₂ (G₁ x) ×ˢ 𝓜₁ x) := by
    ext L; simp only [mem_compJacobianSet_iff, mem_image, Prod.exists, mem_prod]; tauto
  refine ⟨hprod_eq ▸ (h₂.isCompact.prod h₁.isCompact).image
    (isBoundedBilinearMap_comp (𝕜 := ℝ)).continuous, fun ε hε ↦ ?_⟩
  obtain ⟨B₁, hB₁, hbd₁⟩ := h₁.exists_bound; obtain ⟨B₂, hB₂, hbd₂⟩ := h₂.exists_bound
  have hbd₂_x : ∀ M₂₀ ∈ 𝓜₂ (G₁ x), ‖M₂₀‖ ≤ B₂ := hbd₂.self_of_nhds
  let den : ℝ := B₁ + B₂ + 1; have hden : 0 < den := by positivity
  let δ : ℝ := ε / den; have hδ : 0 < δ := div_pos hε hden
  filter_upwards [hbd₁, (isCompactUSCAt_iff.1 h₁).2 δ hδ,
    hG₁.preimage_mem_nhds ((isCompactUSCAt_iff.1 h₂).2 δ hδ)] with y hy_bd₁ hy₁ hy₂
  refine ⟨?_, fun L hL ↦ ?_⟩
  · obtain ⟨M₂, hM₂⟩ := hy₂.1; obtain ⟨M₁, hM₁⟩ := hy₁.1
    exact ⟨M₂.comp M₁, mem_compJacobianSet_iff.2 ⟨M₂, hM₂, M₁, hM₁, rfl⟩⟩
  · obtain ⟨M₂, hM₂, M₁, hM₁, rfl⟩ := mem_compJacobianSet_iff.1 hL
    obtain ⟨M₂₀, hM₂₀, hd₂⟩ := hy₂.2 M₂ hM₂; obtain ⟨M₁₀, hM₁₀, hd₁⟩ := hy₁.2 M₁ hM₁
    refine ⟨M₂₀.comp M₁₀, mem_compJacobianSet_iff.2 ⟨M₂₀, hM₂₀, M₁₀, hM₁₀, rfl⟩, ?_⟩
    have hle : ‖M₂.comp M₁ - M₂₀.comp M₁₀‖ ≤ (B₁ + B₂) * (ε / den) :=
      (norm_comp_sub_comp_le _ _ _ _).trans
        ((add_le_add (mul_le_mul hd₂.le (hy_bd₁ M₁ hM₁) (norm_nonneg _) hδ.le)
          (mul_le_mul (hbd₂_x M₂₀ hM₂₀) hd₁.le (norm_nonneg _) hB₂)).trans_eq
          (by simp only [δ]; ring))
    refine hle.trans_lt ?_; rw [mul_div_assoc', div_lt_iff₀ hden]; simp only [den]; linarith

/-- Chain rule for right directional derivatives under local Lipschitzness of the outer map. -/
theorem HasRightDirDerivAt.comp_of_lipschitzOnWith {G₂ : F → G} {D₂ : F → G} {G₁ : E → F}
    {D₁ : E → F} {x : E} {K₂ : ℝ≥0} {U₂ : Set F}
    (h₂ : HasRightDirDerivAt G₂ D₂ (G₁ x)) (h₁ : HasRightDirDerivAt G₁ D₁ x)
    (hU₂ : U₂ ∈ 𝓝 (G₁ x)) (hlip₂ : LipschitzOnWith K₂ G₂ U₂) :
    HasRightDirDerivAt (G₂ ∘ G₁) (D₂ ∘ D₁) x := by
  rw [hasRightDirDerivAt_iff] at h₁ h₂ ⊢; intro v
  have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hG₁_ray : Tendsto (fun t : ℝ ↦ G₁ (x + t • v)) (𝓝[>] (0 : ℝ)) (𝓝 (G₁ x)) := by
    have hsmul := ht0.smul (h₁ v); rw [zero_smul] at hsmul
    have hadd := (tendsto_const_nhds (x := G₁ x)).add hsmul; rw [add_zero] at hadd
    refine hadd.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
  have hlin_ray : Tendsto (fun t : ℝ ↦ G₁ x + t • D₁ v) (𝓝[>] (0 : ℝ)) (𝓝 (G₁ x)) := by
    simpa using (tendsto_const_nhds (x := G₁ x)).add (ht0.smul_const (D₁ v))
  have hr_zero : Tendsto (fun t : ℝ ↦ t⁻¹ • (G₁ (x + t • v) - G₁ x) - D₁ v)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : F)) := by
    simpa [sub_self] using (h₁ v).sub (tendsto_const_nhds (x := D₁ v))
  have herr_zero : Tendsto (fun t : ℝ ↦ t⁻¹ • (G₂ (G₁ (x + t • v)) - G₂ (G₁ x + t • D₁ v)))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : G)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hr_zero.norm.const_mul (K₂ : ℝ))
    filter_upwards [self_mem_nhdsWithin, hG₁_ray.eventually hU₂, hlin_ray.eventually hU₂]
      with t (ht : 0 < t) hmem₁ hmem₂
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    have hlip := (lipschitzOnWith_iff_dist_le_mul.1 hlip₂) _ hmem₁ _ hmem₂
    have hdiff : G₁ (x + t • v) - (G₁ x + t • D₁ v) =
        t • (t⁻¹ • (G₁ (x + t • v) - G₁ x) - D₁ v) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]; abel
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht.le] at hlip
    exact (mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 ht.le)).trans_eq (by field_simp [ht.ne'])
  have hmain := herr_zero.add (h₂ (D₁ v)); rw [zero_add] at hmain
  exact hmain.congr fun t ↦ by simp only [Function.comp_apply, ← smul_add, sub_add_sub_cancel]

/-- **Chain rule for multifunction-relative strong semismoothness:** composing strongly semismooth
maps `G₁` at `x` and `G₂` at `G₁ x` yields strong semismoothness with respect to
`compJacobianSet 𝓜₂ 𝓜₁ G₁`. -/
theorem IsStronglySemismoothWrtAt.comp {G₂ : F → G} {𝓜₂ : F → Set (F →L[ℝ] G)}
    {G₁ : E → F} {𝓜₁ : E → Set (E →L[ℝ] F)} {x : E}
    (h₂ : IsStronglySemismoothWrtAt G₂ 𝓜₂ (G₁ x))
    (h₁ : IsStronglySemismoothWrtAt G₁ 𝓜₁ x) :
    IsStronglySemismoothWrtAt (G₂ ∘ G₁) (compJacobianSet 𝓜₂ 𝓜₁ G₁) x := by
  rw [isStronglySemismoothWrtAt_iff] at h₁ h₂ ⊢
  obtain ⟨⟨K₁, U₁, hU₁, hl₁⟩, hu₁, ⟨D₁, hd₁⟩, C₁, hC₁, hq₁⟩ := h₁
  obtain ⟨⟨K₂, U₂, hU₂, hl₂⟩, hu₂, ⟨D₂, hd₂⟩, C₂, hC₂, hq₂⟩ := h₂
  have hcont₁ : ContinuousAt G₁ x := hl₁.continuousOn.continuousAt hU₁
  obtain ⟨B₂, hB₂, hbd₂⟩ := hu₂.exists_bound
  refine ⟨⟨K₂ * K₁, U₁ ∩ G₁ ⁻¹' U₂, Filter.inter_mem hU₁ (hcont₁.preimage_mem_nhds hU₂),
      hl₂.comp (hl₁.mono inter_subset_left) fun _ hy ↦ hy.2⟩,
    hu₂.comp hu₁ hcont₁, ⟨D₂ ∘ D₁, hd₂.comp_of_lipschitzOnWith hd₁ hU₂ hl₂⟩,
    C₂ * (K₁ : ℝ) ^ 2 + B₂ * C₁, by positivity, ?_⟩
  have hx_shift : Tendsto (fun h : E ↦ x + h) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (by fun_prop : Continuous fun h : E ↦ x + h).tendsto 0
  have hk_zero : Tendsto (fun h : E ↦ G₁ (x + h) - G₁ x) (𝓝 (0 : E)) (𝓝 (0 : F)) := by
    simpa [sub_self] using (hcont₁.tendsto.comp hx_shift).sub (tendsto_const_nhds (x := G₁ x))
  have hxU₁ : x ∈ U₁ := mem_of_mem_nhds hU₁
  filter_upwards [hx_shift.eventually hU₁, hq₁, hk_zero.eventually hq₂,
    (hcont₁.tendsto.comp hx_shift).eventually hbd₂] with h hxhU₁ hh₁ hh₂ hM₂_bd L hL
  obtain ⟨M₂, hM₂, M₁, hM₁, rfl⟩ := mem_compJacobianSet_iff.1 hL
  set k := G₁ (x + h) - G₁ x; have hGk : G₁ x + k = G₁ (x + h) := add_sub_cancel _ _
  have hk_le : ‖k‖ ≤ (K₁ : ℝ) * ‖h‖ := by
    simpa [k, dist_eq_norm] using (lipschitzOnWith_iff_dist_le_mul.1 hl₁) (x + h) hxhU₁ x hxU₁
  have hsplit : (G₂ ∘ G₁) (x + h) - (G₂ ∘ G₁) x - (M₂.comp M₁) h =
      (G₂ (G₁ x + k) - G₂ (G₁ x) - M₂ k) + M₂ (G₁ (x + h) - G₁ x - M₁ h) := by
    simp only [Function.comp_apply, hGk, k, map_sub, ContinuousLinearMap.comp_apply]; abel
  rw [hsplit]
  have hterm₁ : ‖G₂ (G₁ x + k) - G₂ (G₁ x) - M₂ k‖ ≤ C₂ * (K₁ : ℝ) ^ 2 * ‖h‖ ^ 2 :=
    (hh₂ M₂ (hGk.symm ▸ hM₂)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg k) hk_le 2) hC₂).trans_eq
        (by ring))
  have hterm₂ : ‖M₂ (G₁ (x + h) - G₁ x - M₁ h)‖ ≤ B₂ * C₁ * ‖h‖ ^ 2 :=
    (M₂.le_opNorm _).trans
      ((mul_le_mul (hM₂_bd M₂ hM₂) (hh₁ M₁ hM₁) (norm_nonneg _) hB₂).trans_eq (by ring))
  exact (norm_add_le _ _).trans ((add_le_add hterm₁ hterm₂).trans_eq (by ring))

end ChainRule

section SublevelConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Monotonicity and sublevel-set invariance of Armijo-damped descent iterates when
`{y | f y ≤ f (x 0)} ⊆ S` and `⟪g (x j), d j⟫ ≤ -c₁ * ‖d j‖ ^ 2` (`c₁ > 0`) for `x j ∈ S`. -/
theorem armijo_sublevel_invariant {L δ μ c₁ : ℝ} {f : E → ℝ} {g : E → E} {S : Set E}
    {x d : ℕ → E} (hsmooth : TauCeti.HasLipschitzGrad L f g) (hsub : {y : E | f y ≤ f (x 0)} ⊆ S)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc₁ : 0 < c₁)
    (hdesc : ∀ j, x j ∈ S → ⟪g (x j), d j⟫ ≤ -c₁ * ‖d j‖ ^ 2)
    (hstep : ∀ j, x (j + 1) = x j + δ ^ (armijoExp f g δ μ (x j) (d j)) • d j) :
    (∀ j, f (x (j + 1)) ≤ f (x j)) ∧ (∀ j, f (x j) ≤ f (x 0)) ∧ (∀ j, x j ∈ S) := by
  have hstep_mem (j : ℕ) (hxj : x j ∈ S) : f (x (j + 1)) ≤ f (x j) := by
    by_cases hd0 : d j = 0
    · rw [hstep j, hd0, smul_zero, add_zero]
    · have hlt : ⟪g (x j), d j⟫ < 0 := by
        nlinarith [hdesc j hxj, sq_pos_of_pos (norm_pos_iff.2 hd0)]
      have harm := armijoExp_spec (exists_armijo (hsmooth.hasFDerivAt (x j)) hδ0 hδ1 hμ1 hlt)
      rw [hstep j]
      linarith [mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hμ0.le (pow_pos hδ0 (armijoExp f g δ μ (x j) (d j))).le) hlt.le]
  have hf0 (j : ℕ) : f (x j) ≤ f (x 0) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (hstep_mem j (hsub ih)).trans ih
  exact ⟨fun j ↦ hstep_mem j (hsub (hf0 j)), hf0, fun j ↦ hsub (hf0 j)⟩

/-- **Sublevel-set global convergence of damped inexact Semismooth Newton (`SSN`):**
under `{y | f y ≤ f (x 0)} ⊆ S` and `StrongConvexOn S σ f` (`σ > 0`), any Armijo-damped
gradient-related sequence converges globally to `xBar` with `g (x j) → 0`. -/
theorem ssn_global_convergence_sublevel {σ L δ μ c₁ c₂ : ℝ} {f : E → ℝ} {g : E → E}
    {S : Set E} {xBar : E} {x d : ℕ → E}
    (hσ : 0 < σ) (hsub : {y : E | f y ≤ f (x 0)} ⊆ S) (hconv : StrongConvexOn S σ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xBar)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hdesc : ∀ j, ⟪g (x j), d j⟫ ≤ -c₁ * ‖d j‖ ^ 2)
    (hnorm : ∀ j, c₂ * ‖g (x j)‖ ≤ ‖d j‖)
    (hstep : ∀ j, x (j + 1) = x j + δ ^ (armijoExp f g δ μ (x j) (d j)) • d j) :
    Tendsto x atTop (𝓝 xBar) ∧ Tendsto (fun j ↦ g (x j)) atTop (𝓝 0) := by
  have hxS :=
    (armijo_sublevel_invariant hsmooth hsub hδ0 hδ1 hμ0 hμ1 hc₁ (fun j _ ↦ hdesc j) hstep).2.2
  have hxBarS : xBar ∈ S := hsub (hmin (mem_univ (x 0)))
  let αMin : ℝ := min 1 (2 * δ * (1 - μ) * c₁ / (L + 1))
  have hL1 : 0 < L + 1 := by linarith [hsmooth.nonneg]
  have hαMin_pos : 0 < αMin :=
    lt_min one_pos (div_pos (by have : 0 < 1 - μ := sub_pos.2 hμ1; positivity) hL1)
  have hstep_dec (j : ℕ) :
      f (x (j + 1)) - f xBar ≤ (1 - 2 * σ * μ * αMin * c₁ * c₂ ^ 2) * (f (x j) - f xBar) := by
    set m := armijoExp f g δ μ (x j) (d j)
    have hpl : 2 * σ * (f (x j) - f xBar) ≤ ‖g (x j)‖ ^ 2 := by
      have hsc : f (x j) + ⟪g (x j), xBar - x j⟫ + σ / 2 * ‖xBar - x j‖ ^ 2 ≤ f xBar := by
        simpa using hconv.add_add_le_of_hasFDerivWithinAt (hxS j) hxBarS
          (hsmooth.hasFDerivAt (x j)).hasFDerivWithinAt
      have hsq0 : 0 ≤ ‖σ • (xBar - x j) + g (x j)‖ ^ 2 := sq_nonneg _
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hσ.le, mul_pow,
        real_inner_smul_left] at hsq0
      nlinarith [real_inner_comm (xBar - x j) (g (x j))]
    by_cases hd0 : d j = 0
    · have hg0 : g (x j) = 0 := norm_eq_zero.1 (le_antisymm
        (by have hle := hnorm j; rw [hd0, norm_zero] at hle; nlinarith [norm_nonneg (g (x j))])
        (norm_nonneg _))
      have hfx : f (x j) - f xBar = 0 := by
        rw [hg0, norm_zero, sq, mul_zero] at hpl; nlinarith [sub_nonneg.2 (hmin (mem_univ (x j)))]
      rw [hstep j, hd0, smul_zero, add_zero, hfx, mul_zero]
    · have hdn_pos : 0 < ‖d j‖ := norm_pos_iff.2 hd0
      have hdesc_lt : ⟪g (x j), d j⟫ < 0 := by nlinarith [hdesc j, sq_pos_of_pos hdn_pos]
      have harm := armijoExp_spec (exists_armijo (hsmooth.hasFDerivAt (x j)) hδ0 hδ1 hμ1 hdesc_lt)
      have hα_ge : αMin ≤ δ ^ m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hmpos
        · rw [hm0, pow_zero]; exact min_le_left _ _
        · have hprev := armijoExp_min (f := f) (g := g) (δ := δ) (μ := μ)
            (x := x j) (d := d j) (Nat.sub_lt hmpos zero_lt_one)
          have hq := hsmooth.apply_le_add_inner_add_div_norm_sq (x j) (x j + δ ^ (m - 1) • d j)
          rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
            Real.norm_of_nonneg (pow_pos hδ0 (m - 1)).le, mul_pow] at hq
          have hle1 := mul_le_mul_of_nonneg_left
            (by linarith [hdesc j] : c₁ * ‖d j‖ ^ 2 ≤ -⟪g (x j), d j⟫)
            (mul_nonneg (sub_nonneg.2 hμ1.le) (pow_pos hδ0 (m - 1)).le)
          have hpos_sq : 0 < (δ ^ (m - 1)) ^ 2 * ‖d j‖ ^ 2 :=
            mul_pos (sq_pos_of_pos (pow_pos hδ0 _)) (sq_pos_of_pos hdn_pos)
          have hpos_f : 0 < δ ^ (m - 1) * ‖d j‖ ^ 2 :=
            mul_pos (pow_pos hδ0 _) (sq_pos_of_pos hdn_pos)
          have hgt : 2 * (1 - μ) * c₁ / (L + 1) < δ ^ (m - 1) := by rw [div_lt_iff₀ hL1]; nlinarith
          have hm_eq : δ ^ m = δ * δ ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 from (Nat.sub_add_cancel hmpos).symm, pow_succ']
          refine (min_le_right _ _).trans ?_
          rw [hm_eq, show 2 * δ * (1 - μ) * c₁ / (L + 1) = δ * (2 * (1 - μ) * c₁ / (L + 1)) by ring]
          exact mul_le_mul_of_nonneg_left hgt.le hδ0.le
      have hdec1 : f (x (j + 1)) ≤ f (x j) - μ * αMin * c₁ * ‖d j‖ ^ 2 := by
        rw [hstep j]
        have h1 := mul_le_mul_of_nonneg_left (hdesc j) (mul_nonneg hμ0.le (pow_pos hδ0 m).le)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_ge hμ0.le)
          (mul_nonneg hc₁.le (sq_nonneg ‖d j‖))
        linarith
      have hsq : c₂ ^ 2 * ‖g (x j)‖ ^ 2 ≤ ‖d j‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hc₂.le (norm_nonneg _)) (hnorm j) 2
      have hcoef1 : 0 ≤ μ * αMin * c₁ := by positivity
      have hcoef2 : 0 ≤ μ * αMin * c₁ * c₂ ^ 2 := by positivity
      nlinarith
  let q : ℝ := max 0 (1 - 2 * σ * μ * αMin * c₁ * c₂ ^ 2)
  have hq0 : 0 ≤ q := le_max_left _ _
  have hq1 : q < 1 := max_lt zero_lt_one (sub_lt_self 1 (by positivity))
  have hgap_le (j : ℕ) : f (x j) - f xBar ≤ q ^ j * (f (x 0) - f xBar) := by
    induction j with
    | zero => simp
    | succ j ih =>
        have hge : 0 ≤ f (x j) - f xBar := sub_nonneg.2 (hmin (mem_univ _))
        calc f (x (j + 1)) - f xBar
            ≤ q * (f (x j) - f xBar) :=
                (hstep_dec j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hge)
          _ ≤ q ^ (j + 1) * (f (x 0) - f xBar) :=
                (mul_le_mul_of_nonneg_left ih hq0).trans_eq (by rw [pow_succ']; ring)
  have hgap_tend : Tendsto (fun j ↦ f (x j) - f xBar) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ sub_nonneg.2 (hmin (mem_univ _))) hgap_le
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (f (x 0) - f xBar))
  have hgBar0 : g xBar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hx_tend : Tendsto x atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun j ↦ ‖x j - xBar‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (f := fun j ↦ ‖x j - xBar‖ ^ 2) (g := fun j ↦ (f (x j) - f xBar) / (σ / 2))
        (fun _ ↦ sq_nonneg _)
        (fun j ↦ by
          have hsc := hconv.add_add_le_of_hasFDerivWithinAt hxBarS (hxS j)
            (hsmooth.hasFDerivAt xBar).hasFDerivWithinAt
          simp only [hgBar0, map_zero, zero_apply, add_zero] at hsc
          rw [le_div_iff₀ (show (0 : ℝ) < σ / 2 by positivity)]; linarith)
        (by simpa using hgap_tend.div_const (σ / 2))
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_tend.sqrt
  exact ⟨hx_tend, by
    simpa [Function.comp_def, hgBar0] using (hsmooth.continuous_grad.tendsto xBar).comp hx_tend⟩

/-- **Sublevel-set eventual unit-step Armijo acceptance (`μ < 1 / 2`):**
when `StrongConvexOn S σ f` holds on `S` with `xBar ∈ S` and `x j ∈ S` eventually, `x j → xBar`,
and `‖x j + d j - xBar‖ = o(‖x j - xBar‖)`, unit steps are eventually accepted. -/
theorem ssn_eventually_unit_step_sublevel [FiniteDimensional ℝ E] {σ L δ μ : ℝ}
    {f : E → ℝ} {g : E → E} {S : Set E} {xBar : E} {x d : ℕ → E}
    (hσ : 0 < σ) (hconv : StrongConvexOn S σ f) (hxBarS : xBar ∈ S)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xBar)
    (hdir : ∃ D, HasRightDirDerivAt g D xBar) (hμ : μ < 1 / 2)
    (hx : Tendsto x atTop (𝓝 xBar)) (hxS : ∀ᶠ j in atTop, x j ∈ S)
    (hsuper : ∀ ε > 0, ∀ᶠ j in atTop, ‖x j + d j - xBar‖ ≤ ε * ‖x j - xBar‖) :
    ∀ᶠ j in atTop, f (x j + d j) ≤ f (x j) + μ * ⟪g (x j), d j⟫ ∧
      armijoExp f g δ μ (x j) (d j) = 0 := by
  obtain ⟨D, hD⟩ := hdir; have hg0 : g xBar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hglip : LipschitzWith (Real.toNNReal L) g := LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal L hsmooth.nonneg] using hsmooth.lipschitz u v
  let c : ℝ := (1 / 2 - μ) * σ; have hc : 0 < c := mul_pos (by linarith) hσ
  let ε : ℝ := c / 3; have hε : 0 < ε := by positivity
  let η : ℝ := min 1 (c / (3 * (L + 1) * (|μ| + 1)))
  have hη : 0 < η := lt_min one_pos (div_pos hc (by nlinarith [hsmooth.nonneg, abs_nonneg μ]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hD.eventually_norm_sub_le univ_mem hglip.lipschitzOnWith hε)
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 hx).eventually (Iio_mem_nhds hr),
    hxS, hsuper η hη] with j hlt hxjS hsup
  set e := x j - xBar; set w := x j + d j - xBar
  have hdw : d j = w - e := by simp only [w, e]; abel
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ ⟪g (xBar + t • e), e⟫) volume 0 1 :=
    ((hsmooth.continuous_grad.comp (continuous_const.add
      (continuous_id.smul continuous_const))).inner continuous_const).intervalIntegrable 0 1
  have hftc : f (x j) - f xBar = ∫ t in (0 : ℝ)..1, ⟪g (xBar + t • e), e⟫ := by
    have hderiv (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ ↦ f (xBar + s • e)) ⟪g (xBar + t • e), e⟫ t := by
      have hline : HasDerivAt (fun s : ℝ ↦ xBar + s • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add xBar
      simpa [Function.comp_def, innerSL_apply_apply] using
        (hsmooth.hasFDerivAt (xBar + t • e)).comp_hasDerivAt t hline
    simpa [e, add_sub_cancel] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g).symm
  have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (⟪D e, e⟫ - ε * ‖e‖ ^ 2) * t ≤ ⟪g (xBar + t • e), e⟫ := by
    have hmem : t • e ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg e) ht.2).trans_lt hlt
    have hsh : ‖g (xBar + t • e) - g xBar - D (t • e)‖ ≤ ε * ‖t • e‖ := hball hmem
    rw [hg0, sub_zero, hD.map_smul_nonneg ht.1, norm_smul, Real.norm_of_nonneg ht.1] at hsh
    have hcs : |⟪g (xBar + t • e) - t • D e, e⟫| ≤ ε * t * ‖e‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hsh (norm_nonneg e)).trans_eq (by ring))
    rw [inner_sub_left, real_inner_smul_left] at hcs; linarith [(abs_le.1 hcs).1]
  have hlow_int : 1 / 2 * ⟪D e, e⟫ - ε / 2 * ‖e‖ ^ 2 ≤ f (x j) - f xBar := by
    rw [hftc]; set a := ⟪D e, e⟫ - ε * ‖e‖ ^ 2
    have hint_l : IntervalIntegrable (fun t : ℝ ↦ a * t) volume 0 1 :=
      (continuous_const.mul continuous_id').intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_l hint_g hpt
    have hlhs := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ a * (t * t / 2)) (f' := fun t : ℝ ↦ a * t)
      (fun t _ ↦ by
        simpa [show a * ((1 * t + t * 1) / 2) = a * t by ring] using
          (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2).const_mul a) hint_l
    linarith
  have hDe_ge : ⟪g (x j), e⟫ - ε * ‖e‖ ^ 2 ≤ ⟪D e, e⟫ := by
    have hsh : ‖g (xBar + e) - g xBar - D e‖ ≤ ε * ‖e‖ :=
      hball (show e ∈ Metric.ball (0 : E) r by rwa [Metric.mem_ball, dist_zero_right])
    rw [hg0, sub_zero, show xBar + e = x j by simp [e]] at hsh
    have hcs : |⟪g (x j) - D e, e⟫| ≤ ε * ‖e‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hsh (norm_nonneg e)).trans_eq (by ring))
    rw [inner_sub_left] at hcs; linarith [(abs_le.1 hcs).2]
  have hfx_upp := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin (x j + d j)
  have hge_sc : σ * ‖e‖ ^ 2 ≤ ⟪g (x j), e⟫ := by
    have h1 := hconv.add_add_le_of_hasFDerivWithinAt hxjS hxBarS
      (hsmooth.hasFDerivAt (x j)).hasFDerivWithinAt
    have h2 := hconv.add_add_le_of_hasFDerivWithinAt hxBarS hxjS
      (hsmooth.hasFDerivAt xBar).hasFDerivWithinAt
    simp only [innerSL_apply_apply, hg0, inner_zero_left, add_zero] at h1 h2
    rw [show xBar - x j = -e by simp [e], inner_neg_right, norm_neg] at h1; linarith
  have hgw : |⟪g (x j), w⟫| ≤ L * η * ‖e‖ ^ 2 := by
    have hgl : ‖g (x j)‖ ≤ L * ‖e‖ := by simpa [hg0, e] using hsmooth.lipschitz (x j) xBar
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hgl hsup (norm_nonneg w)
      (mul_nonneg hsmooth.nonneg (norm_nonneg e))).trans_eq (by ring))
  have hw_sq : L / 2 * ‖w‖ ^ 2 ≤ L / 2 * η * ‖e‖ ^ 2 := by
    have hsq : ‖w‖ ^ 2 ≤ η ^ 2 * ‖e‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg w) hsup 2
    have hη2 : η ^ 2 ≤ η := by nlinarith [min_le_left 1 (c / (3 * (L + 1) * (|μ| + 1)))]
    exact (mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_right hη2 (sq_nonneg _)))
      (by positivity [hsmooth.nonneg])).trans_eq (by ring)
  have hμgw : -(μ * ⟪g (x j), w⟫) ≤ |μ| * L * η * ‖e‖ ^ 2 :=
    (neg_le_abs _).trans ((abs_mul μ _).trans_le
      ((mul_le_mul_of_nonneg_left hgw (abs_nonneg μ)).trans_eq (by ring)))
  have hη_bound : (L / 2 + |μ| * L) * η ≤ c / 3 := by
    have hL1 : 0 < L + 1 := by linarith [hsmooth.nonneg]
    have hμ1 : 0 < |μ| + 1 := by linarith [abs_nonneg μ]
    exact (mul_le_mul (by nlinarith [hsmooth.nonneg, abs_nonneg μ] :
        L / 2 + |μ| * L ≤ (L + 1) * (|μ| + 1)) (min_le_right _ _) hη.le
      (mul_nonneg hL1.le hμ1.le)).trans_eq (by field_simp [hL1.ne', hμ1.ne'])
  have harm : f (x j + d j) ≤ f (x j) + μ * ⟪g (x j), d j⟫ := by
    have hgd_split : ⟪g (x j), d j⟫ = ⟪g (x j), w⟫ - ⟪g (x j), e⟫ := by rw [hdw, inner_sub_right]
    have hdiff : f (x j + d j) - f (x j) - μ * ⟪g (x j), d j⟫ ≤
        -(1 / 2 - μ) * ⟪g (x j), e⟫ + (ε + (L / 2 + |μ| * L) * η) * ‖e‖ ^ 2 := by
      rw [hgd_split]; linarith
    have hneg : -(1 / 2 - μ) * ⟪g (x j), e⟫ ≤ -c * ‖e‖ ^ 2 := by simp only [c]; nlinarith
    have htot := mul_le_mul_of_nonneg_right
      (by simp only [ε]; linarith : ε + (L / 2 + |μ| * L) * η ≤ c) (sq_nonneg ‖e‖)
    linarith
  exact ⟨harm, armijoExp_eq_zero harm⟩

/-- **Sublevel-set global and local Q-superlinear convergence of damped inexact `SSN`:**
under `{y | f y ≤ f (x 0)} ⊆ S` and `StrongConvexOn S σ f` (`σ > 0`), an Armijo-damped inexact
`SSN` sequence converges globally, eventually accepts unit steps, and achieves rate `1 + τ`. -/
theorem ssn_superlinear_convergence_sublevel [FiniteDimensional ℝ E] {σ L δ μ τ m c₁ c₂ : ℝ}
    {f : E → ℝ} {g : E → E} {𝓜 : E → Set (E →L[ℝ] E)} {S : Set E} {xBar : E}
    {x d : ℕ → E} {H : ℕ → E →L[ℝ] E}
    (hσ : 0 < σ) (hsub : {y : E | f y ≤ f (x 0)} ⊆ S) (hconv : StrongConvexOn S σ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xBar)
    (hss : IsStronglySemismoothWrtAt g 𝓜 xBar)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 < μ) (hμ12 : μ < 1 / 2)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hm : 0 < m) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hH_mem : ∀ j, H j ∈ 𝓜 (x j)) (hH_coerc : ∀ j v, m * ‖v‖ ^ 2 ≤ ⟪H j v, v⟫)
    (hres : ∀ j, ‖H j (d j) + g (x j)‖ ≤ ‖g (x j)‖ ^ (1 + τ))
    (hdesc : ∀ j, ⟪g (x j), d j⟫ ≤ -c₁ * ‖d j‖ ^ 2)
    (hnorm : ∀ j, c₂ * ‖g (x j)‖ ≤ ‖d j‖)
    (hstep : ∀ j, x (j + 1) = x j + δ ^ (armijoExp f g δ μ (x j) (d j)) • d j) :
    Tendsto x atTop (𝓝 xBar) ∧ (∀ᶠ j in atTop, x (j + 1) = x j + d j) ∧
      (fun j ↦ ‖x (j + 1) - xBar‖) =O[atTop] (fun j ↦ ‖x j - xBar‖ ^ (1 + τ)) := by
  have hμ1 : μ < 1 := by linarith
  have hxBarS : xBar ∈ S := hsub (hmin (mem_univ (x 0)))
  have hxS :=
    (armijo_sublevel_invariant hsmooth hsub hδ0 hδ1 hμ0 hμ1 hc₁ (fun j _ ↦ hdesc j) hstep).2.2
  have hglob := ssn_global_convergence_sublevel hσ hsub hconv hsmooth hmin hδ0 hδ1 hμ0 hμ1
    hc₁ hc₂ hdesc hnorm hstep
  obtain ⟨Cloc, _, hloc⟩ := ssn_local_step_bound hsmooth (hsmooth.grad_eq_zero_of_isMin hmin)
    hss hm hτ0 hτ1 hglob.1 (.of_forall hH_mem) (.of_forall hH_coerc) (.of_forall hres)
  have hsuper : ∀ ε > 0, ∀ᶠ j in atTop, ‖x j + d j - xBar‖ ≤ ε * ‖x j - xBar‖ := fun ε hε ↦ by
    have hpow0 : Tendsto (fun j ↦ Cloc * ‖x j - xBar‖ ^ τ) atTop (𝓝 0) := by
      have h0 := (tendsto_iff_norm_sub_tendsto_zero.1 hglob.1).rpow_const (Or.inr hτ0.le)
      rw [Real.zero_rpow hτ0.ne'] at h0; simpa using h0.const_mul Cloc
    filter_upwards [hloc, hpow0.eventually (Iic_mem_nhds hε)] with j hj hle
    have hfac : ‖x j - xBar‖ ^ (1 + τ) = ‖x j - xBar‖ ^ τ * ‖x j - xBar‖ := by
      rcases (norm_nonneg (x j - xBar)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
      · rw [add_comm, Real.rpow_add hpos, Real.rpow_one]
    exact hj.trans ((by rw [hfac]; ring : _ = (Cloc * ‖x j - xBar‖ ^ τ) * ‖x j - xBar‖).trans_le
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))
  have hunit := ssn_eventually_unit_step_sublevel (δ := δ) hσ hconv hxBarS hsmooth hmin
    (isStronglySemismoothWrtAt_iff.1 hss).2.2.1 hμ12 hglob.1 (.of_forall hxS) hsuper
  have hstep1 : ∀ᶠ j in atTop, x (j + 1) = x j + d j :=
    hunit.mono fun j hj ↦ by rw [hstep j, hj.2, pow_zero, one_smul]
  refine ⟨hglob.1, hstep1, Asymptotics.isBigO_iff.2 ⟨Cloc, ?_⟩⟩
  filter_upwards [hstep1, hloc] with j hxj hlj
  rwa [hxj, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]

/-- **PCG/Galerkin specialization of `ssn_superlinear_convergence_sublevel`:**
under `{y | f y ≤ f (x 0)} ⊆ S`, `StrongConvexOn S σ f` (`σ > 0`), `‖H j‖ ≤ M`, Galerkin
orthogonality `⟪H j (d j) + g (x j), d j⟫ ≤ 0`, and
`‖H j (d j) + g (x j)‖ ≤ min γ (‖g (x j)‖ ^ (1 + τ))`, yields global and rate-`(1 + τ)` `SSN`. -/
theorem ssn_superlinear_convergence_galerkin_sublevel [FiniteDimensional ℝ E]
    {σ L δ μ γ τ m M : ℝ} {f : E → ℝ} {g : E → E} {𝓜 : E → Set (E →L[ℝ] E)} {S : Set E}
    {xBar : E} {x d : ℕ → E} {H : ℕ → E →L[ℝ] E}
    (hσ : 0 < σ) (hsub : {y : E | f y ≤ f (x 0)} ⊆ S) (hconv : StrongConvexOn S σ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xBar)
    (hss : IsStronglySemismoothWrtAt g 𝓜 xBar)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 < μ) (hμ12 : μ < 1 / 2)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hm : 0 < m) (hM0 : 0 < M)
    (hH_mem : ∀ j, H j ∈ 𝓜 (x j)) (hH_coerc : ∀ j v, m * ‖v‖ ^ 2 ≤ ⟪H j v, v⟫)
    (hH_bnd : ∀ j, ‖H j‖ ≤ M)
    (hres : ∀ j, ‖H j (d j) + g (x j)‖ ≤ min γ (‖g (x j)‖ ^ (1 + τ)))
    (hgal : ∀ j, ⟪H j (d j) + g (x j), d j⟫ ≤ 0)
    (hstep : ∀ j, x (j + 1) = x j + δ ^ (armijoExp f g δ μ (x j) (d j)) • d j) :
    Tendsto x atTop (𝓝 xBar) ∧ (∀ᶠ j in atTop, x (j + 1) = x j + d j) ∧
      (fun j ↦ ‖x (j + 1) - xBar‖) =O[atTop] (fun j ↦ ‖x j - xBar‖ ^ (1 + τ)) := by
  let ρ : ℝ := γ ^ (τ / (1 + τ))
  have hρ1 : ρ < 1 := (min_rpow_le_rpow_mul le_rfl hγ0 hγ1 hτ0).2
  refine ssn_superlinear_convergence_sublevel hσ hsub hconv hsmooth hmin hss hδ0 hδ1 hμ0 hμ12
    hτ0 hτ1 hm hm (div_pos (sub_pos.2 hρ1) hM0) hH_mem hH_coerc
    (fun j ↦ (hres j).trans (min_le_right _ _))
    (fun j ↦ inner_grad_le_of_galerkin (hH_coerc j) (hgal j)) (fun j ↦ ?_) hstep
  have hrel := (min_rpow_le_rpow_mul (norm_nonneg (g (x j))) hγ0 hγ1 hτ0).1
  have hmul := mul_norm_grad_le_of_norm_residual_le (hH_bnd j) ((hres j).trans hrel)
  rw [div_mul_eq_mul_div, div_le_iff₀ hM0]; linarith

end SublevelConvergence

section Witnesses

/-- **Composite nonsmooth strong-semismoothness witness on `EuclideanSpace ℝ (Fin 2)`:**
composing `projLinfBall 1` with the nonlinear `C²` map `G₁(x₀, x₁) = (x₀ + x₁², x₁)` at `(1, 0)`
is non-affine and non-differentiable at `(1, 0)`, yet strongly semismooth via the chain rule. -/
theorem exists_stronglySemismooth_comp_nonsmooth_fin2 :
    ∃ (G₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)), ContDiff ℝ 2 G₁ ∧
      (∃ u : EuclideanSpace ℝ (Fin 2), G₁ ((2 : ℝ) • u) - G₁ 0 ≠ (2 : ℝ) • (G₁ u - G₁ 0)) ∧
      ¬ DifferentiableAt ℝ (projLinfBall 1 ∘ G₁) x₀ ∧
      IsStronglySemismoothWrtAt (projLinfBall 1 ∘ G₁)
        (compJacobianSet (projLinfBallJacobian 1) (fun y ↦ {fderiv ℝ G₁ y}) G₁) x₀ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let G₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x + (π₁ x ^ 2) • e₀
  have hG₁_c2 : ContDiff ℝ 2 G₁ := contDiff_id.add ((π₁.contDiff.pow 2).smul contDiff_const)
  refine ⟨G₁, e₀, hG₁_c2, ⟨e₁, ?_⟩, ?_,
    (isStronglySemismoothWrtAt_projLinfBall zero_le_one (G₁ e₀)).comp
      (isStronglySemismoothWrtAt_of_contDiff hG₁_c2 e₀)⟩
  · intro haff
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) haff
    simp only [G₁, e₀, e₁, π₁, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      PiLp.proj_apply, smul_eq_mul] at h0; norm_num at h0
  · intro hdiff
    have hproj (y : EuclideanSpace ℝ (Fin 2)) : projLinfBall 1 y 0 = max (-1 : ℝ) (min 1 (y 0)) :=
      projBox_apply (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) y 0
    have hdir := hdiff.hasFDerivAt.hasRightDirDerivAt
    have hpos := ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto _).comp (hdir e₀)
    have hneg := ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto _).comp (hdir (-e₀))
    have hval1 : fderiv ℝ (projLinfBall 1 ∘ G₁) e₀ e₀ 0 = 0 := by
      refine tendsto_nhds_unique hpos (tendsto_nhds_of_eventually_eq ?_)
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [Function.comp_apply, G₁, e₀, π₁, hproj, min_eq_left (by linarith : (1 : ℝ) ≤ 1 + t)]
    have hval2 : fderiv ℝ (projLinfBall 1 ∘ G₁) e₀ (-e₀) 0 = -1 := by
      refine tendsto_nhds_unique hneg (tendsto_nhds_of_eventually_eq ?_)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have hcoord : ((projLinfBall 1 ∘ G₁) (e₀ + t • (-e₀))) 0 = 1 - t := by
        simp only [Function.comp_apply, hproj, G₁, e₀, π₁, PiLp.add_apply, PiLp.smul_apply,
          PiLp.neg_apply, PiLp.proj_apply, smul_eq_mul]; norm_num
        rw [show (1 : ℝ) + -t = 1 - t by ring, min_eq_right (by linarith [ht.1]),
          max_eq_right (by linarith [ht.2])]
      have hcoord0 : ((projLinfBall 1 ∘ G₁) e₀) 0 = 1 := by simp [hproj, G₁, e₀, π₁]
      change t⁻¹ * (((projLinfBall 1 ∘ G₁) (e₀ + t • (-e₀))) 0 -
        ((projLinfBall 1 ∘ G₁) e₀) 0) = -1
      rw [hcoord, hcoord0]; field_simp [ht.1.ne']; ring
    linarith [show fderiv ℝ (projLinfBall 1 ∘ G₁) e₀ (-e₀) 0 =
      -(fderiv ℝ (projLinfBall 1 ∘ G₁) e₀ e₀ 0) by simp]

/-- **Sublevel-strongly-convex vs. globally-strongly-convex separation witness on
`EuclideanSpace ℝ (Fin 2)`:** `f(x) = √(‖x‖² + 1)` is `1`-smooth with global minimizer `0` and
strongly semismooth gradient, fails `StrongConvexOn Set.univ σ f` for all `σ > 0`, yet for
`x₀ = (1, 0)` has `{y | f y ≤ f x₀} ⊆ Metric.closedBall 0 1` and is strongly convex on that ball. -/
theorem exists_sublevel_strongConvex_not_univ_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ √(‖x‖ ^ 2 + 1)
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ (√(‖x‖ ^ 2 + 1))⁻¹ • x
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f Set.univ 0 ∧
      IsStronglySemismoothWrtAt g (fun y ↦ {fderiv ℝ g y}) 0 ∧
      (∀ σ > 0, ¬ StrongConvexOn Set.univ σ f) ∧ x₀ ≠ 0 ∧
      {y | f y ≤ f x₀} ⊆ Metric.closedBall 0 1 ∧
      StrongConvexOn (Metric.closedBall 0 1) (((√2) ^ 3)⁻¹) f := by
  intro f g x₀
  have hs_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < f x := Real.sqrt_pos.2 (by positivity)
  have hs_sq (x : EuclideanSpace ℝ (Fin 2)) : f x ^ 2 = ‖x‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hs_ge1 (x : EuclideanSpace ℝ (Fin 2)) : 1 ≤ f x :=
    Real.one_le_sqrt.2 (by linarith [sq_nonneg ‖x‖])
  have hf_c2 : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.2 fun x ↦
    (Real.contDiffAt_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) one_pos).ne').comp x
      (((contDiff_norm_sq ℝ).add contDiff_const).contDiffAt)
  have hg_c2 : ContDiff ℝ 2 g := (hf_c2.inv fun x ↦ (hs_pos x).ne').smul contDiff_id
  have hf_deriv (x : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt f (innerSL ℝ (g x)) x := by
    have hnsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 + 1)
        ((2 : ℝ) • innerSL ℝ x) x :=
      ((((TauCeti.hasLipschitzGrad_half_norm_sq
        (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt x).const_mul (2 : ℝ)).add_const
        (1 : ℝ)).congr_of_eventuallyEq (.of_forall fun z ↦ by simp; ring) |>.congr_fderiv
        (by ext v; simp [smul_eq_mul])
    refine ((Real.hasDerivAt_sqrt
      (add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) one_pos).ne').comp_hasFDerivAt x hnsq).congr_fderiv
      (by ext v; have hne := (hs_pos x).ne'
          simp only [g, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
          field_simp [hne])
  have hsmooth : TauCeti.HasLipschitzGrad 1 f g := by
    rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨zero_le_one, hf_deriv, fun x y ↦ ?_⟩
    rw [one_mul]; set a := ‖x‖ ^ 2; set b := ‖y‖ ^ 2
    have hpoly : (a + b + 2 * a * b) ^ 2 ≤ ((f x * f y) * (a + b)) ^ 2 := by
      rw [mul_pow, mul_pow, hs_sq x, hs_sq y]
      have hid : (a + 1) * (b + 1) * (a + b) ^ 2 - (a + b + 2 * a * b) ^ 2 =
          (a - b) ^ 2 * (a * b + a + b) := by ring
      linarith [mul_nonneg (sq_nonneg (a - b)) (by positivity : 0 ≤ a * b + a + b)]
    have hab_le := le_of_sq_le_sq hpoly (by positivity)
    have hvec : ‖f y • x - f x • y‖ ^ 2 ≤ f x * f y * ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (hs_pos y).le,
        Real.norm_of_nonneg (hs_pos x).le, mul_pow, mul_pow, hs_sq x, hs_sq y,
        real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]; linarith
    have hp_pos : 0 < f x * f y := mul_pos (hs_pos x) (hs_pos y)
    have hp_ge1 : 1 ≤ f x * f y := one_le_mul_of_one_le_of_one_le (hs_ge1 x) (hs_ge1 y)
    have hg_id : g x - g y = (f x * f y)⁻¹ • (f y • x - f x • y) := by
      have hx0 : √(‖x‖ ^ 2 + 1) ≠ 0 := (hs_pos x).ne'
      have hy0 : √(‖y‖ ^ 2 + 1) ≠ 0 := (hs_pos y).ne'
      simp only [g, f, smul_sub, smul_smul]; congr 1 <;> (congr 1; field_simp [hx0, hy0])
    have hsq_le : ‖g x - g y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [hg_id, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp_pos.le), mul_pow]
      refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hp_pos)
      rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hp_pos.ne'), one_mul]
      exact hvec.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
    exact le_of_sq_le_sq hsq_le (norm_nonneg _)
  have hmin : IsMinOn f Set.univ 0 := fun x _ ↦ by simp [f]
  have hnot_sc (σ : ℝ) (hσ : 0 < σ) : ¬ StrongConvexOn Set.univ σ f := fun hsc ↦ by
    let t : ℝ := 2 / σ + 1; have ht : 0 < t := by positivity
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
    have hnorm_z : ‖z‖ = t := by
      rw [PiLp.norm_eq_of_L2]; simp [z, Fin.sum_univ_two, Real.sqrt_sq ht.le]
    have hlow := hsc.half_mul_norm_sub_sq_le_of_isMin hmin z
    have hupp : f z ≤ t + 1 := (Real.sqrt_le_sqrt (by rw [hnorm_z]; nlinarith)).trans_eq
      (Real.sqrt_sq (by positivity : 0 ≤ t + 1))
    rw [sub_zero, hnorm_z, show f 0 = 1 by simp [f]] at hlow
    have hgt : 2 < σ * t := by simp only [t]; field_simp [hσ.ne']; linarith
    nlinarith
  have hx₀_norm : ‖x₀‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [x₀, Fin.sum_univ_two]
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hx₀_norm; norm_num at hx₀_norm
  have hsub : {y | f y ≤ f x₀} ⊆ Metric.closedBall 0 1 := fun y hy ↦ by
    have hsq_le := pow_le_pow_left₀ (hs_pos y).le hy 2
    rw [hs_sq y, hs_sq x₀, hx₀_norm] at hsq_le
    simpa [Metric.mem_closedBall, dist_zero_right] using
      le_of_sq_le_sq (by linarith : ‖y‖ ^ 2 ≤ 1 ^ 2) zero_le_one
  have hsc_ball : StrongConvexOn (Metric.closedBall 0 1) (((√2) ^ 3)⁻¹) f := by
    let σ : ℝ := ((√2) ^ 3)⁻¹
    have hquad (z w : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ Metric.closedBall 0 1)
        (hw : w ∈ Metric.closedBall 0 1) :
        f z + ⟪g z, w - z⟫ + σ / 2 * ‖w - z‖ ^ 2 ≤ f w := by
      have hnz : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hnw : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have hfz_le : f z ≤ √2 := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg z])
      have hfw_le : f w ≤ √2 := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg w])
      have hcs : ⟪z, w⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg ⟪z, w⟫) (abs_real_inner_le_norm z w) 2
      have hnum : ‖w - z‖ ^ 2 ≤ (f z * f w) ^ 2 - (⟪z, w⟫ + 1) ^ 2 := by
        rw [mul_pow, hs_sq z, hs_sq w, norm_sub_sq_real, real_inner_comm z w]
        have hid : (‖z‖ ^ 2 + 1) * (‖w‖ ^ 2 + 1) - (⟪z, w⟫ + 1) ^ 2 -
            (‖w‖ ^ 2 - 2 * ⟪z, w⟫ + ‖z‖ ^ 2) = ‖z‖ ^ 2 * ‖w‖ ^ 2 - ⟪z, w⟫ ^ 2 := by ring
        linarith
      have hzw_le : ⟪z, w⟫ + 1 ≤ f z * f w := by
        have h2 : (‖z‖ * ‖w‖ + 1) ^ 2 ≤ (f z * f w) ^ 2 := by
          rw [mul_pow, hs_sq z, hs_sq w]; nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
        exact (by linarith [real_inner_le_norm z w] : ⟪z, w⟫ + 1 ≤ ‖z‖ * ‖w‖ + 1).trans
          (le_of_sq_le_sq h2 (by positivity))
      have hden_le : f z * (f z * f w + (⟪z, w⟫ + 1)) ≤ 2 * (√2) ^ 3 := by
        have hp1 := mul_le_mul hfz_le hfw_le (hs_pos w).le (Real.sqrt_nonneg 2)
        have hp2 := mul_le_mul hfz_le hp1 (mul_nonneg (hs_pos z).le (hs_pos w).le)
          (Real.sqrt_nonneg 2)
        exact (mul_le_mul_of_nonneg_left
          (by linarith : f z * f w + (⟪z, w⟫ + 1) ≤ 2 * (f z * f w)) (hs_pos z).le).trans
          (by linarith [show √2 * (√2 * √2) = (√2) ^ 3 by ring])
      have hident : f z * (f w - f z - ⟪g z, w - z⟫) = f z * f w - (⟪z, w⟫ + 1) := by
        have hmul : f z * (f z)⁻¹ = 1 := mul_inv_cancel₀ (hs_pos z).ne'
        simp only [g, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
        calc f z * (f w - f z - ((f z)⁻¹ * ⟪z, w⟫ - (f z)⁻¹ * ‖z‖ ^ 2))
            = f z * f w - f z ^ 2 - (f z * (f z)⁻¹) * (⟪z, w⟫ - ‖z‖ ^ 2) := by ring
          _ = f z * f w - (⟪z, w⟫ + 1) := by rw [hmul, hs_sq z]; ring
      have hdiff_prod : f z * (f z * f w + (⟪z, w⟫ + 1)) * (f w - f z - ⟪g z, w - z⟫) =
          (f z * f w) ^ 2 - (⟪z, w⟫ + 1) ^ 2 := by
        rw [show f z * (f z * f w + (⟪z, w⟫ + 1)) * (f w - f z - ⟪g z, w - z⟫) =
          (f z * f w + (⟪z, w⟫ + 1)) * (f z * (f w - f z - ⟪g z, w - z⟫)) by ring, hident]; ring
      have hfw_ge : 0 ≤ f w - f z - ⟪g z, w - z⟫ :=
        nonneg_of_mul_nonneg_right (by linarith [hident, hzw_le]) (hs_pos z)
      have hmain : ‖w - z‖ ^ 2 ≤ (2 * (√2) ^ 3) * (f w - f z - ⟪g z, w - z⟫) :=
        hnum.trans (hdiff_prod ▸ mul_le_mul_of_nonneg_right hden_le hfw_ge)
      have hc2 : 0 < 2 * (√2) ^ 3 := by positivity
      have hdiv : σ / 2 * ‖w - z‖ ^ 2 ≤ f w - f z - ⟪g z, w - z⟫ := by
        simp only [σ]
        rw [div_eq_mul_inv, ← mul_inv, mul_comm ((√2) ^ 3) 2, inv_mul_le_iff₀ hc2]; linarith
      linarith
    refine ⟨convex_closedBall 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set z := a • x + b • y
    have hz : z ∈ Metric.closedBall 0 1 := (convex_closedBall 0 1) hx hy ha hb hab
    have hzx := hquad z x hz hx; have hzy := hquad z y hz hy
    have hxz : x - z = b • (x - y) := by
      rw [show x - z = (a + b) • x - (a • x + b • y) by rw [hab, one_smul], add_smul, smul_sub]
      abel
    have hyz : y - z = -(a • (x - y)) := by
      rw [show y - z = (a + b) • y - (a • x + b • y) by rw [hab, one_smul], add_smul, smul_sub]
      abel
    rw [hxz, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hb, mul_pow] at hzx
    rw [hyz, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg ha, mul_pow] at hzy
    have ha_mul := mul_le_mul_of_nonneg_left hzx ha; have hb_mul := mul_le_mul_of_nonneg_left hzy hb
    have h1 : (a + b) * f z = f z := by rw [hab, one_mul]
    have h2 : a * b ^ 2 + b * a ^ 2 = a * b := by
      rw [show a * b ^ 2 + b * a ^ 2 = a * b * (a + b) by ring, hab, mul_one]
    have hlin : (a + b) * f z + (a * b ^ 2 + b * a ^ 2) * (σ / 2 * ‖x - y‖ ^ 2) ≤
        a * f x + b * f y := by linarith
    rw [h1, h2] at hlin; simp only [smul_eq_mul, σ] at hlin ⊢; linarith
  exact ⟨hsmooth, hmin, isStronglySemismoothWrtAt_of_contDiff hg_c2 0, hnot_sc,
    hx₀_ne, hsub, hsc_ball⟩

end Witnesses

end Optimization
