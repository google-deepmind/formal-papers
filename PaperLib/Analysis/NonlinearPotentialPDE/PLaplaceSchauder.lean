/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceVariation
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Basic
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundaryData
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundedDomain
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.CurvedBoundary
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.FlatBoundary
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Global
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Interval
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Line
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Morrey
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.ZeroOrder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.MeasureTheory.Function.LocalRepresentative
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Interior `C^{2,α}` and half-space `C²` Schauder regularity for the metric `p`-Laplacian

This module upgrades the linearized `H¹` variational equation from `PLaplaceVariation` into
classical higher regularity for `C^{1,α}` weak solutions of the nondegenerate metric `p`-Laplace
equation `-div(ρ A_G(∇v)) = f`:

* `exists_contDiffOn_one_holder_grad_inner_of_weakMetricPLaplace`: directional `C^{1,α}`
  regularity of `x ↦ ⟪∇v x, e⟫_ℝ` along any unit direction `e` in which `ρ, G` have `α`-Hölder
  directional derivatives.
* `contDiffOn_two_and_div_eq_of_weakMetricPLaplace`: interior `C^{2,α}` regularity and the
  pointwise divergence-form PDE on any strictly smaller ball.
* `contDiffOn_two_halfSpace_and_div_eq_of_weakMetricPLaplace`: half-space `C²` regularity up
  to `{x 0 = 0}` and the boundary pointwise divergence-form PDE, obtained by combining tangential
  `C^{1,α}` regularity with the nondegenerate normal component of the PDE on the open upper
  half-ball.
-/

public section

noncomputable section

open InnerProductSpace Filter LineDeriv MeasureTheory Metric Set Topology TopologicalSpace
open TauCeti.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal

namespace TauCeti.PDE

variable {n : ℕ}

/-! ### 1. Hölder Algebra and Chain-Rule Helpers -/

section HolderHelpers

private lemma euclideanSpace_sum_single (w : EuclideanSpace ℝ (Fin (n + 1))) :
    w = ∑ k : Fin (n + 1), ⟪w, EuclideanSpace.single k (1 : ℝ)⟫_ℝ •
      EuclideanSpace.single k (1 : ℝ) := by
  simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right] using
    ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr w).symm

private lemma holderOnWith_of_norm_sub_le {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] {S : Set E} {α : ℝ≥0} {C : ℝ} (hC : 0 ≤ C) {f : E → F}
    (hf : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * dist x y ^ (α : ℝ)) :
    HolderOnWith C.toNNReal α f S := by
  intro x hx y hy
  rw [edist_dist, edist_dist, dist_eq_norm,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal C hC, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hf x hx y hy)

private lemma norm_sub_le_of_holderOnWith {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] {S : Set E} {K α : ℝ≥0} {f : E → F}
    (hf : HolderOnWith K α f S) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f x - f y‖ ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
  simpa only [dist_eq_norm] using hf.dist_le_of_le hx hy le_rfl

private lemma exists_holderOnWith_add {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] {S : Set E} {α K₁ K₂ : ℝ≥0} {f₁ f₂ : E → F}
    (h₁ : HolderOnWith K₁ α f₁ S) (h₂ : HolderOnWith K₂ α f₂ S) :
    ∃ K : ℝ≥0, HolderOnWith K α (fun x ↦ f₁ x + f₂ x) S := by
  refine ⟨((K₁ : ℝ) + K₂).toNNReal, holderOnWith_of_norm_sub_le (by positivity) fun x hx y hy ↦ ?_⟩
  have h1 := norm_sub_le_of_holderOnWith h₁ hx hy
  have h2 := norm_sub_le_of_holderOnWith h₂ hx hy
  calc ‖(f₁ x + f₂ x) - (f₁ y + f₂ y)‖ = ‖(f₁ x - f₁ y) + (f₂ x - f₂ y)‖ := by abel_nf
    _ ≤ ‖f₁ x - f₁ y‖ + ‖f₂ x - f₂ y‖ := norm_add_le _ _
    _ ≤ (K₁ : ℝ) * dist x y ^ (α : ℝ) + K₂ * dist x y ^ (α : ℝ) := add_le_add h1 h2
    _ = ((K₁ : ℝ) + K₂) * dist x y ^ (α : ℝ) := by ring

private lemma exists_holderOnWith_neg {E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] {S : Set E} {α K : ℝ≥0} {f : E → F}
    (hf : HolderOnWith K α f S) :
    ∃ K' : ℝ≥0, HolderOnWith K' α (fun x ↦ -f x) S := by
  refine ⟨(K : ℝ).toNNReal, holderOnWith_of_norm_sub_le K.coe_nonneg fun x hx y hy ↦ ?_⟩
  calc ‖-f x - -f y‖ = ‖-(f x - f y)‖ := by abel_nf
    _ = ‖f x - f y‖ := norm_neg _
    _ ≤ (K : ℝ) * dist x y ^ (α : ℝ) := norm_sub_le_of_holderOnWith hf hx hy

private lemma exists_holderOnWith_smul {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {α K_c K_v : ℝ≥0} {M_c M_v : ℝ}
    (hMc : 0 ≤ M_c) (hMv : 0 ≤ M_v) {c : E → ℝ} {v : E → F}
    (hcb : ∀ x ∈ S, |c x| ≤ M_c) (hvb : ∀ x ∈ S, ‖v x‖ ≤ M_v)
    (hch : HolderOnWith K_c α c S) (hvh : HolderOnWith K_v α v S) :
    ∃ K : ℝ≥0, HolderOnWith K α (fun x ↦ c x • v x) S := by
  refine ⟨((K_c : ℝ) * M_v + M_c * K_v).toNNReal,
    holderOnWith_of_norm_sub_le (by positivity) fun x hx y hy ↦ ?_⟩
  have hc := norm_sub_le_of_holderOnWith hch hx hy
  rw [Real.norm_eq_abs] at hc
  have hv := norm_sub_le_of_holderOnWith hvh hx hy
  calc ‖c x • v x - c y • v y‖
      = ‖(c x - c y) • v x + c y • (v x - v y)‖ := by rw [sub_smul, smul_sub]; abel_nf
    _ ≤ ‖(c x - c y) • v x‖ + ‖c y • (v x - v y)‖ := norm_add_le _ _
    _ = |c x - c y| * ‖v x‖ + |c y| * ‖v x - v y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ((K_c : ℝ) * dist x y ^ (α : ℝ)) * M_v + M_c * ((K_v : ℝ) * dist x y ^ (α : ℝ)) :=
        add_le_add (mul_le_mul hc (hvb x hx) (norm_nonneg _) (by positivity))
          (mul_le_mul (hcb y hy) hv (norm_nonneg _) hMc)
    _ = ((K_c : ℝ) * M_v + M_c * K_v) * dist x y ^ (α : ℝ) := by ring

private lemma exists_holderOnWith_clm_apply {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {α K_T K_v : ℝ≥0} {M_T M_v : ℝ}
    (hMT : 0 ≤ M_T) (hMv : 0 ≤ M_v) {T : E → (F →L[ℝ] F)} {v : E → F}
    (hTb : ∀ x ∈ S, ‖T x‖ ≤ M_T) (hvb : ∀ x ∈ S, ‖v x‖ ≤ M_v)
    (hTh : HolderOnWith K_T α T S) (hvh : HolderOnWith K_v α v S) :
    ∃ K : ℝ≥0, HolderOnWith K α (fun x ↦ T x (v x)) S := by
  refine ⟨((K_T : ℝ) * M_v + M_T * K_v).toNNReal,
    holderOnWith_of_norm_sub_le (by positivity) fun x hx y hy ↦ ?_⟩
  have hT := norm_sub_le_of_holderOnWith hTh hx hy
  have hv := norm_sub_le_of_holderOnWith hvh hx hy
  calc ‖T x (v x) - T y (v y)‖
      = ‖(T x - T y) (v x) + T y (v x - v y)‖ := by simp [map_sub]
    _ ≤ ‖(T x - T y) (v x)‖ + ‖T y (v x - v y)‖ := norm_add_le _ _
    _ ≤ ‖T x - T y‖ * ‖v x‖ + ‖T y‖ * ‖v x - v y‖ :=
        add_le_add ((T x - T y).le_opNorm _) ((T y).le_opNorm _)
    _ ≤ ((K_T : ℝ) * dist x y ^ (α : ℝ)) * M_v + M_T * ((K_v : ℝ) * dist x y ^ (α : ℝ)) :=
        add_le_add (mul_le_mul hT (hvb x hx) (norm_nonneg _) (by positivity))
          (mul_le_mul (hTb y hy) hv (norm_nonneg _) hMT)
    _ = ((K_T : ℝ) * M_v + M_T * K_v) * dist x y ^ (α : ℝ) := by ring

private lemma exists_holderOnWith_inner {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : Set E} {α K_u K_v : ℝ≥0} {M_u M_v : ℝ}
    (hMu : 0 ≤ M_u) (hMv : 0 ≤ M_v) {u v : E → F}
    (hub : ∀ x ∈ S, ‖u x‖ ≤ M_u) (hvb : ∀ x ∈ S, ‖v x‖ ≤ M_v)
    (huh : HolderOnWith K_u α u S) (hvh : HolderOnWith K_v α v S) :
    ∃ K : ℝ≥0, HolderOnWith K α (fun x ↦ ⟪u x, v x⟫_ℝ) S := by
  refine ⟨((K_u : ℝ) * M_v + M_u * K_v).toNNReal,
    holderOnWith_of_norm_sub_le (by positivity) fun x hx y hy ↦ ?_⟩
  have hu := norm_sub_le_of_holderOnWith huh hx hy
  have hv := norm_sub_le_of_holderOnWith hvh hx hy
  rw [Real.norm_eq_abs]
  calc |⟪u x, v x⟫_ℝ - ⟪u y, v y⟫_ℝ|
      = |⟪u x - u y, v x⟫_ℝ + ⟪u y, v x - v y⟫_ℝ| := by
        rw [inner_sub_left, inner_sub_right]; ring_nf
    _ ≤ |⟪u x - u y, v x⟫_ℝ| + |⟪u y, v x - v y⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖u x - u y‖ * ‖v x‖ + ‖u y‖ * ‖v x - v y‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ((K_u : ℝ) * dist x y ^ (α : ℝ)) * M_v + M_u * ((K_v : ℝ) * dist x y ^ (α : ℝ)) :=
        add_le_add (mul_le_mul hu (hvb x hx) (norm_nonneg _) (by positivity))
          (mul_le_mul (hub y hy) hv (norm_nonneg _) hMu)
    _ = ((K_u : ℝ) * M_v + M_u * K_v) * dist x y ^ (α : ℝ) := by ring

private lemma exists_holderOnWith_rpow_of_Icc {E : Type*} [PseudoMetricSpace E]
    {S : Set E} {α K_q : ℝ≥0} {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) {q : E → ℝ}
    (hqb : ∀ x ∈ S, a ≤ q x ∧ q x ≤ b) (hqh : HolderOnWith K_q α q S) :
    ∃ K : ℝ≥0, HolderOnWith K α (fun x ↦ q x ^ s) S := by
  let L := |s| * max (a ^ (s - 1)) (b ^ (s - 1))
  have hL : 0 ≤ L := by
    refine mul_nonneg (abs_nonneg _) ?_
    exact (Real.rpow_pos_of_pos ha _).le.trans (le_max_left _ _)
  refine ⟨(L * K_q).toNNReal,
    holderOnWith_of_norm_sub_le (by positivity) fun x hx y hy ↦ ?_⟩
  rw [Real.norm_eq_abs]
  have h1 := abs_rpow_sub_rpow_le ha hab (s := s) ⟨(hqb x hx).1, (hqb x hx).2⟩
    ⟨(hqb y hy).1, (hqb y hy).2⟩
  have h2 := norm_sub_le_of_holderOnWith hqh hx hy
  rw [Real.norm_eq_abs] at h2
  calc |q x ^ s - q y ^ s| ≤ L * |q x - q y| := h1
    _ ≤ L * ((K_q : ℝ) * dist x y ^ (α : ℝ)) := mul_le_mul_of_nonneg_left h2 hL
    _ = L * K_q * dist x y ^ (α : ℝ) := by ring

private lemma exists_holderOnWith_linearized_rhs
    {p m_ρ M_ρ M_dρ m_G M_G M_dG c₀ M_v M_f : ℝ} {α : ℝ≥0}
    (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hMdρ : 0 ≤ M_dρ)
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G) (hMdG : 0 ≤ M_dG)
    (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v) (hMf : 0 ≤ M_f)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {e : EuclideanSpace ℝ (Fin (n + 1))}
    {ρ dρ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G dG : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {K_ρ K_dρ K_G K_dG K_g K_f : ℝ≥0}
    (hρb : ∀ x ∈ S, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ)
    (hdρb : ∀ x ∈ S, |dρ x| ≤ M_dρ)
    (hGs : ∀ x ∈ S, (G x).toLinearMap.IsSymmetric)
    (hGe : ∀ x ∈ S, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)
    (hdGb : ∀ x ∈ S, ‖dG x‖ ≤ M_dG)
    (hgb : ∀ x ∈ S, c₀ ≤ ‖g x‖ ∧ ‖g x‖ ≤ M_v)
    (hfb : ∀ x ∈ S, |f x| ≤ M_f)
    (hρh : HolderOnWith K_ρ α ρ S) (hdρh : HolderOnWith K_dρ α dρ S)
    (hGh : HolderOnWith K_G α G S) (hdGh : HolderOnWith K_dG α dG S)
    (hgh : HolderOnWith K_g α g S) (hfh : HolderOnWith K_f α f S) :
    ∃ K : ℝ≥0, HolderOnWith K α
      (fun x ↦ -(dρ x • metricPLaplaceVec p (G x) (g x) +
        ρ x • metricPLaplaceMetricDeriv p (G x) (dG x) (g x) + f x • e)) S := by
  have hMG0 : 0 ≤ M_G := hmG.le.trans hMG
  have hMρ0 : 0 ≤ M_ρ := hmρ.le.trans hMρ
  have hMv0 : 0 ≤ M_v := hc₀.le.trans hcM
  let a := m_G * c₀ ^ 2
  let b := M_G * M_v ^ 2
  have ha : 0 < a := mul_pos hmG (sq_pos_of_pos hc₀)
  have hab : a ≤ b := mul_le_mul hMG (pow_le_pow_left₀ hc₀.le hcM 2) (sq_nonneg _) hMG0
  have hGop : ∀ x ∈ S, ‖G x‖ ≤ M_G := fun x hx ↦
    opNorm_le_of_isSymmetric_quadratic_le hmG hMG (hGs x hx)
      (fun ξ ↦ (hGe x hx ξ).1) (fun ξ ↦ (hGe x hx ξ).2)
  have hGg_b : ∀ x ∈ S, ‖G x (g x)‖ ≤ M_G * M_v := fun x hx ↦
    ((G x).le_opNorm _).trans (mul_le_mul (hGop x hx) (hgb x hx).2 (norm_nonneg _) hMG0)
  have hdGg_b : ∀ x ∈ S, ‖dG x (g x)‖ ≤ M_dG * M_v := fun x hx ↦
    ((dG x).le_opNorm _).trans (mul_le_mul (hdGb x hx) (hgb x hx).2 (norm_nonneg _) hMdG)
  have hq_b : ∀ x ∈ S, a ≤ ⟪G x (g x), g x⟫_ℝ ∧ ⟪G x (g x), g x⟫_ℝ ≤ b := fun x hx ↦
    ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le (hgb x hx).1 2) hmG.le).trans
        (hGe x hx _).1,
      (hGe x hx _).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgb x hx).2 2) hMG0)⟩
  obtain ⟨K_Gg, hGg_h⟩ := exists_holderOnWith_clm_apply hMG0 hMv0 hGop (fun x hx ↦ (hgb x hx).2)
    hGh hgh
  obtain ⟨K_dGg, hdGg_h⟩ := exists_holderOnWith_clm_apply hMdG hMv0 hdGb (fun x hx ↦ (hgb x hx).2)
    hdGh hgh
  obtain ⟨K_q, hq_h⟩ := exists_holderOnWith_inner (by positivity) hMv0 hGg_b
    (fun x hx ↦ (hgb x hx).2) hGg_h hgh
  obtain ⟨K_dq, hdq_h⟩ := exists_holderOnWith_inner (by positivity) hMv0 hdGg_b
    (fun x hx ↦ (hgb x hx).2) hdGg_h hgh
  obtain ⟨K_q2, hq2_h⟩ := exists_holderOnWith_rpow_of_Icc ha hab (s := (p - 2) / 2) hq_b hq_h
  obtain ⟨K_q4, hq4_h⟩ := exists_holderOnWith_rpow_of_Icc ha hab (s := (p - 4) / 2) hq_b hq_h
  let R2 := max (a ^ ((p - 2) / 2)) (b ^ ((p - 2) / 2))
  let R4 := max (a ^ ((p - 4) / 2)) (b ^ ((p - 4) / 2))
  have hR2 : 0 ≤ R2 := (Real.rpow_pos_of_pos ha _).le.trans (le_max_left _ _)
  have hR4 : 0 ≤ R4 := (Real.rpow_pos_of_pos ha _).le.trans (le_max_left _ _)
  have hq2_b : ∀ x ∈ S, |⟪G x (g x), g x⟫_ℝ ^ ((p - 2) / 2)| ≤ R2 := fun x hx ↦ by
    rw [abs_of_pos (Real.rpow_pos_of_pos (ha.trans_le (hq_b x hx).1) _)]
    exact (rpow_bounds_on_Icc ha hab ((p - 2) / 2) (hq_b x hx).1 (hq_b x hx).2).2
  have hq4_b : ∀ x ∈ S, |⟪G x (g x), g x⟫_ℝ ^ ((p - 4) / 2)| ≤ R4 := fun x hx ↦ by
    rw [abs_of_pos (Real.rpow_pos_of_pos (ha.trans_le (hq_b x hx).1) _)]
    exact (rpow_bounds_on_Icc ha hab ((p - 4) / 2) (hq_b x hx).1 (hq_b x hx).2).2
  have hvec_h : ∃ K, HolderOnWith K α (fun x ↦ metricPLaplaceVec p (G x) (g x)) S := by
    obtain ⟨K, hK⟩ := exists_holderOnWith_smul hR2 (by positivity) hq2_b hGg_b hq2_h hGg_h
    exact ⟨K, by simpa only [← metricPLaplaceVec_def] using hK⟩
  obtain ⟨K_vec, hvec_h⟩ := hvec_h
  have hvec_b : ∀ x ∈ S, ‖metricPLaplaceVec p (G x) (g x)‖ ≤ R2 * (M_G * M_v) := fun x hx ↦ by
    rw [metricPLaplaceVec_def, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hq2_b x hx) (hGg_b x hx) (norm_nonneg _) hR2
  obtain ⟨K_t1, ht1_h⟩ := exists_holderOnWith_smul hMdρ (by positivity) hdρb hvec_b hdρh hvec_h
  have hdq_b : ∀ x ∈ S, |⟪dG x (g x), g x⟫_ℝ| ≤ M_dG * M_v ^ 2 := fun x hx ↦
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hdGg_b x hx) (hgb x hx).2 (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hsc_h : ∃ K, HolderOnWith K α
      (fun x ↦ (p - 2) / 2 * ⟪G x (g x), g x⟫_ℝ ^ ((p - 4) / 2) * ⟪dG x (g x), g x⟫_ℝ) S := by
    have hconst : HolderOnWith 0 α (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (p - 2) / 2) S :=
      fun _ _ _ _ ↦ by simp
    obtain ⟨K1, hK1⟩ := exists_holderOnWith_smul (abs_nonneg ((p - 2) / 2)) hR4
      (fun _ _ ↦ le_rfl) (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hq4_b x hx)
      hconst hq4_h
    obtain ⟨K2, hK2⟩ := exists_holderOnWith_smul (M_c := |(p - 2) / 2| * R4)
      (M_v := M_dG * M_v ^ 2) (by positivity) (by positivity)
      (fun x hx ↦ by
        simp only [smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hq4_b x hx) (abs_nonneg _))
      (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hdq_b x hx) hK1 hdq_h
    exact ⟨K2, by simpa only [smul_eq_mul] using hK2⟩
  obtain ⟨K_sc, hsc_h⟩ := hsc_h
  have hsc_b : ∀ x ∈ S,
      |(p - 2) / 2 * ⟪G x (g x), g x⟫_ℝ ^ ((p - 4) / 2) * ⟪dG x (g x), g x⟫_ℝ| ≤
        |(p - 2) / 2| * R4 * (M_dG * M_v ^ 2) := fun x hx ↦ by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hq4_b x hx) (abs_nonneg _))
      (hdq_b x hx) (abs_nonneg _) (by positivity)
  obtain ⟨K_m1, hm1_h⟩ := exists_holderOnWith_smul (by positivity) (by positivity)
    hsc_b hGg_b hsc_h hGg_h
  obtain ⟨K_m2, hm2_h⟩ := exists_holderOnWith_smul hR2 (by positivity)
    hq2_b hdGg_b hq2_h hdGg_h
  obtain ⟨K_md, hmd_h⟩ := exists_holderOnWith_add hm1_h hm2_h
  have hmd_h' : HolderOnWith K_md α
      (fun x ↦ metricPLaplaceMetricDeriv p (G x) (dG x) (g x)) S := by
    simpa only [← metricPLaplaceMetricDeriv_def] using hmd_h
  let M_md := |(p - 2) / 2| * R4 * (M_dG * M_v ^ 2) * (M_G * M_v) + R2 * (M_dG * M_v)
  have hmd_b : ∀ x ∈ S, ‖metricPLaplaceMetricDeriv p (G x) (dG x) (g x)‖ ≤ M_md := fun x hx ↦ by
    rw [metricPLaplaceMetricDeriv_def]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hsc_b x hx) (hGg_b x hx) (norm_nonneg _) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hq2_b x hx) (hdGg_b x hx) (norm_nonneg _) hR2
  obtain ⟨K_t2, ht2_h⟩ := exists_holderOnWith_smul hMρ0 (by positivity)
    (fun x hx ↦ by rw [abs_of_pos (hmρ.trans_le (hρb x hx).1)]; exact (hρb x hx).2)
    hmd_b hρh hmd_h'
  have hconst_e : HolderOnWith 0 α (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ e) S :=
    fun _ _ _ _ ↦ by simp
  obtain ⟨K_t3, ht3_h⟩ := exists_holderOnWith_smul hMf (norm_nonneg e) hfb
    (fun _ _ ↦ le_rfl) hfh hconst_e
  obtain ⟨K_t12, ht12_h⟩ := exists_holderOnWith_add ht1_h ht2_h
  obtain ⟨K_sum, hsum_h⟩ := exists_holderOnWith_add ht12_h ht3_h
  exact exists_holderOnWith_neg hsum_h

private lemma norm_le_of_hasDerivAt_ball_lip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ e x : EuclideanSpace ℝ (Fin (n + 1))} {R L : ℝ} {f : EuclideanSpace ℝ (Fin (n + 1)) → F}
    {df : F} (hx : x ∈ ball x₀ R)
    (hlip : ∀ h : ℝ, x + h • e ∈ ball x₀ R → ‖f (x + h • e) - f x‖ ≤ L * |h|)
    (hd : HasDerivAt (fun t : ℝ ↦ f (x + t • e)) df (0 : ℝ)) :
    ‖df‖ ≤ L := by
  have hslope := hd.tendsto_slope_zero
  simp only [zero_add, zero_smul, add_zero] at hslope
  have hnorm : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (f (x + t • e) - f x)‖) (𝓝[≠] 0) (𝓝 ‖df‖) :=
    hslope.norm
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t⁻¹ • (f (x + t • e) - f x)‖ ≤ L := by
    have hcont : ContinuousAt (fun t : ℝ ↦ x + t • e) (0 : ℝ) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hopen : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • e ∈ ball x₀ R :=
      hcont (isOpen_ball.mem_nhds (by simpa using hx))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with t ht_ne ht_mem
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    calc |t|⁻¹ * ‖f (x + t • e) - f x‖ ≤ |t|⁻¹ * (L * |t|) :=
          mul_le_mul_of_nonneg_left (hlip t ht_mem) (by positivity)
      _ = L := by field_simp [abs_ne_zero.mpr ht_ne]
  exact le_of_tendsto hnorm hev

private lemma holderOnWith_of_contDiffOn_one_ball {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {f : EuclideanSpace ℝ (Fin (n + 1)) → F}
    (hf : ContDiffOn ℝ 1 f (ball x₀ R)) (hdf : ∀ x ∈ ball x₀ R, ‖fderiv ℝ f x‖ ≤ L) :
    ∃ K : ℝ≥0, HolderOnWith K α f (ball x₀ R) := by
  have hlip : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖f x - f y‖ ≤ L * dist x y := fun x hx y hy ↦ by
    rw [dist_eq_norm]
    exact (convex_ball x₀ R).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hf.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_ball.mem_nhds hz))
      hdf hy hx
  let D := (2 * R) ^ (1 - (α : ℝ))
  have hD : 0 ≤ D := Real.rpow_nonneg (by positivity) _
  refine ⟨(L * D).toNNReal, holderOnWith_of_norm_sub_le (by positivity) fun x hx y hy ↦ ?_⟩
  by_cases hxy : dist x y = 0
  · have h1 := hlip x hx y hy
    rw [hxy, mul_zero] at h1
    exact h1.trans (by positivity)
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    have hle : dist x y ≤ 2 * R := by
      calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
        _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
        _ ≤ R + R := add_le_add (mem_ball.mp hx).le (mem_ball.mp hy).le
        _ = 2 * R := by ring
    calc ‖f x - f y‖ ≤ L * dist x y := hlip x hx y hy
      _ = L * (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
          rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      _ ≤ L * (D * dist x y ^ (α : ℝ)) := by
          gcongr
          exact Real.rpow_le_rpow hpos.le hle (by linarith)
      _ = L * D * dist x y ^ (α : ℝ) := by ring

/-- Chain-rule directional derivative of `y ↦ ρ y • metricPLaplaceVec p (G y) (g y)` along `w`. -/
theorem hasDerivAt_smul_metricPLaplaceVec
    {p : ℝ} {x w : EuclideanSpace ℝ (Fin (n + 1))}
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Lρ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {LG : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {Lg : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hρ : HasFDerivAt ρ Lρ x) (hG : HasFDerivAt G LG x) (hg : HasFDerivAt g Lg x)
    (hGs : (G x).toLinearMap.IsSymmetric) (hq : 0 < ⟪G x (g x), g x⟫_ℝ) :
    HasDerivAt (fun t : ℝ ↦ ρ (x + t • w) • metricPLaplaceVec p (G (x + t • w)) (g (x + t • w)))
      (Lρ w • metricPLaplaceVec p (G x) (g x) +
        ρ x • (metricPLaplaceMetricDeriv p (G x) (LG w) (g x) +
          metricPLaplaceDeriv p (G x) (g x) (Lg w))) (0 : ℝ) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • w) w (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hρt : HasDerivAt (fun t : ℝ ↦ ρ (x + t • w)) (Lρ w) (0 : ℝ) := by
    have h0 : HasFDerivAt ρ Lρ (x + (0 : ℝ) • w) := by simpa using hρ
    simpa [Function.comp_def] using h0.comp_hasDerivAt (0 : ℝ) hline
  have hGt : HasDerivAt (fun t : ℝ ↦ G (x + t • w)) (LG w) (0 : ℝ) := by
    have h0 : HasFDerivAt G LG (x + (0 : ℝ) • w) := by simpa using hG
    simpa [Function.comp_def] using h0.comp_hasDerivAt (0 : ℝ) hline
  have hgt : HasDerivAt (fun t : ℝ ↦ g (x + t • w)) (Lg w) (0 : ℝ) := by
    have h0 : HasFDerivAt g Lg (x + (0 : ℝ) • w) := by simpa using hg
    simpa [Function.comp_def] using h0.comp_hasDerivAt (0 : ℝ) hline
  have hGgt : HasDerivAt (fun t : ℝ ↦ G (x + t • w) (g (x + t • w)))
      (LG w (g x) + G x (Lg w)) (0 : ℝ) := by
    simpa [zero_smul, add_zero] using hGt.clm_apply hgt
  have hqt : HasDerivAt (fun t : ℝ ↦ ⟪G (x + t • w) (g (x + t • w)), g (x + t • w)⟫_ℝ)
      (⟪LG w (g x), g x⟫_ℝ + 2 * ⟪G x (g x), Lg w⟫_ℝ) (0 : ℝ) := by
    have h1 := hGgt.inner ℝ hgt
    simp only [zero_smul, add_zero] at h1
    have hsym : ⟪G x (Lg w), g x⟫_ℝ = ⟪G x (g x), Lg w⟫_ℝ :=
      (hGs (Lg w) (g x)).trans (real_inner_comm _ _)
    have heq : ⟪G x (g x), Lg w⟫_ℝ + ⟪LG w (g x) + G x (Lg w), g x⟫_ℝ =
        ⟪LG w (g x), g x⟫_ℝ + 2 * ⟪G x (g x), Lg w⟫_ℝ := by
      rw [inner_add_left, hsym]; ring
    rwa [heq] at h1
  have hpow : HasDerivAt (fun t : ℝ ↦ ⟪G (x + t • w) (g (x + t • w)), g (x + t • w)⟫_ℝ ^
      ((p - 2) / 2))
      ((p - 2) / 2 * ⟪G x (g x), g x⟫_ℝ ^ ((p - 2) / 2 - 1) *
        (⟪LG w (g x), g x⟫_ℝ + 2 * ⟪G x (g x), Lg w⟫_ℝ)) (0 : ℝ) := by
    have h1 := hqt.rpow_const (p := (p - 2) / 2) (Or.inl (by simpa [zero_smul] using hq.ne'))
    simp only [zero_smul, add_zero] at h1
    convert h1 using 1; ring
  have hvec : HasDerivAt (fun t : ℝ ↦ metricPLaplaceVec p (G (x + t • w)) (g (x + t • w)))
      (metricPLaplaceMetricDeriv p (G x) (LG w) (g x) +
        metricPLaplaceDeriv p (G x) (g x) (Lg w)) (0 : ℝ) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ metricPLaplaceVec p (G (x + t • w)) (g (x + t • w)))
        (⟪G x (g x), g x⟫_ℝ ^ ((p - 2) / 2) • (LG w (g x) + G x (Lg w)) +
          ((p - 2) / 2 * ⟪G x (g x), g x⟫_ℝ ^ ((p - 2) / 2 - 1) *
            (⟪LG w (g x), g x⟫_ℝ + 2 * ⟪G x (g x), Lg w⟫_ℝ)) • G x (g x)) (0 : ℝ) := by
      have h0 := (hpow.smul hGgt).congr_of_eventuallyEq
        (f₁ := fun t : ℝ ↦ metricPLaplaceVec p (G (x + t • w)) (g (x + t • w)))
        (Eventually.of_forall fun t ↦ metricPLaplaceVec_def _ _ _)
      simpa only [zero_smul, add_zero] using h0
    convert h1 using 1
    rw [metricPLaplaceMetricDeriv_def, metricPLaplaceDeriv_apply]
    have hexp : (p - 2) / 2 - 1 = (p - 4) / 2 := by ring
    rw [hexp, mul_add, add_smul, smul_add]
    have hcoef : (p - 2) / 2 * ⟪G x (g x), g x⟫_ℝ ^ ((p - 4) / 2) *
        (2 * ⟪G x (g x), Lg w⟫_ℝ) =
        (p - 2) * ⟪G x (g x), g x⟫_ℝ ^ ((p - 4) / 2) * ⟪G x (g x), Lg w⟫_ℝ := by ring
    rw [hcoef]
    abel
  have hfinal : HasDerivAt
      (fun t : ℝ ↦ ρ (x + t • w) • metricPLaplaceVec p (G (x + t • w)) (g (x + t • w)))
      (ρ x • (metricPLaplaceMetricDeriv p (G x) (LG w) (g x) +
          metricPLaplaceDeriv p (G x) (g x) (Lg w)) +
        Lρ w • metricPLaplaceVec p (G x) (g x)) (0 : ℝ) := by
    have h0 := (hρt.smul hvec).congr_of_eventuallyEq
      (f₁ := fun t : ℝ ↦ ρ (x + t • w) • metricPLaplaceVec p (G (x + t • w)) (g (x + t • w)))
      (Eventually.of_forall fun _ ↦ rfl)
    simpa only [zero_smul, add_zero] using h0
  convert hfinal using 1
  abel

private lemma contDiffOn_one_smul_metricPLaplaceVec
    {p : ℝ} {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hρ : ContDiffOn ℝ 1 ρ s) (hG : ContDiffOn ℝ 1 G s) (hg : ContDiffOn ℝ 1 g s)
    (hq : ∀ x ∈ s, ⟪G x (g x), g x⟫_ℝ ≠ 0) :
    ContDiffOn ℝ 1 (fun x ↦ ρ x • metricPLaplaceVec p (G x) (g x)) s := by
  have hGg : ContDiffOn ℝ 1 (fun x ↦ G x (g x)) s := hG.clm_apply hg
  have hq_cd : ContDiffOn ℝ 1 (fun x ↦ ⟪G x (g x), g x⟫_ℝ) s := hGg.inner ℝ hg
  have hpow : ContDiffOn ℝ 1 (fun x ↦ ⟪G x (g x), g x⟫_ℝ ^ ((p - 2) / 2)) s :=
    hq_cd.rpow_const_of_ne hq
  exact (hρ.smul (hpow.smul hGg)).congr fun x _ ↦ by simp [metricPLaplaceVec_def]

private lemma continuousOn_sum_finset {ι E F : Type*} [TopologicalSpace E] [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F] {s : Finset ι} {t : Set E} {f : ι → E → F}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr fun x _ ↦ by simp [Finset.sum_insert ha]

end HolderHelpers

/-! ### 2. Directional `C^{1,α}` and Interior `C^{2,α}` Regularity -/

section InteriorSchauder

/-- Directional `C^{1,α}` regularity for a `C^{1,α}` weak metric `p`-Laplace solution along any
unit direction `e` in which `ρ, G` have `α`-Hölder directional derivatives. -/
theorem exists_contDiffOn_one_holder_grad_inner_of_weakMetricPLaplace
    {p : ℝ} (hp : 1 < p) {x₀ e : EuclideanSpace ℝ (Fin (n + 1))} (he : ‖e‖ = 1)
    {R r₁ : ℝ} (hr₁ : 0 < r₁) (h1R : r₁ < R) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {m_ρ M_ρ L_ρ m_G M_G L_G c₀ M_v M_f : ℝ}
    (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hLρ : 0 ≤ L_ρ)
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G) (hLG : 0 ≤ L_G)
    (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v) (hMf : 0 ≤ M_f)
    {ρ dρ f v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G dG : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {K_ρ K_dρ K_G K_dG K_f K_gv : ℝ≥0}
    (hρb : ∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ)
    (hGs : ∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric)
    (hGe : ∀ x ∈ ball x₀ R, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)
    (hρl : ∀ x ∈ ball x₀ R, ∀ h : ℝ, x + h • e ∈ ball x₀ R → |ρ (x + h • e) - ρ x| ≤ L_ρ * |h|)
    (hGl : ∀ x ∈ ball x₀ R, ∀ h : ℝ, x + h • e ∈ ball x₀ R → ‖G (x + h • e) - G x‖ ≤ L_G * |h|)
    (hdρ : ∀ x ∈ ball x₀ R, HasDerivAt (fun t : ℝ ↦ ρ (x + t • e)) (dρ x) (0 : ℝ))
    (hdG : ∀ x ∈ ball x₀ R, HasDerivAt (fun t : ℝ ↦ G (x + t • e)) (dG x) (0 : ℝ))
    (hfb : ∀ x ∈ ball x₀ R, |f x| ≤ M_f)
    (hρh : HolderOnWith K_ρ α ρ (ball x₀ R))
    (hdρh : HolderOnWith K_dρ α dρ (ball x₀ R))
    (hGh : HolderOnWith K_G α G (ball x₀ R))
    (hdGh : HolderOnWith K_dG α dG (ball x₀ R))
    (hfh : HolderOnWith K_f α f (ball x₀ R))
    (hv_cd : ContDiffOn ℝ 1 v (ball x₀ R))
    (hgv_b : ∀ x ∈ ball x₀ R, c₀ ≤ ‖∇ v x‖ ∧ ‖∇ v x‖ ≤ M_v)
    (hgv_h : HolderOnWith K_gv α (∇ v) (ball x₀ R))
    (hv_sol : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R, ⟪ρ x • metricPLaplaceVec p (G x) (∇ v x),
        ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ = ∫ x in ball x₀ R, f x * φ x) :
    ContDiffOn ℝ 1 (fun x ↦ ⟪∇ v x, e⟫_ℝ) (ball x₀ r₁) ∧
      ∃ K : ℝ≥0, HolderOnWith K α (∇ (fun x ↦ ⟪∇ v x, e⟫_ℝ)) (ball x₀ r₁) := by
  let r₂ := (r₁ + R) / 2
  let δ := (r₂ - r₁) / 2
  have hr₂ : 0 < r₂ := by dsimp only [r₂]; linarith
  have h12 : r₁ < r₂ := by dsimp only [r₂]; linarith
  have h2R : r₂ < R := by dsimp only [r₂]; linarith
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have h12_sub : ball x₀ r₁ ⊆ ball x₀ r₂ := ball_subset_ball h12.le
  have h2R_sub : ball x₀ r₂ ⊆ ball x₀ R := ball_subset_ball h2R.le
  have hthick : thickening δ (ball x₀ r₁) ⊆ ball x₀ r₂ :=
    (Metric.thickening_ball x₀ δ r₁).trans (ball_subset_ball (by dsimp only [δ]; linarith))
  have hρm : AEStronglyMeasurable ρ (volume.restrict (ball x₀ R)) :=
    (hρh.continuousOn hα).aestronglyMeasurable measurableSet_ball
  have hGm : AEStronglyMeasurable G (volume.restrict (ball x₀ R)) :=
    (hGh.continuousOn hα).aestronglyMeasurable measurableSet_ball
  have hfm : AEStronglyMeasurable f (volume.restrict (ball x₀ R)) :=
    (hfh.continuousOn hα).aestronglyMeasurable measurableSet_ball
  obtain ⟨W_e, hW_val, -, hW_eq⟩ := exists_w1p_lineDeriv_and_linearized_eq
    hp he hr₂ h2R hmρ hMρ hLρ hmG hMG hLG hc₀ hcM hMf hρm hGm hfm hρb hGs hGe hρl hGl
    ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦ hdρ x (h2R_sub hx)))
    ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun x hx ↦ hdG x (h2R_sub hx)))
    ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall hfb))
    hv_cd hgv_b hv_sol
  have hdρb : ∀ x ∈ ball x₀ R, |dρ x| ≤ L_ρ := fun x hx ↦ by
    simpa only [Real.norm_eq_abs] using
      norm_le_of_hasDerivAt_ball_lip hx
        (fun h hh ↦ by simpa only [Real.norm_eq_abs] using hρl x hx h hh) (hdρ x hx)
  have hdGb : ∀ x ∈ ball x₀ R, ‖dG x‖ ≤ L_G := fun x hx ↦
    norm_le_of_hasDerivAt_ball_lip hx (hGl x hx) (hdG x hx)
  let a := fun x ↦ metricPLaplaceMatrix p (ρ x) (G x) (∇ v x)
  let G_rhs := fun x ↦ -(dρ x • metricPLaplaceVec p (G x) (∇ v x) +
    ρ x • metricPLaplaceMetricDeriv p (G x) (dG x) (∇ v x) + f x • e)
  have hell := uniformlyEllipticOn_metricPLaplaceMatrix hp hmρ hMρ hmG hMG hc₀ hcM
    (S := ball x₀ r₁) (fun x hx ↦ hρb x (h2R_sub (h12_sub hx)))
    (fun x hx ↦ hGs x (h2R_sub (h12_sub hx))) (fun x hx ↦ hGe x (h2R_sub (h12_sub hx)))
    (fun x hx ↦ hgv_b x (h2R_sub (h12_sub hx)))
  obtain ⟨Ka, hKa⟩ := exists_holderOnWith_matrixBilinearForm_metricPLaplaceMatrix
    (p := p) hmρ hMρ hmG hMG hc₀ hcM (S := ball x₀ R) hρb hGs hGe hgv_b hρh hGh hgv_h
  obtain ⟨KG, hKG⟩ := exists_holderOnWith_linearized_rhs
    (p := p) hmρ hMρ hLρ hmG hMG hLG hc₀ hcM hMf (S := ball x₀ R) (e := e)
    hρb hdρb hGs hGe hdGb hgv_b hfb hρh hdρh hGh hdGh hgv_h hfh
  obtain ⟨C, -, hschauder⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := n) hα hα1
      (lam := m_ρ * min 1 (p - 1) * min ((m_G * c₀ ^ 2) ^ ((p - 2) / 2))
        ((M_G * M_v ^ 2) ^ ((p - 2) / 2)) * m_G)
      (Lam := M_ρ * (1 + |p - 2|) * max ((m_G * c₀ ^ 2) ^ ((p - 2) / 2))
        ((M_G * M_v ^ 2) ^ ((p - 2) / 2)) * M_G)
      (M := (Ka : ℝ) * δ ^ (α : ℝ))
  let P := preciseRepresentative volume
    (W1p.gradient W_e : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
  have hP_hold := hschauder (Omega := ⟨ball x₀ r₂, isOpen_ball⟩) (u := W_e) (a := a) (G := G_rhs)
    (Ka := Ka) (KG := KG) (S := ball x₀ r₁) (R := δ) hell
    (hKa.mono (hthick.trans h2R_sub)) (hKG.mono (hthick.trans h2R_sub)) le_rfl hW_eq hδ hthick
  have hgrad_ae : (W1p.gradient W_e : EuclideanSpace ℝ (Fin (n + 1)) → _) =ᵐ[volume.restrict
      (ball x₀ r₁)] P :=
    ae_restrict_of_ae_restrict_of_subset h12_sub
      (ae_eq_restrict_preciseRepresentative isOpen_ball (W1p.locallyIntegrableOn_gradient W_e))
  let Ω₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r₁, isOpen_ball⟩
  have hweak : HasWeakFDerivOn volume Ω₁ (W1p.value W_e) (fun x ↦ innerSL ℝ (P x)) :=
    ((W1p.hasWeakFDerivOn W_e).mono h12_sub).congr_ae_deriv (hgrad_ae.fun_comp (innerSL ℝ))
  obtain ⟨g, hg_cd, hg_ae, hdg⟩ := hweak.exists_contDiffOn_one_ae_eq
    ((innerSL ℝ).continuous.comp_continuousOn (hP_hold.continuousOn hα))
  have hgv_cont : ContinuousOn (∇ v) (ball x₀ R) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hv_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hge_ae : g =ᵐ[volume.restrict (ball x₀ r₁)] (fun x ↦ ⟪∇ v x, e⟫_ℝ) :=
    hg_ae.symm.trans (ae_restrict_of_ae_restrict_of_subset h12_sub hW_val)
  have hEq : EqOn g (fun x ↦ ⟪∇ v x, e⟫_ℝ) (ball x₀ r₁) :=
    Measure.eqOn_open_of_ae_eq hge_ae isOpen_ball hg_cd.continuousOn
      ((hgv_cont.mono (h12_sub.trans h2R_sub)).inner continuousOn_const)
  have hgrad_eq : ∀ x ∈ ball x₀ r₁, ∇ (fun y ↦ ⟪∇ v y, e⟫_ℝ) x = P x := fun x hx ↦ by
    have hd : HasFDerivAt (fun y ↦ ⟪∇ v y, e⟫_ℝ) (innerSL ℝ (P x)) x :=
      (hdg x hx).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ (hEq hy).symm)
    exact (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient
  refine ⟨hg_cd.congr fun x hx ↦ (hEq hx).symm,
    (C * (KG + δ ^ (-(((n : ℝ) + 1) / 2 + α)) * ‖W1p.gradient W_e‖)).toNNReal, ?_⟩
  intro x hx y hy
  rw [hgrad_eq x hx, hgrad_eq y hy]
  exact hP_hold x hx y hy

private lemma pointwise_div_eq_of_weakMetricPLaplace
    {p : ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R r₁ : ℝ} (h1R : r₁ < R)
    {ρ f v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    (hρcd : ContDiffOn ℝ 1 ρ (ball x₀ r₁)) (hGcd : ContDiffOn ℝ 1 G (ball x₀ r₁))
    (hfc : ContinuousOn f (ball x₀ r₁)) (hv2 : ContDiffOn ℝ 2 v (ball x₀ r₁))
    (hq : ∀ x ∈ ball x₀ r₁, ⟪G x (∇ v x), ∇ v x⟫_ℝ ≠ 0)
    (hv_sol : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R, ⟪ρ x • metricPLaplaceVec p (G x) (∇ v x),
        ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ = ∫ x in ball x₀ R, f x * φ x) :
    ∀ x ∈ ball x₀ r₁,
      ∑ i : Fin (n + 1),
        fderiv ℝ (fun y ↦ ⟪ρ y • metricPLaplaceVec p (G y) (∇ v y),
          EuclideanSpace.single i 1⟫_ℝ) x (EuclideanSpace.single i 1) = -f x := by
  let F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ ρ y • metricPLaplaceVec p (G y) (∇ v y)
  have hgv_cd : ContDiffOn ℝ 1 (∇ v) (ball x₀ r₁) := by
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ v) (ball x₀ r₁) :=
      (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).mp hv2 |>.2.2
    exact (InnerProductSpace.toDual ℝ _).symm.contDiff.comp_contDiffOn hf1
  have hF_cd : ContDiffOn ℝ 1 F (ball x₀ r₁) :=
    contDiffOn_one_smul_metricPLaplaceVec hρcd hGcd hgv_cd hq
  let divF : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
    ∑ i : Fin (n + 1),
      fderiv ℝ (fun y ↦ ⟪F y, EuclideanSpace.single i 1⟫_ℝ) x (EuclideanSpace.single i 1)
  have hdiv_cont : ContinuousOn divF (ball x₀ r₁) :=
    continuousOn_sum_finset fun i _ ↦
      ((hF_cd.inner ℝ contDiffOn_const).continuousOn_fderiv_of_isOpen
        isOpen_ball le_rfl).clm_apply continuousOn_const
  let Ω₁ : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ r₁, isOpen_ball⟩
  have hzero : ∀ᵐ x ∂volume, x ∈ ball x₀ r₁ → divF x + f x = 0 := by
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hdiv_cont.add hfc).locallyIntegrableOn measurableSet_ball) fun φ hφ hφc hφs ↦ ?_
    let ψ₁ : 𝓓(Ω₁, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    let ψR : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ) :=
      ⟨φ, hφ, hφc, hφs.trans (ball_subset_ball h1R.le)⟩
    have hψ₁ : (ψ₁ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) = φ := TestFunction.coe_mk
    have hsol := hv_sol ψR
    have hFi_ibp : ∀ i : Fin (n + 1),
        ∫ x, lineDeriv ℝ φ x (EuclideanSpace.single i 1) * ⟪F x, EuclideanSpace.single i 1⟫_ℝ =
        -∫ x, φ x * fderiv ℝ (fun y ↦ ⟪F y, EuclideanSpace.single i 1⟫_ℝ) x
          (EuclideanSpace.single i 1) := fun i ↦ by
      have hFi : ContDiffOn ℝ 1 (fun y ↦ ⟪F y, EuclideanSpace.single i 1⟫_ℝ) (ball x₀ r₁) :=
        hF_cd.inner ℝ contDiffOn_const
      have hw := (hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω₁)
        hFi).hasWeakLineDerivOn (EuclideanSpace.single i 1)
      have h1 := hw.integral_lineDeriv_smul_eq_neg_integral_smul ψ₁
      simp only [hψ₁, smul_eq_mul, innerSL_apply_apply, inner_gradient_left] at h1
      exact h1
    have hint_lhs_i := fun i : Fin (n + 1) ↦ by
      have hci : ContinuousOn (fun y ↦ ⟪F y, EuclideanSpace.single i 1⟫_ℝ) (ball x₀ r₁) :=
        (hF_cd.inner ℝ contDiffOn_const).continuousOn
      have h1 := integrable_lineDeriv_smul_of_locallyIntegrableOn
        (hci.locallyIntegrableOn (μ := volume) measurableSet_ball) ψ₁ (EuclideanSpace.single i 1)
      simp only [hψ₁, smul_eq_mul] at h1
      exact h1
    have hint_rhs_i := fun i : Fin (n + 1) ↦ by
      have hci : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ ⟪F y, EuclideanSpace.single i 1⟫_ℝ) x
          (EuclideanSpace.single i 1)) (ball x₀ r₁) :=
        ((hF_cd.inner ℝ contDiffOn_const).continuousOn_fderiv_of_isOpen
          isOpen_ball le_rfl).clm_apply continuousOn_const
      have h1 := ψ₁.integrable_smul (hci.locallyIntegrableOn (μ := volume) measurableSet_ball)
      simp only [hψ₁, smul_eq_mul] at h1
      exact h1
    have hL_eq : ∫ x in ball x₀ R, ⟪F x, ∇ φ x⟫_ℝ = -∫ x, φ x * divF x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [gradient_of_notMem_tsupport (fun hm ↦ hx ((ball_subset_ball h1R.le) (hφs hm))),
          inner_zero_right]]
      have hpt : ∀ x, ⟪F x, ∇ φ x⟫_ℝ =
          ∑ i : Fin (n + 1), lineDeriv ℝ φ x (EuclideanSpace.single i 1) *
            ⟪F x, EuclideanSpace.single i 1⟫_ℝ := fun x ↦ by
        conv_lhs => rw [euclideanSpace_sum_single (∇ φ x)]
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, inner_gradient_left,
          (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv, mul_comm]
      simp_rw [hpt]
      rw [integral_finsetSum _ fun i _ ↦ hint_lhs_i i]
      simp_rw [hFi_ibp, Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint_rhs_i i]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [divF, Finset.mul_sum])
    have hR_eq : ∫ x in ball x₀ R, f x * φ x = ∫ x, φ x * f x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx ((ball_subset_ball h1R.le) (hφs hm))),
          mul_zero]]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    change ∫ x in ball x₀ R, ⟪F x, ∇ φ x⟫_ℝ = ∫ x in ball x₀ R, f x * φ x at hsol
    rw [hL_eq, hR_eq] at hsol
    have hint_div := ψ₁.integrable_smul
      (hdiv_cont.locallyIntegrableOn (μ := volume) measurableSet_ball)
    have hint_f := ψ₁.integrable_smul
      (hfc.locallyIntegrableOn (μ := volume) measurableSet_ball)
    simp only [hψ₁, smul_eq_mul] at hint_div hint_f
    simp only [smul_eq_mul, mul_add]
    rw [integral_add hint_div hint_f]
    linarith
  have hae : (fun x ↦ divF x + f x) =ᵐ[volume.restrict (ball x₀ r₁)] 0 :=
    (ae_restrict_iff' measurableSet_ball).mpr hzero
  have hpoint := Measure.eqOn_open_of_ae_eq hae isOpen_ball (hdiv_cont.add hfc) continuousOn_const
  intro x hx
  exact eq_neg_iff_add_eq_zero.mpr (hpoint hx)

/-- Interior `C^{2,α}` regularity and pointwise divergence-form PDE for a nondegenerate `C^{1,α}`
weak metric `p`-Laplace solution with `C^{1,α}` coefficients `ρ, G` and `C^{0,α}` forcing `f`. -/
theorem contDiffOn_two_and_div_eq_of_weakMetricPLaplace
    {p : ℝ} (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {R r₁ : ℝ} (hr₁ : 0 < r₁) (h1R : r₁ < R) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {m_ρ M_ρ L_ρ m_G M_G L_G c₀ M_v M_f : ℝ}
    (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hLρ : 0 ≤ L_ρ)
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G) (hLG : 0 ≤ L_G)
    (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v) (hMf : 0 ≤ M_f)
    {ρ f v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {K_dρ K_dG K_f K_gv : ℝ≥0}
    (hρcd : ContDiffOn ℝ 1 ρ (ball x₀ R))
    (hGcd : ContDiffOn ℝ 1 G (ball x₀ R))
    (hρb : ∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ)
    (hGs : ∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric)
    (hGe : ∀ x ∈ ball x₀ R, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)
    (hρdb : ∀ x ∈ ball x₀ R, ‖fderiv ℝ ρ x‖ ≤ L_ρ)
    (hGdb : ∀ x ∈ ball x₀ R, ‖fderiv ℝ G x‖ ≤ L_G)
    (hρdh : HolderOnWith K_dρ α (fderiv ℝ ρ) (ball x₀ R))
    (hGdh : HolderOnWith K_dG α (fderiv ℝ G) (ball x₀ R))
    (hfb : ∀ x ∈ ball x₀ R, |f x| ≤ M_f)
    (hfh : HolderOnWith K_f α f (ball x₀ R))
    (hv_cd : ContDiffOn ℝ 1 v (ball x₀ R))
    (hgv_b : ∀ x ∈ ball x₀ R, c₀ ≤ ‖∇ v x‖ ∧ ‖∇ v x‖ ≤ M_v)
    (hgv_h : HolderOnWith K_gv α (∇ v) (ball x₀ R))
    (hv_sol : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R, ⟪ρ x • metricPLaplaceVec p (G x) (∇ v x),
        ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ = ∫ x in ball x₀ R, f x * φ x) :
    ContDiffOn ℝ 2 v (ball x₀ r₁) ∧
      (∃ K_H : ℝ≥0, HolderOnWith K_H α (fderiv ℝ (∇ v)) (ball x₀ r₁)) ∧
      (∀ x ∈ ball x₀ r₁,
        ∑ i : Fin (n + 1),
          fderiv ℝ (fun y ↦ ⟪ρ y • metricPLaplaceVec p (G y) (∇ v y),
            EuclideanSpace.single i 1⟫_ℝ) x (EuclideanSpace.single i 1) = -f x) := by
  have hR : 0 < R := hr₁.trans h1R
  have hα_le : (α : ℝ) ≤ 1 := hα1.le
  obtain ⟨K_ρ, hρh⟩ := holderOnWith_of_contDiffOn_one_ball hR hLρ hα_le hρcd hρdb
  obtain ⟨K_G, hGh⟩ := holderOnWith_of_contDiffOn_one_ball hR hLG hα_le hGcd hGdb
  have hcomp : ∀ k : Fin (n + 1),
      ContDiffOn ℝ 1 (fun x ↦ ⟪∇ v x, EuclideanSpace.single k 1⟫_ℝ) (ball x₀ r₁) ∧
      ∃ K : ℝ≥0, HolderOnWith K α
        (∇ (fun x ↦ ⟪∇ v x, EuclideanSpace.single k 1⟫_ℝ)) (ball x₀ r₁) := fun k ↦ by
    let e := EuclideanSpace.single k (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    have hρl : ∀ x ∈ ball x₀ R, ∀ h : ℝ, x + h • e ∈ ball x₀ R →
        |ρ (x + h • e) - ρ x| ≤ L_ρ * |h| := fun x hx h hh ↦ by
      have h1 := (convex_ball x₀ R).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hρcd.differentiableOn one_ne_zero z hz).differentiableAt
          (isOpen_ball.mem_nhds hz)) hρdb hx hh
      simpa only [Real.norm_eq_abs, add_sub_cancel_left, norm_smul, he, mul_one] using h1
    have hGl : ∀ x ∈ ball x₀ R, ∀ h : ℝ, x + h • e ∈ ball x₀ R →
        ‖G (x + h • e) - G x‖ ≤ L_G * |h| := fun x hx h hh ↦ by
      have h1 := (convex_ball x₀ R).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hGcd.differentiableOn one_ne_zero z hz).differentiableAt
          (isOpen_ball.mem_nhds hz)) hGdb hx hh
      simpa only [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs] using h1
    have hdρ : ∀ x ∈ ball x₀ R,
        HasDerivAt (fun t : ℝ ↦ ρ (x + t • e)) (fderiv ℝ ρ x e) (0 : ℝ) := fun x hx ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      have hd : HasFDerivAt ρ (fderiv ℝ ρ x) (x + (0 : ℝ) • e) := by
        simpa using ((hρcd.differentiableOn one_ne_zero x hx).differentiableAt
          (isOpen_ball.mem_nhds hx)).hasFDerivAt
      simpa [Function.comp_def] using hd.comp_hasDerivAt (0 : ℝ) hline
    have hdG : ∀ x ∈ ball x₀ R,
        HasDerivAt (fun t : ℝ ↦ G (x + t • e)) (fderiv ℝ G x e) (0 : ℝ) := fun x hx ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      have hd : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • e) := by
        simpa using ((hGcd.differentiableOn one_ne_zero x hx).differentiableAt
          (isOpen_ball.mem_nhds hx)).hasFDerivAt
      simpa [Function.comp_def] using hd.comp_hasDerivAt (0 : ℝ) hline
    have hdρh : HolderOnWith K_dρ α (fun x ↦ fderiv ℝ ρ x e) (ball x₀ R) := by
      have h1 := holderOnWith_of_norm_sub_le K_dρ.coe_nonneg (f := fun x ↦ fderiv ℝ ρ x e)
        (S := ball x₀ R) (α := α) fun x hx y hy ↦ by
          calc ‖fderiv ℝ ρ x e - fderiv ℝ ρ y e‖ = ‖(fderiv ℝ ρ x - fderiv ℝ ρ y) e‖ := rfl
            _ ≤ ‖fderiv ℝ ρ x - fderiv ℝ ρ y‖ * ‖e‖ := (fderiv ℝ ρ x - fderiv ℝ ρ y).le_opNorm e
            _ ≤ (K_dρ : ℝ) * dist x y ^ (α : ℝ) := by
                rw [he, mul_one]; exact norm_sub_le_of_holderOnWith hρdh hx hy
      simpa only [Real.toNNReal_coe] using h1
    have hdGh : HolderOnWith K_dG α (fun x ↦ fderiv ℝ G x e) (ball x₀ R) := by
      have h1 := holderOnWith_of_norm_sub_le K_dG.coe_nonneg (f := fun x ↦ fderiv ℝ G x e)
        (S := ball x₀ R) (α := α) fun x hx y hy ↦ by
          calc ‖fderiv ℝ G x e - fderiv ℝ G y e‖ = ‖(fderiv ℝ G x - fderiv ℝ G y) e‖ := rfl
            _ ≤ ‖fderiv ℝ G x - fderiv ℝ G y‖ * ‖e‖ := (fderiv ℝ G x - fderiv ℝ G y).le_opNorm e
            _ ≤ (K_dG : ℝ) * dist x y ^ (α : ℝ) := by
                rw [he, mul_one]; exact norm_sub_le_of_holderOnWith hGdh hx hy
      simpa only [Real.toNNReal_coe] using h1
    exact exists_contDiffOn_one_holder_grad_inner_of_weakMetricPLaplace
      hp he hr₁ h1R hα hα1 hmρ hMρ hLρ hmG hMG hLG hc₀ hcM hMf
      hρb hGs hGe hρl hGl hdρ hdG hfb hρh hdρh hGh hdGh hfh hv_cd hgv_b hgv_h hv_sol
  have hgv_cd : ContDiffOn ℝ 1 (∇ v) (ball x₀ r₁) := by
    have hsum : ContDiffOn ℝ 1 (fun x ↦ ∑ k : Fin (n + 1),
        ⟪∇ v x, EuclideanSpace.single k 1⟫_ℝ • EuclideanSpace.single k (1 : ℝ)) (ball x₀ r₁) :=
      ContDiffOn.sum fun k _ ↦ (hcomp k).1.smul contDiffOn_const
    exact hsum.congr fun x _ ↦ euclideanSpace_sum_single (∇ v x)
  have hv2 : ContDiffOn ℝ 2 v (ball x₀ r₁) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨(hv_cd.mono (ball_subset_ball h1R.le)).differentiableOn one_ne_zero, by simp, ?_⟩
    have hfd_eq : EqOn (fderiv ℝ v) (fun x ↦ InnerProductSpace.toDual ℝ _ (∇ v x)) (ball x₀ r₁) :=
      fun x hx ↦ ((hasGradientAt_iff_hasFDerivAt.mp
        ((hv_cd.differentiableOn one_ne_zero x (ball_subset_ball h1R.le hx)).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball h1R.le hx))).hasGradientAt).fderiv)
    exact ((InnerProductSpace.toDual ℝ _).contDiff.comp_contDiffOn hgv_cd).congr hfd_eq
  choose K_k hK_k using fun k ↦ (hcomp k).2
  have hH_hold : ∃ K_H : ℝ≥0, HolderOnWith K_H α (fderiv ℝ (∇ v)) (ball x₀ r₁) := by
    let C_H : ℝ := ∑ k : Fin (n + 1), (K_k k : ℝ)
    refine ⟨C_H.toNNReal,
      holderOnWith_of_norm_sub_le (Finset.sum_nonneg fun k _ ↦ (K_k k).coe_nonneg)
        fun x hx y hy ↦ ?_⟩
    have hfd_sum : ∀ z ∈ ball x₀ r₁, fderiv ℝ (∇ v) z =
        ∑ k : Fin (n + 1),
          (innerSL ℝ (∇ (fun w ↦ ⟪∇ v w, EuclideanSpace.single k 1⟫_ℝ) z)).smulRight
            (EuclideanSpace.single k (1 : ℝ)) := fun z hz ↦ by
      have hd_k : ∀ k : Fin (n + 1),
          HasFDerivAt (fun w ↦ ⟪∇ v w, EuclideanSpace.single k 1⟫_ℝ •
            EuclideanSpace.single k (1 : ℝ))
            ((innerSL ℝ (∇ (fun w ↦ ⟪∇ v w, EuclideanSpace.single k 1⟫_ℝ) z)).smulRight
              (EuclideanSpace.single k (1 : ℝ))) z := fun k ↦ by
        have hdk := hasGradientAt_iff_hasFDerivAt.mp
          (((hcomp k).1.differentiableOn one_ne_zero z hz).differentiableAt
            (isOpen_ball.mem_nhds hz)).hasGradientAt
        exact hdk.smul_const (EuclideanSpace.single k (1 : ℝ))
      have hd_sum : HasFDerivAt (∇ v)
          (∑ k : Fin (n + 1),
            (innerSL ℝ (∇ (fun w ↦ ⟪∇ v w, EuclideanSpace.single k 1⟫_ℝ) z)).smulRight
              (EuclideanSpace.single k (1 : ℝ))) z :=
        (HasFDerivAt.fun_sum fun k _ ↦ hd_k k).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ euclideanSpace_sum_single (∇ v w))
      exact hd_sum.fderiv
    rw [hfd_sum x hx, hfd_sum y hy, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin (n + 1),
            ((innerSL ℝ (∇ (fun w ↦ ⟪∇ v w, EuclideanSpace.single k 1⟫_ℝ) x)).smulRight
              (EuclideanSpace.single k (1 : ℝ)) -
             (innerSL ℝ (∇ (fun w ↦ ⟪∇ v w, EuclideanSpace.single k 1⟫_ℝ) y)).smulRight
              (EuclideanSpace.single k (1 : ℝ)))‖
        ≤ ∑ k : Fin (n + 1),
            ‖(innerSL ℝ (∇ (fun w ↦ ⟪∇ v w, EuclideanSpace.single k 1⟫_ℝ) x)).smulRight
              (EuclideanSpace.single k (1 : ℝ)) -
             (innerSL ℝ (∇ (fun w ↦ ⟪∇ v w, EuclideanSpace.single k 1⟫_ℝ) y)).smulRight
              (EuclideanSpace.single k (1 : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin (n + 1), (K_k k : ℝ) * dist x y ^ (α : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hsub :
              (innerSL ℝ (∇ (fun w ↦ ⟪∇ v w, EuclideanSpace.single k 1⟫_ℝ) x)).smulRight
                (EuclideanSpace.single k (1 : ℝ)) -
              (innerSL ℝ (∇ (fun w ↦ ⟪∇ v w, EuclideanSpace.single k 1⟫_ℝ) y)).smulRight
                (EuclideanSpace.single k (1 : ℝ)) =
              (innerSL ℝ (∇ (fun w ↦ ⟪∇ v w, EuclideanSpace.single k 1⟫_ℝ) x -
                ∇ (fun w ↦ ⟪∇ v w, EuclideanSpace.single k 1⟫_ℝ) y)).smulRight
                (EuclideanSpace.single k (1 : ℝ)) := by
            ext w; simp [sub_smul]
          rw [hsub, ContinuousLinearMap.norm_smulRight_apply]
          have hek : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
          rw [hek, mul_one]
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
          rw [innerSL_apply_apply, Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (norm_sub_le_of_holderOnWith (hK_k k) hx hy)
              (norm_nonneg w))
      _ = C_H * dist x y ^ (α : ℝ) := by rw [← Finset.sum_mul]
  have hsub : ball x₀ r₁ ⊆ ball x₀ R := ball_subset_ball h1R.le
  have hq_ne : ∀ x ∈ ball x₀ r₁, ⟪G x (∇ v x), ∇ v x⟫_ℝ ≠ 0 := fun x hx ↦
    ((mul_pos hmG (sq_pos_of_pos hc₀)).trans_le
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le (hgv_b x (hsub hx)).1 2)
        hmG.le).trans (hGe x (hsub hx) _).1)).ne'
  refine ⟨hv2, hH_hold, pointwise_div_eq_of_weakMetricPLaplace h1R (hρcd.mono hsub)
    (hGcd.mono hsub) ((hfh.continuousOn hα).mono hsub) hv2 hq_ne hv_sol⟩

end InteriorSchauder

/-! ### 3. Half-Space Boundary `C²` Regularity and Pointwise PDE -/

section HalfSpaceSchauder

private lemma hasFDerivWithinAt_halfSpace_of_hasFDerivAt_open
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r₁ : ℝ}
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {L : EuclideanSpace ℝ (Fin (n + 1)) → (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)}
    (hg : ContinuousOn g (ball x₀ r₁ ∩ {x | 0 ≤ x 0}))
    (hL : ContinuousOn L (ball x₀ r₁ ∩ {x | 0 ≤ x 0}))
    (hd : ∀ y ∈ ball x₀ r₁ ∩ {x | 0 < x 0}, HasFDerivAt g (L y) y)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ ball x₀ r₁ ∩ {x | 0 ≤ x 0}) :
    HasFDerivWithinAt g (L x) {y | 0 ≤ y 0} x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hL_cont : ContinuousWithinAt L (ball x₀ r₁ ∩ {y | 0 ≤ y 0}) x := hL x hx
  rw [Metric.continuousWithinAt_iff] at hL_cont
  obtain ⟨δ₁, hδ₁, hLδ⟩ := hL_cont ε hε
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp isOpen_ball x hx.1
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  rw [eventually_nhdsWithin_iff]
  filter_upwards [ball_mem_nhds x hδ] with y hy_dist hy_half
  rw [mem_ball] at hy_dist
  have hy_ball : y ∈ ball x₀ r₁ := hball₂ (mem_ball.mpr (hy_dist.trans_le (min_le_right _ _)))
  have hy_in : y ∈ ball x₀ r₁ ∩ {z | 0 ≤ z 0} := ⟨hy_ball, hy_half⟩
  let e₀ := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hgap : 0 < δ - dist y x := sub_pos.mpr hy_dist
  have hbound_s : ∀ s : ℝ, 0 < s → s < δ - dist y x →
      ‖g (y + s • e₀) - g (x + s • e₀) - L x (y - x)‖ ≤ ε * ‖y - x‖ := fun s hs hsgap ↦ by
    let φ : ℝ → ℝ := fun t ↦ g (x + s • e₀ + t • (y - x)) - L x (t • (y - x))
    have hmem_z : ∀ t ∈ Icc (0 : ℝ) 1,
        x + s • e₀ + t • (y - x) ∈ ball x₀ r₁ ∩ {z | 0 < z 0} ∧
        dist (x + s • e₀ + t • (y - x)) x < δ := fun t ht ↦ by
      have hdx : dist (x + s • e₀ + t • (y - x)) x < δ := by
        rw [dist_eq_norm]
        calc ‖x + s • e₀ + t • (y - x) - x‖ = ‖s • e₀ + t • (y - x)‖ := by abel_nf
          _ ≤ ‖s • e₀‖ + ‖t • (y - x)‖ := norm_add_le _ _
          _ = s + t * dist y x := by
              rw [norm_smul, norm_smul, he₀, mul_one, Real.norm_of_nonneg hs.le,
                Real.norm_of_nonneg ht.1, dist_eq_norm]
          _ ≤ s + 1 * dist y x := by gcongr; exact ht.2
          _ < δ := by linarith
      have hpos0 : 0 < (x + s • e₀ + t • (y - x)) 0 := by
        have hx0 : 0 ≤ x 0 := hx.2
        have hy0 : 0 ≤ y 0 := hy_half
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, e₀,
          PiLp.single_apply, ↓reduceIte, mul_one]
        nlinarith [ht.1, ht.2]
      exact ⟨⟨hball₂ (mem_ball.mpr (hdx.trans_le (min_le_right _ _))), hpos0⟩, hdx⟩
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt φ ((L (x + s • e₀ + t • (y - x)) - L x) (y - x)) (Icc 0 1) t :=
      fun t ht ↦ by
        have hz := (hmem_z t ht).1
        have harg : HasDerivAt (fun u : ℝ ↦ x + s • e₀ + u • (y - x)) (y - x) t := by
          simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add (x + s • e₀)
        have h1 : HasDerivAt (fun u : ℝ ↦ g (x + s • e₀ + u • (y - x)))
            (L (x + s • e₀ + t • (y - x)) (y - x)) t := by
          simpa [Function.comp_def] using (hd _ hz).comp_hasDerivAt t harg
        have h2 : HasDerivAt (fun u : ℝ ↦ L x (u • (y - x))) (L x (y - x)) t := by
          have hlin : HasDerivAt (fun u : ℝ ↦ u * L x (y - x)) (L x (y - x)) t := by
            simpa using (hasDerivAt_id t).mul_const (L x (y - x))
          exact hlin.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
            simp [map_smul, smul_eq_mul])
        exact (h1.sub h2).hasDerivWithinAt
    have hφ_bd : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(L (x + s • e₀ + t • (y - x)) - L x) (y - x)‖ ≤ ε * ‖y - x‖ := fun t ht ↦ by
      have hz := hmem_z t ht
      have hz0 : 0 ≤ (x + s • e₀ + t • (y - x)) 0 := le_of_lt hz.1.2
      have hLle : ‖L (x + s • e₀ + t • (y - x)) - L x‖ ≤ ε := by
        rw [← dist_eq_norm]
        exact (hLδ ⟨hz.1.1, hz0⟩ (hz.2.trans_le (min_le_left _ _))).le
      exact ((L (x + s • e₀ + t • (y - x)) - L x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hLle (norm_nonneg _))
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hφ_deriv hφ_bd (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hφ10 : φ 1 - φ 0 = g (y + s • e₀) - g (x + s • e₀) - L x (y - x) := by
      dsimp only [φ]
      have hy_eq : x + s • e₀ + (1 : ℝ) • (y - x) = y + s • e₀ := by rw [one_smul]; abel
      rw [hy_eq, zero_smul, add_zero, one_smul, map_zero, sub_zero]
      ring
    rw [hφ10, sub_zero, norm_one, mul_one] at hmvt
    exact hmvt
  have htend_pt : ∀ z ∈ ball x₀ r₁ ∩ {w : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ w 0},
      Tendsto (fun s : ℝ ↦ z + s • e₀) (𝓝[>] 0)
        (𝓝[ball x₀ r₁ ∩ {w | 0 ≤ w 0}] z) := fun z hz ↦ by
    have hcont : Continuous fun s : ℝ ↦ z + s • e₀ := by fun_prop
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
    have hopen : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), z + s • e₀ ∈ ball x₀ r₁ :=
      hcont.continuousAt (isOpen_ball.mem_nhds (by simpa using hz.1))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with s hs hs_ball
    refine ⟨hs_ball, ?_⟩
    change 0 ≤ (z + s • e₀) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_apply, ↓reduceIte,
      mul_one]
    have hz0 : 0 ≤ z 0 := hz.2
    linarith [mem_Ioi.mp hs]
  have hlim : Tendsto (fun s : ℝ ↦ ‖g (y + s • e₀) - g (x + s • e₀) - L x (y - x)‖) (𝓝[>] 0)
      (𝓝 ‖g y - g x - L x (y - x)‖) :=
    (((((hg y hy_in).tendsto).comp (htend_pt y hy_in)).sub
      (((hg x hx).tendsto).comp (htend_pt x hx))).sub tendsto_const_nhds).norm
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
      ‖g (y + s • e₀) - g (x + s • e₀) - L x (y - x)‖ ≤ ε * ‖y - x‖ := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hgap)] with s hs hs_lt
    exact hbound_s s hs hs_lt
  exact le_of_tendsto hlim hev

private lemma uniqueDiffOn_halfSpace :
    UniqueDiffOn ℝ ({x : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ x 0}) := by
  have hrange : range (𝓡∂ (n + 1)) = {x : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ x 0} :=
    range_euclideanHalfSpace (n + 1)
  rw [← hrange]
  exact (𝓡∂ (n + 1)).uniqueDiffOn

/-- Half-space `C²` regularity up to `{x 0 = 0}` and boundary pointwise divergence-form PDE for
a nondegenerate `C^{1,α}` weak metric `p`-Laplace solution whose coefficients are tangentially
`C^{1,α}` across `{x 0 = 0}` and agree on `{0 ≤ x 0}` with `C^{1,α}` fields `ρ1, G1`. -/
theorem contDiffOn_two_halfSpace_and_div_eq_of_weakMetricPLaplace
    {p : ℝ} (hp : 1 < p) {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ 0 = 0)
    {R r₁ : ℝ} (hr₁ : 0 < r₁) (h1R : r₁ < R) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {m_ρ M_ρ L_ρ m_G M_G L_G c₀ M_v M_f : ℝ}
    (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hLρ : 0 ≤ L_ρ)
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G) (hLG : 0 ≤ L_G)
    (hc₀ : 0 < c₀) (hcM : c₀ ≤ M_v) (hMf : 0 ≤ M_f)
    {ρ ρ1 f v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G G1 : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {dρ : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {dG : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    {K_ρ K_G K_f K_gv K_dρ1 K_dG1 : ℝ≥0}
    (hρb : ∀ x ∈ ball x₀ R, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ)
    (hGs : ∀ x ∈ ball x₀ R, (G x).toLinearMap.IsSymmetric)
    (hGe : ∀ x ∈ ball x₀ R, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧ ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)
    (hfb : ∀ x ∈ ball x₀ R, |f x| ≤ M_f)
    (hρh : HolderOnWith K_ρ α ρ (ball x₀ R))
    (hGh : HolderOnWith K_G α G (ball x₀ R))
    (hfh : HolderOnWith K_f α f (ball x₀ R))
    (hv_cd : ContDiffOn ℝ 1 v (ball x₀ R))
    (hgv_b : ∀ x ∈ ball x₀ R, c₀ ≤ ‖∇ v x‖ ∧ ‖∇ v x‖ ≤ M_v)
    (hgv_h : HolderOnWith K_gv α (∇ v) (ball x₀ R))
    (hv_sol : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R, ⟪ρ x • metricPLaplaceVec p (G x) (∇ v x),
        ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ = ∫ x in ball x₀ R, f x * φ x)
    (htang : ∀ k : Fin (n + 1), k ≠ 0 →
      (∀ x ∈ ball x₀ R, ∀ h : ℝ, x + h • EuclideanSpace.single k 1 ∈ ball x₀ R →
        |ρ (x + h • EuclideanSpace.single k 1) - ρ x| ≤ L_ρ * |h|) ∧
      (∀ x ∈ ball x₀ R, ∀ h : ℝ, x + h • EuclideanSpace.single k 1 ∈ ball x₀ R →
        ‖G (x + h • EuclideanSpace.single k 1) - G x‖ ≤ L_G * |h|) ∧
      (∀ x ∈ ball x₀ R, HasDerivAt (fun t : ℝ ↦ ρ (x + t • EuclideanSpace.single k 1))
        (dρ k x) (0 : ℝ)) ∧
      (∀ x ∈ ball x₀ R, HasDerivAt (fun t : ℝ ↦ G (x + t • EuclideanSpace.single k 1))
        (dG k x) (0 : ℝ)) ∧
      (∃ K : ℝ≥0, HolderOnWith K α (dρ k) (ball x₀ R)) ∧
      (∃ K : ℝ≥0, HolderOnWith K α (dG k) (ball x₀ R)))
    (hρ1cd : ContDiffOn ℝ 1 ρ1 (ball x₀ R))
    (hG1cd : ContDiffOn ℝ 1 G1 (ball x₀ R))
    (hρ1db : ∀ x ∈ ball x₀ R, ‖fderiv ℝ ρ1 x‖ ≤ L_ρ)
    (hG1db : ∀ x ∈ ball x₀ R, ‖fderiv ℝ G1 x‖ ≤ L_G)
    (hρ1dh : HolderOnWith K_dρ1 α (fderiv ℝ ρ1) (ball x₀ R))
    (hG1dh : HolderOnWith K_dG1 α (fderiv ℝ G1) (ball x₀ R))
    (hρ1eq : EqOn ρ1 ρ (ball x₀ R ∩ {x | 0 ≤ x 0}))
    (hG1eq : EqOn G1 G (ball x₀ R ∩ {x | 0 ≤ x 0})) :
    ContDiffOn ℝ 2 v ({x | 0 ≤ x 0} ∩ ball x₀ r₁) ∧
      ∑ i : Fin (n + 1),
        fderivWithin ℝ (fun y ↦ ⟪ρ1 y • metricPLaplaceVec p (G1 y) (∇ v y),
          EuclideanSpace.single i 1⟫_ℝ) {x | 0 ≤ x 0} x₀ (EuclideanSpace.single i 1) =
        -f x₀ := by
  let H : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | 0 ≤ x 0}
  let Ho : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | 0 < x 0}
  let e : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦ EuclideanSpace.single k 1
  have hsub : ball x₀ r₁ ⊆ ball x₀ R := ball_subset_ball h1R.le
  -- Step 1: Tangential components `⟪∇v ·, e k⟫` (`k ≠ 0`) are `C¹` on `ball x₀ r₁`.
  have htang_cd : ∀ k : Fin (n + 1), k ≠ 0 →
      ContDiffOn ℝ 1 (fun x ↦ ⟪∇ v x, e k⟫_ℝ) (ball x₀ r₁) := fun k hk ↦ by
    obtain ⟨hρl, hGl, hdρk, hdGk, ⟨Kdρ, hKdρ⟩, ⟨KdG, hKdG⟩⟩ := htang k hk
    have hek : ‖e k‖ = 1 := by simp [e]
    exact (exists_contDiffOn_one_holder_grad_inner_of_weakMetricPLaplace
      hp hek hr₁ h1R hα hα1 hmρ hMρ hLρ hmG hMG hLG hc₀ hcM hMf
      hρb hGs hGe hρl hGl hdρk hdGk hfb hρh hKdρ hGh hKdG hfh hv_cd hgv_b hgv_h hv_sol).1
  -- Step 2: Interior `C²` and pointwise PDE on the open upper half-ball `ball x₀ r₁ ∩ Ho`.
  have hinterior : ∀ y ∈ ball x₀ r₁ ∩ Ho,
      ContDiffAt ℝ 2 v y ∧
      ∑ i : Fin (n + 1),
        fderiv ℝ (fun z ↦ ⟪ρ1 z • metricPLaplaceVec p (G1 z) (∇ v z), e i⟫_ℝ) y (e i) =
        -f y := fun y hy ↦ by
    have hopen : IsOpen (ball x₀ R ∩ Ho) :=
      isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hopen y ⟨hsub hy.1, hy.2⟩
    have hball_R : ball y ε ⊆ ball x₀ R := hball_sub.trans inter_subset_left
    have hball_H : ball y ε ⊆ ball x₀ R ∩ H := fun z hz ↦
      ⟨(hball_sub hz).1, show (0 : ℝ) ≤ z 0 from le_of_lt (hball_sub hz).2⟩
    have hv_sol_y : ∀ φ : 𝓓(⟨ball y ε, isOpen_ball⟩, ℝ),
        ∫ z in ball y ε, ⟪ρ1 z • metricPLaplaceVec p (G1 z) (∇ v z),
          ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) z⟫_ℝ = ∫ z in ball y ε, f z * φ z :=
      fun φ ↦ by
        let ψ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ) :=
          ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hball_R⟩
        have h1 := hv_sol ψ
        have hL : ∫ z in ball x₀ R, ⟪ρ z • metricPLaplaceVec p (G z) (∇ v z),
            ∇ (φ : _ → ℝ) z⟫_ℝ =
            ∫ z in ball y ε, ⟪ρ1 z • metricPLaplaceVec p (G1 z) (∇ v z),
              ∇ (φ : _ → ℝ) z⟫_ℝ := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
              rw [gradient_of_notMem_tsupport (fun hm ↦ hz (hball_R (φ.tsupport_subset hm))),
                inner_zero_right],
            setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
              rw [gradient_of_notMem_tsupport (fun hm ↦ hz (φ.tsupport_subset hm)),
                inner_zero_right]]
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          by_cases hz : z ∈ ball y ε
          · dsimp only
            rw [hρ1eq (hball_H hz), hG1eq (hball_H hz)]
          · dsimp only
            rw [gradient_of_notMem_tsupport (fun hm ↦ hz (φ.tsupport_subset hm)),
              inner_zero_right, inner_zero_right]
        have hR : ∫ z in ball x₀ R, f z * φ z = ∫ z in ball y ε, f z * φ z := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
              rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hz (hball_R (φ.tsupport_subset hm))),
                mul_zero],
            setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
              rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hz (φ.tsupport_subset hm)),
                mul_zero]]
        have hψ : (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) = φ := TestFunction.coe_mk
        rw [hψ] at h1
        rw [← hL, ← hR]
        exact h1
    have hloc := contDiffOn_two_and_div_eq_of_weakMetricPLaplace hp (half_pos hε) (half_lt_self hε)
      hα hα1 hmρ hMρ hLρ hmG hMG hLG hc₀ hcM hMf
      (hρ1cd.mono hball_R) (hG1cd.mono hball_R)
      (fun z hz ↦ by rw [hρ1eq (hball_H hz)]; exact hρb z (hball_R hz))
      (fun z hz ↦ by rw [hG1eq (hball_H hz)]; exact hGs z (hball_R hz))
      (fun z hz ↦ by rw [hG1eq (hball_H hz)]; exact hGe z (hball_R hz))
      (fun z hz ↦ hρ1db z (hball_R hz)) (fun z hz ↦ hG1db z (hball_R hz))
      (hρ1dh.mono hball_R) (hG1dh.mono hball_R)
      (fun z hz ↦ hfb z (hball_R hz)) (hfh.mono hball_R)
      (hv_cd.mono hball_R) (fun z hz ↦ hgv_b z (hball_R hz)) (hgv_h.mono hball_R) hv_sol_y
    exact ⟨hloc.1.contDiffAt (ball_mem_nhds y (half_pos hε)),
      hloc.2.2 y (mem_ball_self (half_pos hε))⟩
  -- Step 3: Solve algebraically for `∂₀(∂₀v)` on `ball x₀ r₁ ∩ H` via the PDE.
  let A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x ↦ metricPLaplaceMatrix p (ρ1 x) (G1 x) (∇ v x)
  let B : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
    ∑ i : Fin (n + 1),
      ⟪fderiv ℝ ρ1 x (e i) • metricPLaplaceVec p (G1 x) (∇ v x) +
        ρ1 x • metricPLaplaceMetricDeriv p (G1 x) (fderiv ℝ G1 x (e i)) (∇ v x), e i⟫_ℝ
  let D : Fin (n + 1) → Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun i j x ↦
    if j ≠ 0 then fderiv ℝ (fun z ↦ ⟪∇ v z, e j⟫_ℝ) x (e i)
    else fderiv ℝ (fun z ↦ ⟪∇ v z, e i⟫_ℝ) x (e 0)
  let h₀₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦
    (-f x - B x -
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = 0 ∧ j = 0 then 0 else A x i j * D i j x) /
      A x 0 0
  have hgv_cont : ContinuousOn (∇ v) (ball x₀ R) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hv_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hA00_pos : ∀ x ∈ ball x₀ r₁ ∩ H, 0 < A x 0 0 := fun x hx ↦ by
    have hell := uniformlyEllipticOn_metricPLaplaceMatrix (ρ := ρ1) (G := G1) (g := ∇ v)
      hp hmρ hMρ hmG hMG hc₀ hcM (S := ball x₀ r₁ ∩ H)
      (fun z hz ↦ by rw [hρ1eq ⟨hsub hz.1, hz.2⟩]; exact hρb z (hsub hz.1))
      (fun z hz ↦ by rw [hG1eq ⟨hsub hz.1, hz.2⟩]; exact hGs z (hsub hz.1))
      (fun z hz ↦ by rw [hG1eq ⟨hsub hz.1, hz.2⟩]; exact hGe z (hsub hz.1))
      (fun z hz ↦ hgv_b z (hsub hz.1))
    have h1 := ((uniformlyEllipticOn_iff.mp hell).2.2 hx).1 (e 0)
    have hlam : 0 < m_ρ * min 1 (p - 1) * min ((m_G * c₀ ^ 2) ^ ((p - 2) / 2))
        ((M_G * M_v ^ 2) ^ ((p - 2) / 2)) * m_G := (uniformlyEllipticOn_iff.mp hell).1
    have he0 : ‖e 0‖ = 1 := by simp [e]
    have hdot : (metricPLaplaceMatrix p (ρ1 x) (G1 x) (∇ v x)).toQuadraticForm' (e 0).ofLp =
        A x 0 0 := by
      rw [← matrixBilinearForm_self, matrixBilinearForm_metricPLaplaceMatrix]
      simp only [A, e, metricPLaplaceMatrix_apply, real_inner_smul_left]
    rw [hdot, he0, one_pow, mul_one] at h1
    exact hlam.trans_le h1
  have hq1_pos : ∀ x ∈ ball x₀ r₁ ∩ H, 0 < ⟪G1 x (∇ v x), ∇ v x⟫_ℝ := fun x hx ↦ by
    rw [hG1eq ⟨hsub hx.1, hx.2⟩]
    exact (mul_pos hmG (sq_pos_of_pos hc₀)).trans_le
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le (hgv_b x (hsub hx.1)).1 2)
        hmG.le).trans (hGe x (hsub hx.1) _).1)
  have hA_cont : ∀ i j, ContinuousOn (fun x ↦ A x i j) (ball x₀ r₁ ∩ H) := fun i j ↦ by
    have h1 : ContinuousOn (fun x ↦ ρ1 x • metricPLaplaceDeriv p (G1 x) (∇ v x) (e j))
        (ball x₀ r₁ ∩ H) := by
      have hGg : ContinuousOn (fun x ↦ G1 x (∇ v x)) (ball x₀ r₁ ∩ H) :=
        (hG1cd.continuousOn.mono (inter_subset_left.trans hsub)).clm_apply
          (hgv_cont.mono (inter_subset_left.trans hsub))
      have hGej : ContinuousOn (fun x ↦ G1 x (e j)) (ball x₀ r₁ ∩ H) :=
        (hG1cd.continuousOn.mono (inter_subset_left.trans hsub)).clm_apply continuousOn_const
      have hq : ContinuousOn (fun x ↦ ⟪G1 x (∇ v x), ∇ v x⟫_ℝ) (ball x₀ r₁ ∩ H) :=
        hGg.inner (hgv_cont.mono (inter_subset_left.trans hsub))
      have hq2 : ContinuousOn (fun x ↦ ⟪G1 x (∇ v x), ∇ v x⟫_ℝ ^ ((p - 2) / 2))
          (ball x₀ r₁ ∩ H) :=
        hq.rpow_const fun x hx ↦ Or.inl (hq1_pos x hx).ne'
      have hq4 : ContinuousOn (fun x ↦ ⟪G1 x (∇ v x), ∇ v x⟫_ℝ ^ ((p - 4) / 2))
          (ball x₀ r₁ ∩ H) :=
        hq.rpow_const fun x hx ↦ Or.inl (hq1_pos x hx).ne'
      have hderiv : ContinuousOn (fun x ↦ metricPLaplaceDeriv p (G1 x) (∇ v x) (e j))
          (ball x₀ r₁ ∩ H) := by
        have hsum := (hq2.smul hGej).add (((hq4.const_mul (p - 2)).mul (hGg.inner
          (continuousOn_const (c := e j)))).smul hGg)
        exact hsum.congr fun x _ ↦ by simp [metricPLaplaceDeriv_apply]
      exact (hρ1cd.continuousOn.mono (inter_subset_left.trans hsub)).smul hderiv
    have h2 : ContinuousOn
        (fun x ↦ ⟪ρ1 x • metricPLaplaceDeriv p (G1 x) (∇ v x) (e j), e i⟫_ℝ)
        (ball x₀ r₁ ∩ H) := h1.inner continuousOn_const
    exact h2.congr fun x _ ↦ by
      simp only [A, e, metricPLaplaceMatrix_apply, real_inner_smul_left]
  have hB_cont : ContinuousOn B (ball x₀ r₁ ∩ H) := by
    refine continuousOn_sum_finset fun i _ ↦ ?_
    have hGg : ContinuousOn (fun x ↦ G1 x (∇ v x)) (ball x₀ r₁ ∩ H) :=
      (hG1cd.continuousOn.mono (inter_subset_left.trans hsub)).clm_apply
        (hgv_cont.mono (inter_subset_left.trans hsub))
    have hdG_i : ContinuousOn (fun x ↦ fderiv ℝ G1 x (e i)) (ball x₀ r₁ ∩ H) :=
      ((hG1cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
        (inter_subset_left.trans hsub)).clm_apply continuousOn_const
    have hdGg : ContinuousOn (fun x ↦ fderiv ℝ G1 x (e i) (∇ v x)) (ball x₀ r₁ ∩ H) :=
      hdG_i.clm_apply (hgv_cont.mono (inter_subset_left.trans hsub))
    have hq : ContinuousOn (fun x ↦ ⟪G1 x (∇ v x), ∇ v x⟫_ℝ) (ball x₀ r₁ ∩ H) :=
      hGg.inner (hgv_cont.mono (inter_subset_left.trans hsub))
    have hq2 : ContinuousOn (fun x ↦ ⟪G1 x (∇ v x), ∇ v x⟫_ℝ ^ ((p - 2) / 2))
        (ball x₀ r₁ ∩ H) :=
      hq.rpow_const fun x hx ↦ Or.inl (hq1_pos x hx).ne'
    have hq4 : ContinuousOn (fun x ↦ ⟪G1 x (∇ v x), ∇ v x⟫_ℝ ^ ((p - 4) / 2))
        (ball x₀ r₁ ∩ H) :=
      hq.rpow_const fun x hx ↦ Or.inl (hq1_pos x hx).ne'
    have hvec : ContinuousOn (fun x ↦ metricPLaplaceVec p (G1 x) (∇ v x)) (ball x₀ r₁ ∩ H) :=
      (hq2.smul hGg).congr fun x _ ↦ by simp [metricPLaplaceVec_def]
    have hmd : ContinuousOn (fun x ↦ metricPLaplaceMetricDeriv p (G1 x) (fderiv ℝ G1 x (e i))
        (∇ v x)) (ball x₀ r₁ ∩ H) :=
      ((((hq4.const_mul ((p - 2) / 2)).mul (hdGg.inner
        (hgv_cont.mono (inter_subset_left.trans hsub)))).smul hGg).add (hq2.smul hdGg)).congr
        fun x _ ↦ by simp [metricPLaplaceMetricDeriv_def]
    have hdρ_i : ContinuousOn (fun x ↦ fderiv ℝ ρ1 x (e i)) (ball x₀ r₁ ∩ H) :=
      ((hρ1cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
        (inter_subset_left.trans hsub)).clm_apply continuousOn_const
    exact ((hdρ_i.smul hvec).add ((hρ1cd.continuousOn.mono
      (inter_subset_left.trans hsub)).smul hmd)).inner continuousOn_const
  have hD_cont : ∀ i j : Fin (n + 1), ¬(i = 0 ∧ j = 0) →
      ContinuousOn (D i j) (ball x₀ r₁ ∩ H) := fun i j hij ↦ by
    by_cases hj : j ≠ 0
    · refine ((((htang_cd j hj).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
        inter_subset_left).clm_apply (continuousOn_const (c := e i))).congr fun x _ ↦ ?_
      simp [D, hj]
    · push Not at hj
      have hi : i ≠ 0 := fun hi0 ↦ hij ⟨hi0, hj⟩
      refine ((((htang_cd i hi).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
        inter_subset_left).clm_apply (continuousOn_const (c := e 0))).congr fun x _ ↦ ?_
      simp [D, hj]
  have hh₀₀_cont : ContinuousOn h₀₀ (ball x₀ r₁ ∩ H) := by
    refine (((((hfh.continuousOn hα).mono (inter_subset_left.trans hsub)).neg.sub hB_cont).sub
      (continuousOn_sum_finset fun i _ ↦ continuousOn_sum_finset fun j _ ↦ ?_)).div
      (hA_cont 0 0) fun x hx ↦ (hA00_pos x hx).ne')
    by_cases hij : i = 0 ∧ j = 0
    · exact (continuousOn_const (c := (0 : ℝ))).congr fun x _ ↦ by simp [hij]
    · exact ((hA_cont i j).mul (hD_cont i j hij)).congr fun x _ ↦ by simp [hij]
  -- Step 4: Verify `L y` is the Fréchet derivative of `⟪∇v ·, e 0⟫` on `ball x₀ r₁ ∩ Ho`.
  let L : EuclideanSpace ℝ (Fin (n + 1)) → (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) := fun x ↦
    h₀₀ x • innerSL ℝ (e 0) +
      ∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)),
        (fderiv ℝ (fun z ↦ ⟪∇ v z, e k⟫_ℝ) x (e 0)) • innerSL ℝ (e k)
  have hL_cont : ContinuousOn L (ball x₀ r₁ ∩ H) := by
    refine (hh₀₀_cont.smul continuousOn_const).add (continuousOn_sum_finset fun k hk ↦ ?_)
    have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
    exact ((((htang_cd k hk0).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
      inter_subset_left).clm_apply continuousOn_const).smul continuousOn_const
  have hsym_open : ∀ y ∈ ball x₀ r₁ ∩ Ho, ∀ i j : Fin (n + 1),
      fderiv ℝ (fun z ↦ ⟪∇ v z, e j⟫_ℝ) y (e i) =
      fderiv ℝ (fun z ↦ ⟪∇ v z, e i⟫_ℝ) y (e j) := fun y hy i j ↦ by
    have hv2y := (hinterior y hy).1
    have hsym := hv2y.isSymmSndFDerivAt (by simp) (e i) (e j)
    have hfd_eq : ∀ k, fderiv ℝ (fun z ↦ ⟪∇ v z, e k⟫_ℝ) y =
        (ContinuousLinearMap.apply ℝ ℝ (e k)).comp (fderiv ℝ (fderiv ℝ v) y) := fun k ↦ by
      have hev : (fun z ↦ ⟪∇ v z, e k⟫_ℝ) =ᶠ[𝓝 y] (fun z ↦ fderiv ℝ v z (e k)) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hsub hy.1)) fun z _ ↦ by
          rw [inner_gradient_left]
      have hd_fv : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) y) y :=
        ((hv2y.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
      have hd_k :=
        ((ContinuousLinearMap.apply ℝ ℝ (e k)).hasFDerivAt.comp y hd_fv).congr_of_eventuallyEq hev
      exact hd_k.fderiv
    rw [hfd_eq j, hfd_eq i]
    simpa [ContinuousLinearMap.comp_apply] using hsym
  have hopen_deriv : ∀ y ∈ ball x₀ r₁ ∩ Ho,
      HasFDerivAt (fun z ↦ ⟪∇ v z, e 0⟫_ℝ) (L y) y := fun y hy ↦ by
    have hy0 : 0 ≤ y 0 := le_of_lt hy.2
    have hv2y := (hinterior y hy).1
    have hgv_dy : DifferentiableAt ℝ (∇ v) y :=
      (InnerProductSpace.toDual ℝ _).symm.differentiableAt.comp y
        ((hv2y.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
    have hg0_dy : DifferentiableAt ℝ (fun z ↦ ⟪∇ v z, e 0⟫_ℝ) y :=
      hgv_dy.inner ℝ (differentiableAt_const (e 0))
    have hpde := (hinterior y hy).2
    have hchain : ∀ i : Fin (n + 1),
        fderiv ℝ (fun z ↦ ⟪ρ1 z • metricPLaplaceVec p (G1 z) (∇ v z), e i⟫_ℝ) y (e i) =
        ⟪fderiv ℝ ρ1 y (e i) • metricPLaplaceVec p (G1 y) (∇ v y) +
          ρ1 y • metricPLaplaceMetricDeriv p (G1 y) (fderiv ℝ G1 y (e i)) (∇ v y), e i⟫_ℝ +
          ∑ j : Fin (n + 1), A y i j * fderiv ℝ (fun z ↦ ⟪∇ v z, e j⟫_ℝ) y (e i) := fun i ↦ by
      have hρdy : HasFDerivAt ρ1 (fderiv ℝ ρ1 y) y :=
        ((hρ1cd.differentiableOn one_ne_zero y (hsub hy.1)).differentiableAt
          (isOpen_ball.mem_nhds (hsub hy.1))).hasFDerivAt
      have hGdy : HasFDerivAt G1 (fderiv ℝ G1 y) y :=
        ((hG1cd.differentiableOn one_ne_zero y (hsub hy.1)).differentiableAt
          (isOpen_ball.mem_nhds (hsub hy.1))).hasFDerivAt
      have hGs_y : (G1 y).toLinearMap.IsSymmetric := by
        rw [hG1eq ⟨hsub hy.1, hy0⟩]; exact hGs y (hsub hy.1)
      have hdt := hasDerivAt_smul_metricPLaplaceVec (p := p) (w := e i) hρdy hGdy
        hgv_dy.hasFDerivAt hGs_y (hq1_pos y ⟨hy.1, hy0⟩)
      have hdt_in := hdt.inner ℝ (hasDerivAt_const (0 : ℝ) (e i))
      simp only [inner_zero_right, zero_add] at hdt_in
      have hF_dy : DifferentiableAt ℝ
          (fun z ↦ ⟪ρ1 z • metricPLaplaceVec p (G1 z) (∇ v z), e i⟫_ℝ) y := by
        have hGg : DifferentiableAt ℝ (fun z ↦ G1 z (∇ v z)) y :=
          hGdy.differentiableAt.clm_apply hgv_dy
        have hq : DifferentiableAt ℝ (fun z ↦ ⟪G1 z (∇ v z), ∇ v z⟫_ℝ) y :=
          hGg.inner ℝ hgv_dy
        have hpow : DifferentiableAt ℝ (fun z ↦ ⟪G1 z (∇ v z), ∇ v z⟫_ℝ ^ ((p - 2) / 2)) y :=
          hq.rpow_const (Or.inl (hq1_pos y ⟨hy.1, hy0⟩).ne')
        have hvec : DifferentiableAt ℝ (fun z ↦ metricPLaplaceVec p (G1 z) (∇ v z)) y :=
          (hpow.smul hGg).congr_of_eventuallyEq
            (Eventually.of_forall fun z ↦ by simp [metricPLaplaceVec_def])
        exact (hρdy.differentiableAt.smul hvec).inner ℝ (differentiableAt_const (e i))
      have hline : HasDerivAt (fun t : ℝ ↦ y + t • e i) (e i) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add y
      have hdt_lhs : HasDerivAt
          (fun t : ℝ ↦ ⟪ρ1 (y + t • e i) • metricPLaplaceVec p (G1 (y + t • e i))
            (∇ v (y + t • e i)), e i⟫_ℝ)
          (fderiv ℝ (fun z ↦ ⟪ρ1 z • metricPLaplaceVec p (G1 z) (∇ v z), e i⟫_ℝ) y (e i))
          (0 : ℝ) := by
        have h0 : HasFDerivAt (fun z ↦ ⟪ρ1 z • metricPLaplaceVec p (G1 z) (∇ v z), e i⟫_ℝ)
            (fderiv ℝ (fun z ↦ ⟪ρ1 z • metricPLaplaceVec p (G1 z) (∇ v z), e i⟫_ℝ) y)
            (y + (0 : ℝ) • e i) := by simpa using hF_dy.hasFDerivAt
        simpa [Function.comp_def] using h0.comp_hasDerivAt (0 : ℝ) hline
      have heq_i := hdt_lhs.unique hdt_in
      rw [heq_i, smul_add, ← add_assoc, inner_add_left]
      congr 1
      have hrepr : fderiv ℝ (∇ v) y (e i) =
          ∑ j : Fin (n + 1), fderiv ℝ (fun z ↦ ⟪∇ v z, e j⟫_ℝ) y (e i) • e j := by
        conv_lhs => rw [euclideanSpace_sum_single (fderiv ℝ (∇ v) y (e i))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdj : HasFDerivAt (fun z ↦ ⟪∇ v z, e j⟫_ℝ)
            ((innerSL ℝ (e j)).comp (fderiv ℝ (∇ v) y)) y := by
          have h1 := (innerSL ℝ (e j)).hasFDerivAt.comp y hgv_dy.hasFDerivAt
          exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
            simp [real_inner_comm])
        rw [hdj.fderiv]
        simp [e, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
      rw [hrepr, map_sum, Finset.smul_sum, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_comm (ρ1 y), inner_smul_left, conj_trivial, mul_comm]
      simp only [A, e, metricPLaplaceMatrix_apply, real_inner_smul_left]
    simp_rw [hchain] at hpde
    rw [Finset.sum_add_distrib] at hpde
    have hsplit : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          A y i j * fderiv ℝ (fun z ↦ ⟪∇ v z, e j⟫_ℝ) y (e i) =
        A y 0 0 * fderiv ℝ (fun z ↦ ⟪∇ v z, e 0⟫_ℝ) y (e 0) +
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            if i = 0 ∧ j = 0 then 0 else A y i j * D i j y := by
      have hterm : ∀ i j : Fin (n + 1),
          A y i j * fderiv ℝ (fun z ↦ ⟪∇ v z, e j⟫_ℝ) y (e i) =
          (if i = 0 ∧ j = 0 then A y 0 0 * fderiv ℝ (fun z ↦ ⟪∇ v z, e 0⟫_ℝ) y (e 0) else 0) +
            (if i = 0 ∧ j = 0 then 0 else A y i j * D i j y) := fun i j ↦ by
        by_cases hij : i = 0 ∧ j = 0
        · rcases hij with ⟨rfl, rfl⟩; simp
        · simp only [hij, ↓reduceIte, zero_add]
          congr 1
          by_cases hj : j ≠ 0
          · simp [D, hj]
          · push Not at hj; subst hj
            simp only [D, ne_eq, not_true_eq_false, ↓reduceIte]
            exact hsym_open y hy i 0
      trans ∑ i : Fin (n + 1),
        ((∑ j : Fin (n + 1),
            if i = 0 ∧ j = 0 then A y 0 0 * fderiv ℝ (fun z ↦ ⟪∇ v z, e 0⟫_ℝ) y (e 0) else 0) +
          ∑ j : Fin (n + 1), if i = 0 ∧ j = 0 then 0 else A y i j * D i j y)
      · exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ hterm i j
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp
        · intro j _ hj; simp [hj]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hh₀₀_eq : h₀₀ y = fderiv ℝ (fun z ↦ ⟪∇ v z, e 0⟫_ℝ) y (e 0) := by
      have hApos := (hA00_pos y ⟨hy.1, hy0⟩).ne'
      dsimp only [h₀₀]
      rw [div_eq_iff hApos]
      change B y + _ = -f y at hpde
      linarith
    have hL_eq : L y = fderiv ℝ (fun z ↦ ⟪∇ v z, e 0⟫_ℝ) y := by
      ext w
      rw [euclideanSpace_sum_single w, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, map_smul]
      congr 1
      change L y (e k) = fderiv ℝ (fun z ↦ ⟪∇ v z, e 0⟫_ℝ) y (e k)
      dsimp only [L]
      simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, innerSL_apply_apply]
      by_cases hk : k = 0
      · subst hk
        have h00 : ⟪e 0, e 0⟫_ℝ = 1 := by simp [e]
        have hsum0 : ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)),
            fderiv ℝ (fun z ↦ ⟪∇ v z, e j⟫_ℝ) y (e 0) * ⟪e j, e 0⟫_ℝ = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
          simp [e, EuclideanSpace.inner_single_left, hj0.symm]
        rw [h00, mul_one, hsum0, add_zero, hh₀₀_eq]
      · have h0k : ⟪e 0, e k⟫_ℝ = 0 := by
          simp [e, EuclideanSpace.inner_single_left, hk]
        have hsumk : ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)),
            fderiv ℝ (fun z ↦ ⟪∇ v z, e j⟫_ℝ) y (e 0) * ⟪e j, e k⟫_ℝ =
            fderiv ℝ (fun z ↦ ⟪∇ v z, e k⟫_ℝ) y (e 0) := by
          rw [Finset.sum_eq_single k]
          · simp [e]
          · intro j _ hjk
            simp [e, EuclideanSpace.inner_single_left, hjk]
          · intro hkmem; exact absurd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) hkmem
        rw [h0k, mul_zero, zero_add, hsumk]
        exact hsym_open y hy 0 k
    rw [hL_eq]
    exact hg0_dy.hasFDerivAt
  -- Step 5: Upgrade `⟪∇v ·, e 0⟫` to `C¹` on `H ∩ ball x₀ r₁`, hence `v` to `C²` there.
  have hS_ud : UniqueDiffOn ℝ (H ∩ ball x₀ r₁) := uniqueDiffOn_halfSpace.inter isOpen_ball
  have hS_eq : H ∩ ball x₀ r₁ = ball x₀ r₁ ∩ H := Set.inter_comm _ _
  have hg0_deriv : ∀ x ∈ H ∩ ball x₀ r₁,
      HasFDerivWithinAt (fun z ↦ ⟪∇ v z, e 0⟫_ℝ) (L x) (H ∩ ball x₀ r₁) x := fun x hx ↦
    (hasFDerivWithinAt_halfSpace_of_hasFDerivAt_open
      ((hgv_cont.mono (inter_subset_left.trans hsub)).inner continuousOn_const)
      hL_cont hopen_deriv ⟨hx.2, hx.1⟩).mono inter_subset_left
  have hg0_cd : ContDiffOn ℝ 1 (fun z ↦ ⟪∇ v z, e 0⟫_ℝ) (H ∩ ball x₀ r₁) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderivWithin hS_ud]
    refine ⟨fun x hx ↦ (hg0_deriv x hx).differentiableWithinAt, by simp, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    refine (hL_cont.mono (by rw [hS_eq])).congr fun x hx ↦ ?_
    exact (hg0_deriv x hx).fderivWithin (hS_ud x hx)
  have hgv_cd : ContDiffOn ℝ 1 (∇ v) (H ∩ ball x₀ r₁) := by
    have hcomp_cd : ∀ k : Fin (n + 1),
        ContDiffOn ℝ 1 (fun z ↦ ⟪∇ v z, e k⟫_ℝ) (H ∩ ball x₀ r₁) := fun k ↦ by
      by_cases hk : k = 0
      · subst hk; exact hg0_cd
      · exact (htang_cd k hk).mono inter_subset_right
    exact (ContDiffOn.sum fun k _ ↦ (hcomp_cd k).smul contDiffOn_const).congr fun x _ ↦
      euclideanSpace_sum_single (∇ v x)
  have hv2_on : ContDiffOn ℝ 2 v (H ∩ ball x₀ r₁) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderivWithin hS_ud]
    refine ⟨(hv_cd.mono (inter_subset_right.trans hsub)).differentiableOn one_ne_zero, by simp, ?_⟩
    have hfd_eq : EqOn (fderivWithin ℝ v (H ∩ ball x₀ r₁))
        (fun x ↦ InnerProductSpace.toDual ℝ _ (∇ v x)) (H ∩ ball x₀ r₁) := fun x hx ↦ by
      have hd : HasFDerivAt v (InnerProductSpace.toDual ℝ _ (∇ v x)) x :=
        hasGradientAt_iff_hasFDerivAt.mp
          ((hv_cd.differentiableOn one_ne_zero x (hsub hx.2)).differentiableAt
            (isOpen_ball.mem_nhds (hsub hx.2))).hasGradientAt
      exact hd.hasFDerivWithinAt.fderivWithin (hS_ud x hx)
    exact ((InnerProductSpace.toDual ℝ _).contDiff.comp_contDiffOn hgv_cd).congr hfd_eq
  have hx₀_S : x₀ ∈ H ∩ ball x₀ r₁ := ⟨by simp [H, hx₀], mem_ball_self hr₁⟩
  -- Step 6: Pass the interior PDE on `ball x₀ r₁ ∩ Ho` to the boundary point `x₀` by continuity.
  let F1 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ ρ1 y • metricPLaplaceVec p (G1 y) (∇ v y)
  have hF1_cd : ContDiffOn ℝ 1 F1 (H ∩ ball x₀ r₁) :=
    contDiffOn_one_smul_metricPLaplaceVec (hρ1cd.mono (inter_subset_right.trans hsub))
      (hG1cd.mono (inter_subset_right.trans hsub)) hgv_cd
      fun x hx ↦ (hq1_pos x ⟨hx.2, hx.1⟩).ne'
  have hdiv_cont : ContinuousOn (fun x ↦ ∑ i : Fin (n + 1),
      fderivWithin ℝ (fun y ↦ ⟪F1 y, e i⟫_ℝ) (H ∩ ball x₀ r₁) x (e i)) (H ∩ ball x₀ r₁) :=
    continuousOn_sum_finset fun i _ ↦
      ((hF1_cd.inner ℝ contDiffOn_const).continuousOn_fderivWithin hS_ud le_rfl).clm_apply
        continuousOn_const
  have hcont_ray : Continuous fun s : ℝ ↦ x₀ + s • e 0 := by fun_prop
  have hopen_ray : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), x₀ + s • e 0 ∈ ball x₀ r₁ :=
    hcont_ray.continuousAt (isOpen_ball.mem_nhds (by simpa using hr₁))
  have htend_x₀ : Tendsto (fun s : ℝ ↦ x₀ + s • e 0) (𝓝[>] 0) (𝓝[H ∩ ball x₀ r₁] x₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (hcont_ray.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen_ray] with s hs hs_ball
    refine ⟨?_, hs_ball⟩
    change 0 ≤ (x₀ + s • e 0) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply, ↓reduceIte,
      mul_one, hx₀, zero_add]
    exact (mem_Ioi.mp hs).le
  have hlim_L : Tendsto (fun s : ℝ ↦ ∑ i : Fin (n + 1),
      fderivWithin ℝ (fun y ↦ ⟪F1 y, e i⟫_ℝ) (H ∩ ball x₀ r₁) (x₀ + s • e 0) (e i)) (𝓝[>] 0)
      (𝓝 (∑ i : Fin (n + 1), fderivWithin ℝ (fun y ↦ ⟪F1 y, e i⟫_ℝ) (H ∩ ball x₀ r₁) x₀ (e i))) :=
    ((hdiv_cont x₀ hx₀_S).tendsto).comp htend_x₀
  have hlim_R : Tendsto (fun s : ℝ ↦ -f (x₀ + s • e 0)) (𝓝[>] 0) (𝓝 (-f x₀)) :=
    ((((hfh.continuousOn hα).mono (inter_subset_right.trans hsub)).neg x₀ hx₀_S).tendsto).comp
      htend_x₀
  have hev_eq : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (∑ i : Fin (n + 1),
        fderivWithin ℝ (fun y ↦ ⟪F1 y, e i⟫_ℝ) (H ∩ ball x₀ r₁) (x₀ + s • e 0) (e i)) =
      -f (x₀ + s • e 0) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen_ray] with s hs hs_ball
    have hy_Ho : x₀ + s • e 0 ∈ ball x₀ r₁ ∩ Ho := by
      refine ⟨hs_ball, ?_⟩
      change 0 < (x₀ + s • e 0) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply, ↓reduceIte,
        mul_one, hx₀, zero_add]
      exact mem_Ioi.mp hs
    have hnhds : H ∩ ball x₀ r₁ ∈ 𝓝 (x₀ + s • e 0) := by
      have hopen' : IsOpen (ball x₀ r₁ ∩ Ho) :=
        isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
      exact Filter.mem_of_superset (hopen'.mem_nhds hy_Ho) fun z hz ↦
        ⟨show (0 : ℝ) ≤ z 0 from le_of_lt hz.2, hz.1⟩
    have hsum_eq : ∑ i : Fin (n + 1),
        fderivWithin ℝ (fun y ↦ ⟪F1 y, e i⟫_ℝ) (H ∩ ball x₀ r₁) (x₀ + s • e 0) (e i) =
        ∑ i : Fin (n + 1), fderiv ℝ (fun y ↦ ⟪F1 y, e i⟫_ℝ) (x₀ + s • e 0) (e i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [fderivWithin_of_mem_nhds hnhds]
    rw [hsum_eq]
    exact (hinterior _ hy_Ho).2
  have hpde_S : ∑ i : Fin (n + 1),
      fderivWithin ℝ (fun y ↦ ⟪F1 y, e i⟫_ℝ) (H ∩ ball x₀ r₁) x₀ (e i) = -f x₀ :=
    tendsto_nhds_unique (hlim_L.congr' hev_eq) hlim_R
  refine ⟨hv2_on, ?_⟩
  rw [← hpde_S]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderivWithin_inter (ball_mem_nhds x₀ hr₁)]

end HalfSpaceSchauder

end TauCeti.PDE
