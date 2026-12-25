/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import TauCeti.Analysis.Complex.Conformal.Laplacian
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Complex
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Smooth truncated fields in logarithmic sections

Construct the fields by conformal covariance and the smooth truncation identity; no boundary
differentiability is required.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter Complex Metric Topology InnerProductSpace
open scoped ContDiff Interval Laplacian Topology
open TauCeti

namespace PaperLib.EuclideanSpace.KovalevLine

private noncomputable def truncatedField (G : Set ℂ) (F : ℂ → ℂ) (θ : ℝ → ℝ)
    (z : ℂ) : ℝ := by
  classical
  exact if z ∈ G then θ (F z).re else 0

private lemma truncatedField_eventually_zero {G W : Set ℂ} {F : ℂ → ℂ}
    {θ : ℝ → ℝ} {ε : ℝ}
    (hG : IsOpen G) (hε : 0 < ε) (hθzero : ∀ t ≤ ε, θ t = 0)
    (hfront : ∀ z ∈ W ∩ frontier G,
      Tendsto (fun w ↦ (F w).re) (𝓝[G] z) (𝓝 0))
    {z : ℂ} (hz : z ∈ W) (hzG : z ∉ G) :
    truncatedField G F θ =ᶠ[𝓝 z] (fun _ ↦ 0) := by
  classical
  by_cases hzcl : z ∈ closure G
  · have hzfr : z ∈ frontier G := ⟨hzcl, by simpa [hG.interior_eq] using hzG⟩
    have hlim := hfront z ⟨hz, hzfr⟩
    have hev : ∀ᶠ w in 𝓝[G] z, (F w).re < ε := hlim.eventually (gt_mem_nhds hε)
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with w hw
    by_cases hwG : w ∈ G
    · simp [truncatedField, hwG, hθzero _ (hw hwG).le]
    · simp [truncatedField, hwG]
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzcl] with w hw
    have hwG : w ∉ G := fun h ↦ hw (subset_closure h)
    simp [truncatedField, hwG]

/-- The convex truncation is genuinely C² and has nonnegative ordinary
Laplacian on W. At every point outside G it vanishes on a neighborhood. -/
theorem truncatedField_contDiff_laplacian
    {G W : Set ℂ} {F : ℂ → ℂ} {θ : ℝ → ℝ} {ε : ℝ}
    (hG : IsOpen G) (hε : 0 < ε)
    (hF : ∀ z ∈ G, ContDiffAt ℂ 2 F z)
    (hθ : ContDiff ℝ 2 θ) (hθ'' : ∀ t, 0 ≤ deriv (deriv θ) t)
    (hθzero : ∀ t ≤ ε, θ t = 0)
    (hθB : ∀ t ≥ 0, 0 ≤ θ t ∧ θ t ≤ t ∧ t - 2 * ε ≤ θ t)
    (hFB : ∀ z ∈ G, 0 ≤ (F z).re ∧ (F z).re ≤ 1)
    (hfront : ∀ z ∈ W ∩ frontier G,
      Tendsto (fun w ↦ (F w).re) (𝓝[G] z) (𝓝 0)) :
    ∃ u : ℂ → ℝ, ContDiffOn ℝ 2 u W ∧
      (∀ z ∈ W, 0 ≤ u z ∧ u z ≤ 1) ∧
      (∀ z ∈ W, 0 ≤ Δ u z) ∧
      (∀ z ∈ W, z ∉ G → u =ᶠ[𝓝 z] (fun _ ↦ 0)) ∧
      (∀ z ∈ G, u z = θ (F z).re) := by
  classical
  let u := truncatedField G F θ
  have hzero (z : ℂ) (hz : z ∈ W) (hzG : z ∉ G) :
      u =ᶠ[𝓝 z] (fun _ ↦ 0) :=
    truncatedField_eventually_zero hG hε hθzero hfront hz hzG
  have hinside (z : ℂ) (hzG : z ∈ G) :
      u =ᶠ[𝓝 z] (fun w ↦ θ (F w).re) := by
    filter_upwards [hG.mem_nhds hzG] with w hw
    simp [u, truncatedField, hw]
  have hbase : ContDiff ℝ 2 (fun w : ℂ ↦ θ w.re) := hθ.comp Complex.reCLM.contDiff
  have hu2 (z : ℂ) (hz : z ∈ W) : ContDiffAt ℝ 2 u z := by
    by_cases hzG : z ∈ G
    · exact (hbase.contDiffAt.comp z ((hF z hzG).restrict_scalars ℝ)).congr_of_eventuallyEq
        (hinside z hzG)
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero z hz hzG)
  refine ⟨u, fun z hz ↦ (hu2 z hz).contDiffWithinAt, ?_, ?_, hzero, ?_⟩
  · intro z hz
    by_cases hzG : z ∈ G
    · have h := hθB (F z).re (hFB z hzG).1
      simpa [u, truncatedField, hzG] using And.intro h.1 (h.2.1.trans (hFB z hzG).2)
    · simp [u, truncatedField, hzG]
  · intro z hz
    by_cases hzG : z ∈ G
    · rw [(laplacian_congr_nhds (hinside z hzG)).eq_of_nhds]
      change 0 ≤ Δ ((fun w : ℂ ↦ θ w.re) ∘ F) z
      rw [laplacian_comp_eq_norm_deriv_sq_smul hbase.contDiffAt (hF z hzG),
        laplacian_comp_re, smul_eq_mul]
      exact mul_nonneg (sq_nonneg _) (hθ'' _)
    · rw [(laplacian_congr_nhds (hzero z hz hzG)).eq_of_nhds]
      simp
  · intro z hz
    simp [u, truncatedField, hz]

end PaperLib.EuclideanSpace.KovalevLine
