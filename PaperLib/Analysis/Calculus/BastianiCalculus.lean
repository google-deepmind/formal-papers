/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bastiani Differential Calculus on Locally Convex Topological Vector Spaces

Universe-polymorphic Michal–Bastiani $C^k$ ($k \in \mathbb{N}_\infty$, including $k = \top$ for
$C^\infty$) differential calculus on subsets of real topological and polynormable locally convex
vector spaces, proved under standard Lean axioms.

## Main declarations

- `BastianiDiff.HasDirectionalDerivAt`, `BastianiDiff.hasDirectionalDerivAt_def`,
  `BastianiDiff.hasDirectionalDerivAt_iff`, `BastianiDiff.hasDirectionalDerivAt_iff_tendsto`,
  `BastianiDiff.HasDirectionalDerivAt.unique`,
  `BastianiDiff.HasDirectionalDerivAt.continuousAt_of_continuousOn`,
  `BastianiDiff.HasDirectionalDerivAt.comp`.
- `BastianiDiff.ContDiffOnNat`, `BastianiDiff.ContDiffOn`, `BastianiDiff.ContDiff`,
  `BastianiDiff.contDiffOn_def`, `BastianiDiff.contDiffOn_iff`, `BastianiDiff.contDiff_def`,
  `BastianiDiff.contDiff_iff`, `BastianiDiff.ContDiffOn.continuousOn`,
  `BastianiDiff.ContDiffOn.of_le`, `BastianiDiff.ContDiffOn.mono`,
  `BastianiDiff.ContDiffOn.congr`, `BastianiDiff.ContDiff.id`, `BastianiDiff.ContDiff.const`,
  `BastianiDiff.ContDiff.clm`, `BastianiDiff.ContDiffOn.add`, `BastianiDiff.ContDiffOn.neg`,
  `BastianiDiff.ContDiffOn.sub`, `BastianiDiff.ContDiffOn.const_smul`,
  `BastianiDiff.ContDiffOn.smul`, `BastianiDiff.ContDiffOn.prodMk`, `BastianiDiff.ContDiff.fst`,
  `BastianiDiff.ContDiff.snd`, `BastianiDiff.contDiffOn_pi`, `BastianiDiff.contDiff_pi`.
- `BastianiDiff.ContDiffOn.comp`, `BastianiDiff.ContDiff.comp`,
  `BastianiDiff.ContDiffOn.subtypeVal`, `BastianiDiff.contDiffOn_subtypeVal_iff`,
  `BastianiDiff.ContDiffOn.codRestrict_submodule`,
  `BastianiDiff.contDiffOn_of_toLocalCompletion`, `BastianiDiff.contDiffOn_iff_toLocalCompletion`,
  `BastianiDiff.ContDiffOn.of_normed`, `BastianiDiff.ContDiff.of_normed`,
  `BastianiDiff.contDiff_top_coordSq_nat_pi`, `BastianiDiff.not_contDiff_one_abs`.

## References

* Philipp J. di Dio, *Linear Operators $T:\mathbb{R}[x_1,\dots,x_n]\to\mathbb{R}[x_1,\dots,x_n]$
  and $K$-Positivity Preserver: A Short Review*, arXiv:2602.00967 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set Topology Asymptotics
open scoped ContDiff

namespace BastianiDiff

/-! ### Scalar curve difference quotients and directional derivatives -/

section ScalarCurveHelpers
variable {F G : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [AddCommGroup G] [Module ℝ G]
  [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]

private theorem hasDerivAt_iff_tendsto_slope_nhdsNE {g : ℝ → F} {w : F} {t₀ : ℝ} :
    HasDerivAt g w t₀ ↔ Tendsto (fun h : ℝ ↦ h⁻¹ • (g (t₀ + h) - g t₀)) (𝓝[≠] 0) (𝓝 w) := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
  have hzero : ∀ᶠ t : ℝ in 𝓝 t₀, t - t₀ = 0 →
      g t - g t₀ - ContinuousLinearMap.toSpanSingleton ℝ w (t - t₀) = 0 :=
    Filter.Eventually.of_forall fun t ht ↦ by simp [sub_eq_zero.mp ht]
  rw [Asymptotics.isLittleOTVS_iff_tendsto_inv_smul hzero]
  have hshift : 𝓝 t₀ = Filter.map (fun h : ℝ ↦ t₀ + h) (𝓝 0) := by simp
  rw [hshift, Filter.tendsto_map'_iff]; dsimp only [Function.comp_def]
  have hprin : Tendsto (fun h : ℝ ↦ (t₀ + h - t₀)⁻¹ •
        (g (t₀ + h) - g t₀ - ContinuousLinearMap.toSpanSingleton ℝ w (t₀ + h - t₀))) (𝓝 0) (𝓝 0) ↔
      Tendsto (fun h : ℝ ↦ (t₀ + h - t₀)⁻¹ •
        (g (t₀ + h) - g t₀ - ContinuousLinearMap.toSpanSingleton ℝ w (t₀ + h - t₀)))
      (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_inf_principal_nhds_iff_of_forall_eq fun h hh ↦ by
      have hh0 : h = 0 := by simpa using hh
      simp [hh0]).symm
  rw [hprin]
  have hcongr : (fun h : ℝ ↦ (t₀ + h - t₀)⁻¹ •
        (g (t₀ + h) - g t₀ - ContinuousLinearMap.toSpanSingleton ℝ w (t₀ + h - t₀))) =ᶠ[𝓝[≠] 0]
      (fun h : ℝ ↦ h⁻¹ • (g (t₀ + h) - g t₀) - w) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh0 : h ≠ 0)
    simp [add_sub_cancel_left, smul_sub, inv_smul_smul₀ hh0]
  rw [tendsto_congr' hcongr]; exact ⟨fun h ↦ by simpa using h.add (tendsto_const_nhds (x := w)),
    fun h ↦ by simpa [sub_eq_add_neg] using h.sub (tendsto_const_nhds (x := w))⟩

private theorem hasDerivAt_zero_iff_tendsto {g : ℝ → F} {w : F} :
    HasDerivAt g w 0 ↔ Tendsto (fun h : ℝ ↦ h⁻¹ • (g h - g 0)) (𝓝[≠] 0) (𝓝 w) := by
  simpa using hasDerivAt_iff_tendsto_slope_nhdsNE (g := g) (w := w) (t₀ := 0)

private theorem continuousAt_zero_of_hasDerivAt_zero {g : ℝ → F} {w : F}
    (hg : HasDerivAt g w 0) : ContinuousAt g 0 := by
  rw [ContinuousAt]; suffices Tendsto (fun h : ℝ ↦ g h - g 0) (𝓝 0) (𝓝 0) by
    simpa using this.add (tendsto_const_nhds (x := g 0))
  rw [← tendsto_inf_principal_nhds_iff_of_forall_eq (s := ({0} : Set ℝ)ᶜ) fun h hh ↦ by
    have hh0 : h = 0 := by simpa using hh
    simp [hh0]]
  have h1 : Tendsto (fun h : ℝ ↦ h • (h⁻¹ • (g h - g 0))) (𝓝[≠] 0) (𝓝 ((0 : ℝ) • w)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).smul (hasDerivAt_zero_iff_tendsto.mp hg)
  rw [zero_smul] at h1; refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh using smul_inv_smul₀ hh (g h - g 0)

private theorem clm_comp_hasDerivAt (L : F →L[ℝ] G) {g : ℝ → F} {w : F} {t₀ : ℝ}
    (hg : HasDerivAt g w t₀) : HasDerivAt (fun t ↦ L (g t)) (L w) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_nhdsNE] at hg ⊢
  exact ((L.continuous.tendsto w).comp hg).congr fun h ↦ by simp [map_sub]
end ScalarCurveHelpers

section DirectionalDerivDefs
variable {E₀ E F : Type*} [AddCommGroup E₀] [Module ℝ E₀] [TopologicalSpace E₀]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
/-- `BastianiDiff.HasDirectionalDerivAt f df x` means that `df : E →L[ℝ] F` gives the two-sided
directional derivative of `f` at `x` along every direction `v : E`. -/
def HasDirectionalDerivAt (f : E → F) (df : E →L[ℝ] F) (x : E) : Prop :=
  ∀ v : E, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (df v) 0

/-- Definitional characterization of `BastianiDiff.HasDirectionalDerivAt`. -/
theorem hasDirectionalDerivAt_def (f : E → F) (df : E →L[ℝ] F) (x : E) :
    HasDirectionalDerivAt f df x = ∀ v : E, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (df v) 0 :=
  propext Iff.rfl

/-- Equivalence characterization of `BastianiDiff.HasDirectionalDerivAt`. -/
@[simp, grind =] theorem hasDirectionalDerivAt_iff {f : E → F} {df : E →L[ℝ] F} {x : E} :
    HasDirectionalDerivAt f df x ↔ ∀ v : E, HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (df v) 0 :=
  Iff.rfl

/-- Evaluating `HasDirectionalDerivAt f df x` in direction `v` yields `HasDerivAt` at `0`. -/
theorem HasDirectionalDerivAt.hasDerivAt {f : E → F} {df : E →L[ℝ] F} {x : E}
    (hf : HasDirectionalDerivAt f df x) (v : E) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (df v) 0 := hf v

/-- Precomposition of `HasDirectionalDerivAt` with a continuous linear map `A : E₀ →L[ℝ] E`. -/
theorem HasDirectionalDerivAt.comp_clm (A : E₀ →L[ℝ] E) {f : E → F} {df : E →L[ℝ] F} {x : E₀}
    (hf : HasDirectionalDerivAt f df (A x)) :
    HasDirectionalDerivAt (fun y ↦ f (A y)) (df.comp A) x := fun v ↦ by
  simpa [map_add, map_smul] using hf (A v)
end DirectionalDerivDefs

section DirectionalDerivAlgebra
variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
/-- Characterization of `HasDirectionalDerivAt` via punctured difference quotients in `F`. -/
theorem hasDirectionalDerivAt_iff_tendsto {f : E → F} {df : E →L[ℝ] F} {x : E} :
    HasDirectionalDerivAt f df x ↔
      ∀ v : E, Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x)) (𝓝[≠] 0) (𝓝 (df v)) := by
  simp only [hasDirectionalDerivAt_iff, hasDerivAt_zero_iff_tendsto, zero_smul, add_zero]

/-- Uniqueness of the directional derivative operator `df` when `F` is Hausdorff. -/
theorem HasDirectionalDerivAt.unique [T2Space F] {f : E → F} {df₁ df₂ : E →L[ℝ] F} {x : E}
    (h₁ : HasDirectionalDerivAt f df₁ x) (h₂ : HasDirectionalDerivAt f df₂ x) : df₁ = df₂ := by
  ext v; exact tendsto_nhds_unique (hasDirectionalDerivAt_iff_tendsto.mp h₁ v)
    (hasDirectionalDerivAt_iff_tendsto.mp h₂ v)

/-- Local congruence of `HasDirectionalDerivAt` for functions agreeing near `x`. -/
theorem HasDirectionalDerivAt.congr_of_eventuallyEq [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] {f f₁ : E → F} {df : E →L[ℝ] F} {x : E}
    (hf : HasDirectionalDerivAt f df x) (hfg : f₁ =ᶠ[𝓝 x] f) : HasDirectionalDerivAt f₁ df x := by
  rw [hasDirectionalDerivAt_iff_tendsto] at hf ⊢; intro v
  have hline : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, f₁ (x + t • v) = f (x + t • v) :=
    (hline.tendsto' 0 x (by simp)).eventually hfg |>.filter_mono nhdsWithin_le_nhds
  refine (hf v).congr' ?_; filter_upwards [hev] with t ht using by rw [ht, hfg.eq_of_nhds]

/-- A constant map has zero directional derivative everywhere. -/
theorem HasDirectionalDerivAt.const (c : F) (x : E) :
    HasDirectionalDerivAt (fun _ : E ↦ c) (0 : E →L[ℝ] F) x := by
  rw [hasDirectionalDerivAt_iff_tendsto]; intro v; simpa using tendsto_const_nhds (x := (0 : F))

/-- Every continuous linear map `L : E →L[ℝ] F` has `L` as its directional derivative at `x`. -/
theorem HasDirectionalDerivAt.clm (L : E →L[ℝ] F) (x : E) : HasDirectionalDerivAt L L x := by
  rw [hasDirectionalDerivAt_iff_tendsto]; intro v
  refine (tendsto_const_nhds (x := L v)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
  rw [map_add, add_sub_cancel_left, L.map_smul, inv_smul_smul₀ ht0]

/-- The identity map on `E` has `ContinuousLinearMap.id ℝ E` as directional derivative at `x`. -/
theorem HasDirectionalDerivAt.id [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (x : E) :
    HasDirectionalDerivAt (id : E → E) (ContinuousLinearMap.id ℝ E) x := .clm (.id ℝ E) x

/-- Postcomposition of `HasDirectionalDerivAt` with a continuous linear map `L : F →L[ℝ] G`. -/
theorem HasDirectionalDerivAt.clm_comp (L : F →L[ℝ] G) {f : E → F} {df : E →L[ℝ] F} {x : E}
    (hf : HasDirectionalDerivAt f df x) : HasDirectionalDerivAt (fun y ↦ L (f y)) (L.comp df) x :=
  fun v ↦ clm_comp_hasDerivAt L (hf v)

/-- Sum rule for `HasDirectionalDerivAt`. -/
theorem HasDirectionalDerivAt.add {f g : E → F} {df dg : E →L[ℝ] F} {x : E}
    (hf : HasDirectionalDerivAt f df x) (hg : HasDirectionalDerivAt g dg x) :
    HasDirectionalDerivAt (fun y ↦ f y + g y) (df + dg) x := by
  rw [hasDirectionalDerivAt_iff_tendsto] at hf hg ⊢
  exact fun v ↦ ((hf v).add (hg v)).congr fun t ↦ by rw [← smul_add, sub_add_sub_comm]

/-- Negation rule for `HasDirectionalDerivAt`. -/
theorem HasDirectionalDerivAt.neg {f : E → F} {df : E →L[ℝ] F} {x : E}
    (hf : HasDirectionalDerivAt f df x) : HasDirectionalDerivAt (fun y ↦ -f y) (-df) x := by
  rw [hasDirectionalDerivAt_iff_tendsto] at hf ⊢
  exact fun v ↦ (hf v).neg.congr fun t ↦ by
    rw [← smul_neg, neg_sub, sub_neg_eq_add, neg_add_eq_sub]

/-- Subtraction rule for `HasDirectionalDerivAt`. -/
theorem HasDirectionalDerivAt.sub {f g : E → F} {df dg : E →L[ℝ] F} {x : E}
    (hf : HasDirectionalDerivAt f df x) (hg : HasDirectionalDerivAt g dg x) :
    HasDirectionalDerivAt (fun y ↦ f y - g y) (df - dg) x := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Constant scalar multiplication rule for `HasDirectionalDerivAt`. -/
theorem HasDirectionalDerivAt.const_smul (r : ℝ) {f : E → F} {df : E →L[ℝ] F} {x : E}
    (hf : HasDirectionalDerivAt f df x) : HasDirectionalDerivAt (fun y ↦ r • f y) (r • df) x := by
  rw [hasDirectionalDerivAt_iff_tendsto] at hf ⊢
  exact fun v ↦ ((hf v).const_smul r).congr fun t ↦ by rw [← smul_sub, smul_comm]

/-- Leibniz product rule for scalar multiplication of `g : E → F` by `c : E → ℝ`. -/
theorem HasDirectionalDerivAt.smul {c : E → ℝ} {dc : E →L[ℝ] ℝ} {g : E → F} {dg : E →L[ℝ] F}
    {x : E} (hc : HasDirectionalDerivAt c dc x) (hg : HasDirectionalDerivAt g dg x) :
    HasDirectionalDerivAt (fun y ↦ c y • g y) (dc.smulRight (g x) + c x • dg) x := by
  rw [hasDirectionalDerivAt_iff_tendsto]; intro v
  have hgv_cont : Tendsto (fun t : ℝ ↦ g (x + t • v)) (𝓝[≠] 0) (𝓝 (g x)) := by
    simpa using (continuousAt_zero_of_hasDerivAt_zero (hg v)).tendsto.mono_left nhdsWithin_le_nhds
  have hcv : Tendsto (fun t : ℝ ↦ t⁻¹ * (c (x + t • v) - c x)) (𝓝[≠] 0) (𝓝 (dc v)) := by
    simpa [smul_eq_mul] using hasDirectionalDerivAt_iff_tendsto.mp hc v
  have hgv := hasDirectionalDerivAt_iff_tendsto.mp hg v
  refine ((hcv.smul hgv_cont).add (hgv.const_smul (c x))).congr fun t ↦ ?_
  rw [mul_smul, smul_comm (c x) t⁻¹, ← smul_add, sub_smul, smul_sub, sub_add_sub_cancel]

/-- Binary product rule for `HasDirectionalDerivAt`. -/
theorem HasDirectionalDerivAt.prodMk {f : E → F} {df : E →L[ℝ] F} {g : E → G} {dg : E →L[ℝ] G}
    {x : E} (hf : HasDirectionalDerivAt f df x) (hg : HasDirectionalDerivAt g dg x) :
    HasDirectionalDerivAt (fun y ↦ (f y, g y)) (df.prod dg) x := by
  rw [hasDirectionalDerivAt_iff_tendsto] at hf hg ⊢
  exact fun v ↦ (hf v).prodMk_nhds (hg v)

/-- On real normed spaces, Fréchet `HasFDerivAt f df x` implies `HasDirectionalDerivAt f df x`. -/
theorem HasDirectionalDerivAt.of_hasFDerivAt {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : E' → F'} {df : E' →L[ℝ] F'} {x : E'} (hf : _root_.HasFDerivAt f df x) :
    HasDirectionalDerivAt f df x := fun v ↦ by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    rw [hasDerivAt_zero_iff_tendsto]; refine (tendsto_const_nhds (x := v)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [zero_smul, add_zero, add_sub_cancel_left, inv_smul_smul₀ hh]
  have hf0 : _root_.HasFDerivAt f df (x + (0 : ℝ) • v) := by simpa using hf
  have hcomp := hf0.comp_hasDerivAt 0 hline; dsimp only [Function.comp_def] at hcomp; exact hcomp
end DirectionalDerivAlgebra

/-! ### Continuity from joint derivative continuity and $C^1$ chain rule -/

section ContinuityAndChainRuleC1
private theorem eventually_segment_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {x : E} {U : Set E}
    (hU : U ∈ 𝓝 x) : ∃ W ∈ 𝓝 (0 : E), ∀ h ∈ W, ∀ θ ∈ Icc (0 : ℝ) 1, x + θ • h ∈ U := by
  obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.mp hU
  let ψ : ℝ × E → E := fun p ↦ x + p.1 • p.2
  have hψ : Continuous ψ := by fun_prop
  have hsub : Icc (0 : ℝ) 1 ×ˢ ({0} : Set E) ⊆ ψ ⁻¹' U₀ := by
    rintro ⟨θ, h⟩ ⟨_, hh⟩; have hh0 : h = 0 := hh; simpa [ψ, hh0] using hxU₀
  obtain ⟨u, v, _, hv_open, hu_sub, hv0, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (hU₀_open.preimage hψ) hsub
  refine ⟨v, hv_open.mem_nhds (hv0 (mem_singleton 0)), fun h hh θ hθ ↦ ?_⟩
  have hmem : (θ, h) ∈ ψ ⁻¹' U₀ := huv ⟨hu_sub hθ, hh⟩; exact hU₀_sub hmem

private theorem hasDerivAt_affine_segment {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {f : E → F} {df : E → E →L[ℝ] F} {x v : E}
    {θ : ℝ} (hdf : HasDirectionalDerivAt f (df (x + θ • v)) (x + θ • v)) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (df (x + θ • v) v) θ := by
  rw [hasDerivAt_iff_tendsto_slope_nhdsNE]
  exact (hasDirectionalDerivAt_iff_tendsto.mp hdf v).congr fun h ↦ by rw [add_smul, ← add_assoc]

/-- If `f : E → F` into a polynormable space `F` has directional derivatives `df y` on `s ∈ 𝓝 x`
and `(y, v) ↦ df y v` is continuous on `s ×ˢ Set.univ`, then `f` is continuous at `x`. -/
theorem HasDirectionalDerivAt.continuousAt_of_continuousOn {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [PolynormableSpace ℝ F] {f : E → F} {df : E → E →L[ℝ] F} {s : Set E} {x : E}
    (hs : s ∈ 𝓝 x) (hdf : ∀ y ∈ s, HasDirectionalDerivAt f (df y) y)
    (hcont : ContinuousOn (fun p : E × E ↦ df p.1 p.2) (s ×ˢ Set.univ)) : ContinuousAt f x := by
  have := PolynormableSpace.isTopologicalAddGroup ℝ F; rw [ContinuousAt]
  suffices Tendsto (fun h : E ↦ f (x + h) - f x) (𝓝 0) (𝓝 0) by
    have hshift : 𝓝 x = Filter.map (fun h : E ↦ x + h) (𝓝 0) := by simp
    rw [hshift, Filter.tendsto_map'_iff]; dsimp only [Function.comp_def]
    simpa using this.add (tendsto_const_nhds (x := f x))
  rw [(PolynormableSpace.hasBasis_zero_ball ℝ F).tendsto_right_iff]; intro q hq
  let π : F →L[ℝ] q.LocalCompletion := ⟨q.toLocalCompletion, q.continuous_toLocalCompletion hq⟩
  have hcont_at : ContinuousAt (fun p : E × E ↦ q (df p.1 p.2)) (x, 0) :=
    hq.continuousAt.comp (hcont.continuousAt (prod_mem_nhds hs univ_mem))
  have hball_pre : (fun p : E × E ↦ q (df p.1 p.2)) ⁻¹' Iio (1 / 2) ∈ 𝓝 (x, (0 : E)) :=
    hcont_at.preimage_mem_nhds (by simp [Iio_mem_nhds])
  obtain ⟨U₁, hU₁, V₁, hV₁, hUV₁⟩ := mem_nhds_prod_iff.mp hball_pre
  obtain ⟨W, hW, hW_seg⟩ := eventually_segment_mem (Filter.inter_mem hs hU₁)
  filter_upwards [Filter.inter_mem hW hV₁] with h ⟨hhW, hhV⟩
  rw [Seminorm.mem_ball_zero, ← q.norm_toLocalCompletion]
  let γ : ℝ → q.LocalCompletion := fun θ ↦ π (f (x + θ • h))
  let γ' : ℝ → q.LocalCompletion := fun θ ↦ π (df (x + θ • h) h)
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt γ (γ' θ) θ := fun θ hθ ↦ by
    rw [uIcc_of_le zero_le_one] at hθ
    exact clm_comp_hasDerivAt π (hasDerivAt_affine_segment (hdf _ (hW_seg h hhW θ hθ).1))
  have hγ'_cont : ContinuousOn γ' (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hmap : ContinuousOn (fun θ : ℝ ↦ (x + θ • h, h)) (Icc 0 1) := by fun_prop
    exact π.continuous.comp_continuousOn
      (hcont.comp hmap fun θ hθ ↦ ⟨(hW_seg h hhW θ hθ).1, trivial⟩)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hγ'_cont.intervalIntegrable
  have hdiff : q.toLocalCompletion (f (x + h) - f x) = ∫ θ in (0 : ℝ)..1, γ' θ := by
    simpa [γ, π, map_sub] using hftc.symm
  rw [hdiff]
  have hbound : ‖∫ θ in (0 : ℝ)..1, γ' θ‖ ≤ (1 / 2 : ℝ) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
    rw [uIoc_of_le zero_le_one] at hθ
    have hmem : (x + θ • h, h) ∈ (fun p : E × E ↦ q (df p.1 p.2)) ⁻¹' Iio (1 / 2) :=
      hUV₁ ⟨(hW_seg h hhW θ ⟨hθ.1.le, hθ.2⟩).2, hhV⟩
    have hlt : q (df (x + θ • h) h) < 1 / 2 := mem_Iio.mp (mem_preimage.mp hmem)
    simpa only [γ', π, ContinuousLinearMap.coe_mk', q.norm_toLocalCompletion] using hlt.le
  linarith [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0)]

/-- First-order Bastiani chain rule into a polynormable target space `G`. -/
theorem HasDirectionalDerivAt.comp {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [PolynormableSpace ℝ G]
    {f : E → F} {df : E →L[ℝ] F} {g : F → G} {dg : F → F →L[ℝ] G} {t : Set F} {x : E}
    (ht : t ∈ 𝓝 (f x)) (hf : HasDirectionalDerivAt f df x)
    (hg : ∀ y ∈ t, HasDirectionalDerivAt g (dg y) y)
    (hdg_cont : ContinuousOn (fun q : F × F ↦ dg q.1 q.2) (t ×ˢ Set.univ)) :
    HasDirectionalDerivAt (g ∘ f) ((dg (f x)).comp df) x := by
  have := PolynormableSpace.isTopologicalAddGroup ℝ G
  rw [hasDirectionalDerivAt_iff_tendsto]; intro v
  let y₀ : F := f x; let Δy : ℝ → F := fun τ ↦ f (x + τ • v) - y₀
  have hΔy_zero : Tendsto Δy (𝓝[≠] 0) (𝓝 0) := by
    have h0 := continuousAt_zero_of_hasDerivAt_zero (hf v)
    have hlim : Tendsto (fun τ : ℝ ↦ f (x + τ • v) - f (x + (0 : ℝ) • v)) (𝓝 0) (𝓝 0) := by
      simpa [sub_self] using h0.tendsto.sub (tendsto_const_nhds (x := f (x + (0 : ℝ) • v)))
    simpa [Δy, y₀] using hlim.mono_left nhdsWithin_le_nhds
  have hΔy_slope : Tendsto (fun τ : ℝ ↦ τ⁻¹ • Δy τ) (𝓝[≠] 0) (𝓝 (df v)) :=
    hasDirectionalDerivAt_iff_tendsto.mp hf v
  suffices Tendsto (fun τ : ℝ ↦ τ⁻¹ • (g (f (x + τ • v)) - g y₀) - dg y₀ (df v))
      (𝓝[≠] 0) (𝓝 0) by
    simpa [Function.comp_def, y₀] using this.add (tendsto_const_nhds (x := dg y₀ (df v)))
  rw [(PolynormableSpace.hasBasis_zero_ball ℝ G).tendsto_right_iff]; intro q hq
  let π : G →L[ℝ] q.LocalCompletion := ⟨q.toLocalCompletion, q.continuous_toLocalCompletion hq⟩
  have hcont_at : ContinuousAt (fun p : F × F ↦ q (dg p.1 p.2 - dg y₀ (df v))) (y₀, df v) :=
    hq.continuousAt.comp
      ((hdg_cont.continuousAt (prod_mem_nhds ht univ_mem)).sub continuousAt_const)
  have hball_pre :
      (fun p : F × F ↦ q (dg p.1 p.2 - dg y₀ (df v))) ⁻¹' Iio (1 / 2) ∈ 𝓝 (y₀, df v) :=
    hcont_at.preimage_mem_nhds (by simp [Iio_mem_nhds])
  obtain ⟨U₁, hU₁, V₁, hV₁, hUV₁⟩ := mem_nhds_prod_iff.mp hball_pre
  obtain ⟨W, hW, hW_seg⟩ := eventually_segment_mem (Filter.inter_mem ht hU₁)
  filter_upwards [hΔy_zero.eventually hW, hΔy_slope.eventually hV₁] with τ hΔW hslopeV
  rw [Seminorm.mem_ball_zero, ← q.norm_toLocalCompletion]
  let γ : ℝ → q.LocalCompletion := fun θ ↦ π (g (y₀ + θ • Δy τ))
  let γ' : ℝ → q.LocalCompletion := fun θ ↦ π (dg (y₀ + θ • Δy τ) (Δy τ))
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt γ (γ' θ) θ := fun θ hθ ↦ by
    rw [uIcc_of_le zero_le_one] at hθ
    exact clm_comp_hasDerivAt π (hasDerivAt_affine_segment (hg _ (hW_seg (Δy τ) hΔW θ hθ).1))
  have hγ'_cont : ContinuousOn γ' (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hmap : ContinuousOn (fun θ : ℝ ↦ (y₀ + θ • Δy τ, Δy τ)) (Icc 0 1) := by fun_prop
    exact π.continuous.comp_continuousOn
      (hdg_cont.comp hmap fun θ hθ ↦ ⟨(hW_seg (Δy τ) hΔW θ hθ).1, trivial⟩)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hγ'_cont.intervalIntegrable
  let ψ : ℝ → q.LocalCompletion :=
    fun θ ↦ π (dg (y₀ + θ • Δy τ) (τ⁻¹ • Δy τ) - dg y₀ (df v))
  have h_int_eq : q.toLocalCompletion (τ⁻¹ • (g (f (x + τ • v)) - g y₀) - dg y₀ (df v)) =
      ∫ θ in (0 : ℝ)..1, ψ θ := by
    have hψ_congr : (∫ θ in (0 : ℝ)..1, ψ θ) =
        ∫ θ in (0 : ℝ)..1, ((τ⁻¹ • γ') θ - π (dg y₀ (df v))) :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        simp only [ψ, γ', Pi.smul_apply, map_sub, map_smul]
    rw [hψ_congr, intervalIntegral.integral_sub (hγ'_cont.const_smul τ⁻¹).intervalIntegrable
      intervalIntegrable_const]
    have hy1 : y₀ + Δy τ = f (x + τ • v) := add_sub_cancel y₀ (f (x + τ • v))
    simp only [Pi.smul_apply, intervalIntegral.integral_smul, hftc,
      intervalIntegral.integral_const, γ, π, ContinuousLinearMap.coe_mk', zero_smul, add_zero,
      sub_zero, one_smul, hy1, map_sub, map_smul]
  rw [h_int_eq]
  have hbound : ‖∫ θ in (0 : ℝ)..1, ψ θ‖ ≤ (1 / 2 : ℝ) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
    rw [uIoc_of_le zero_le_one] at hθ
    have hmem : (y₀ + θ • Δy τ, τ⁻¹ • Δy τ) ∈
        (fun p : F × F ↦ q (dg p.1 p.2 - dg y₀ (df v))) ⁻¹' Iio (1 / 2) :=
      hUV₁ ⟨(hW_seg (Δy τ) hΔW θ ⟨hθ.1.le, hθ.2⟩).2, hslopeV⟩
    have hlt : q (dg (y₀ + θ • Δy τ) (τ⁻¹ • Δy τ) - dg y₀ (df v)) < 1 / 2 :=
      mem_Iio.mp (mem_preimage.mp hmem)
    simpa only [ψ, π, ContinuousLinearMap.coe_mk', q.norm_toLocalCompletion] using hlt.le
  linarith [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0)]
end ContinuityAndChainRuleC1

/-! ### Higher-order Bastiani smoothness (`ContDiffOnNat`, `ContDiffOn`, `ContDiff`) -/

section ContDiffDefs
universe u v
/-- Finite-order Michal–Bastiani smoothness of order `m : ℕ` on a subset `s : Set E`. -/
def ContDiffOnNat {F : Type v} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousSMul ℝ F] :
    ℕ → ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E],
      (E → F) → Set E → Prop
  | 0, _, _, _, _, f, s => ContinuousOn f s
  | m + 1, E, _, _, _, f, s => ContinuousOn f s ∧ ∃ df : E → E →L[ℝ] F,
      (∀ x ∈ s, HasDirectionalDerivAt f (df x) x) ∧
        ContDiffOnNat m (fun p : E × E ↦ df p.1 p.2) (s ×ˢ Set.univ)

variable {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]

/-- Definitional characterization of `ContDiffOnNat 0`. -/
theorem contDiffOnNat_zero_def (f : E → F) (s : Set E) :
    ContDiffOnNat 0 f s = ContinuousOn f s := propext Iff.rfl

/-- Equivalence characterization of `ContDiffOnNat 0`. -/
@[simp, grind =] theorem contDiffOnNat_zero {f : E → F} {s : Set E} :
    ContDiffOnNat 0 f s ↔ ContinuousOn f s := Iff.rfl

/-- Definitional characterization of `ContDiffOnNat (m + 1)`. -/
theorem contDiffOnNat_succ_def (m : ℕ) (f : E → F) (s : Set E) :
    ContDiffOnNat (m + 1) f s = (ContinuousOn f s ∧ ∃ df : E → E →L[ℝ] F,
      (∀ x ∈ s, HasDirectionalDerivAt f (df x) x) ∧
        ContDiffOnNat m (fun p : E × E ↦ df p.1 p.2) (s ×ˢ Set.univ)) := propext Iff.rfl

/-- Equivalence characterization of `ContDiffOnNat (m + 1)`. -/
@[simp, grind =] theorem contDiffOnNat_succ {m : ℕ} {f : E → F} {s : Set E} :
    ContDiffOnNat (m + 1) f s ↔ ContinuousOn f s ∧ ∃ df : E → E →L[ℝ] F,
      (∀ x ∈ s, HasDirectionalDerivAt f (df x) x) ∧
        ContDiffOnNat m (fun p : E × E ↦ df p.1 p.2) (s ×ˢ Set.univ) := Iff.rfl

/-- Michal–Bastiani smoothness of order `n : ℕ∞` (including `n = ⊤` for $C^\infty$) on `s`. -/
def ContDiffOn (n : ℕ∞) (f : E → F) (s : Set E) : Prop :=
  ∀ m : ℕ, (m : ℕ∞) ≤ n → ContDiffOnNat m f s

/-- Definitional characterization of `BastianiDiff.ContDiffOn`. -/
theorem contDiffOn_def (n : ℕ∞) (f : E → F) (s : Set E) :
    ContDiffOn n f s = ∀ m : ℕ, (m : ℕ∞) ≤ n → ContDiffOnNat m f s := propext Iff.rfl

/-- Equivalence characterization of `BastianiDiff.ContDiffOn`. -/
@[simp, grind =] theorem contDiffOn_iff {n : ℕ∞} {f : E → F} {s : Set E} :
    ContDiffOn n f s ↔ ∀ m : ℕ, (m : ℕ∞) ≤ n → ContDiffOnNat m f s := Iff.rfl

/-- Global Michal–Bastiani smoothness of order `n : ℕ∞` on all of `E`. -/
def ContDiff (n : ℕ∞) (f : E → F) : Prop := ContDiffOn n f Set.univ

/-- Definitional characterization of `BastianiDiff.ContDiff`. -/
theorem contDiff_def (n : ℕ∞) (f : E → F) : ContDiff n f = ContDiffOn n f Set.univ :=
  propext Iff.rfl

/-- Equivalence between `BastianiDiff.ContDiff n f` and `ContDiffOn n f Set.univ`. -/
theorem contDiff_iff_contDiffOn_univ {n : ℕ∞} {f : E → F} :
    ContDiff n f ↔ ContDiffOn n f Set.univ := Iff.rfl

/-- Unfolded equivalence characterization of `BastianiDiff.ContDiff`. -/
@[simp, grind =] theorem contDiff_iff {n : ℕ∞} {f : E → F} :
    ContDiff n f ↔ ∀ m : ℕ, (m : ℕ∞) ≤ n → ContDiffOnNat m f Set.univ := Iff.rfl
end ContDiffDefs

/-! ### Structural, linear, algebraic, and product properties -/

section ContDiffHelpersBasic
universe u₀ u v
variable {F : Type v} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]

private theorem contDiffOnNat_continuousOn {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {m : ℕ} {f : E → F} {s : Set E} (hf : ContDiffOnNat m f s) :
    ContinuousOn f s := by cases m with | zero => exact hf | succ _ => exact hf.1

private theorem contDiffOnNat_of_succ {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {f : E → F} {s : Set E},
      ContDiffOnNat (m + 1) f s → ContDiffOnNat m f s := by
  induction m with
  | zero => intro _ _ _ _ _ _ hf; exact hf.1
  | succ _ ih => intro _ _ _ _ _ _ ⟨hc, df, hdf, hs⟩; exact ⟨hc, df, hdf, ih hs⟩

private theorem contDiffOnNat_of_le {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {m k : ℕ} {f : E → F} {s : Set E}
    (hf : ContDiffOnNat k f s) (hmk : m ≤ k) : ContDiffOnNat m f s := by
  induction hmk with | refl => exact hf | step _ ih => exact ih (contDiffOnNat_of_succ hf)

private theorem contDiffOnNat_mono {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {f : E → F} {s t : Set E},
      ContDiffOnNat m f s → t ⊆ s → ContDiffOnNat m f t := by
  induction m with
  | zero => intro _ _ _ _ _ _ _ hf hts; exact ContinuousOn.mono hf hts
  | succ _ ih => intro _ _ _ _ _ _ _ ⟨hc, df, hdf, hs⟩ hts; exact ⟨hc.mono hts, df,
      fun x hx ↦ hdf x (hts hx), ih hs (prod_mono hts Subset.rfl)⟩

private theorem contDiffOnNat_comp_clm {m : ℕ} :
    ∀ {E₀ : Type u₀} [AddCommGroup E₀] [Module ℝ E₀] [TopologicalSpace E₀]
      {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (A : E₀ →L[ℝ] E)
      {f : E → F} {s₀ : Set E₀} {s : Set E},
      ContDiffOnNat m f s → MapsTo A s₀ s → ContDiffOnNat m (fun x ↦ f (A x)) s₀ := by
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ A _ _ _ hf hm; exact hf.comp A.continuous.continuousOn hm
  | succ _ ih => intro _ _ _ _ _ _ _ _ A _ _ _ ⟨hc, df, hdf, hs⟩ hm; exact
      ⟨hc.comp A.continuous.continuousOn hm, fun x ↦ (df (A x)).comp A,
        fun x hx ↦ (hdf (A x) (hm hx)).comp_clm A,
        ih (A.prodMap A) hs fun p hp ↦ ⟨hm hp.1, trivial⟩⟩
end ContDiffHelpersBasic
section ContDiffHelpersAddGroup
universe u v w
variable {F : Type v} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
private theorem contDiffOnNat_congr {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {m : ℕ} {f f₁ : E → F}
    {s : Set E} (hs : IsOpen s) (hf : ContDiffOnNat m f s) (hfg : ∀ x ∈ s, f₁ x = f x) :
    ContDiffOnNat m f₁ s := by
  cases m with
  | zero => exact ContinuousOn.congr hf hfg
  | succ _ =>
    obtain ⟨hc, df, hdf, hsmooth⟩ := hf
    refine ⟨hc.congr hfg, df, fun x hx ↦ (hdf x hx).congr_of_eventuallyEq ?_, hsmooth⟩
    filter_upwards [hs.mem_nhds hx] with y hy using hfg y hy

private theorem contDiffOnNat_const (m : ℕ) (c : F) :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (s : Set E),
      ContDiffOnNat m (fun _ : E ↦ c) s := by
  induction m generalizing c with
  | zero => intro _ _ _ _ _; exact continuousOn_const
  | succ _ ih => intro E _ _ _ s; exact
      ⟨continuousOn_const, fun _ ↦ 0, fun x _ ↦ .const c x, ih (0 : F) (s ×ˢ Set.univ)⟩

private theorem contDiffOnNat_clm (m : ℕ) :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (L : E →L[ℝ] F)
      (s : Set E), ContDiffOnNat m L s := by
  induction m with
  | zero => intro _ _ _ _ L _; exact L.continuous.continuousOn
  | succ _ ih => intro E _ _ _ L s; exact ⟨L.continuous.continuousOn, fun _ ↦ L,
      fun x _ ↦ .clm L x, ih (L.comp (ContinuousLinearMap.snd ℝ E E)) (s ×ˢ Set.univ)⟩

private theorem contDiffOnNat_clm_comp {G : Type w} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] (L : F →L[ℝ] G) {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {f : E → F} {s : Set E},
      ContDiffOnNat m f s → ContDiffOnNat m (fun x ↦ L (f x)) s := by
  induction m with
  | zero => intro _ _ _ _ _ _ hf; exact L.continuous.comp_continuousOn hf
  | succ _ ih => intro _ _ _ _ _ _ ⟨hc, df, hdf, hs⟩; exact
      ⟨L.continuous.comp_continuousOn hc, fun x ↦ L.comp (df x),
        fun x hx ↦ (hdf x hx).clm_comp L, ih hs⟩

private theorem contDiffOnNat_add {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {f g : E → F} {s : Set E},
      ContDiffOnNat m f s → ContDiffOnNat m g s → ContDiffOnNat m (fun x ↦ f x + g x) s := by
  induction m with
  | zero => intro _ _ _ _ _ _ _ hf hg; exact ContinuousOn.add hf hg
  | succ _ ih => intro _ _ _ _ _ _ _ ⟨hfc, df, hdf, hfs⟩ ⟨hgc, dg, hdg, hgs⟩; exact
      ⟨hfc.add hgc, fun x ↦ df x + dg x, fun x hx ↦ (hdf x hx).add (hdg x hx), ih hfs hgs⟩

private theorem contDiffOnNat_neg {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {f : E → F} {s : Set E},
      ContDiffOnNat m f s → ContDiffOnNat m (fun x ↦ -f x) s := by
  induction m with
  | zero => intro _ _ _ _ _ _ hf; exact ContinuousOn.neg hf
  | succ _ ih => intro _ _ _ _ _ _ ⟨hfc, df, hdf, hfs⟩; exact
      ⟨hfc.neg, fun x ↦ -df x, fun x hx ↦ (hdf x hx).neg, ih hfs⟩

private theorem contDiffOnNat_smul {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      {c : E → ℝ} {g : E → F} {s : Set E},
      ContDiffOnNat m c s → ContDiffOnNat m g s → ContDiffOnNat m (fun x ↦ c x • g x) s := by
  induction m with
  | zero => intro _ _ _ _ _ _ _ hc hg; exact ContinuousOn.smul hc hg
  | succ m ih =>
    intro E _ _ _ c g s hc hg
    have hc_m := contDiffOnNat_of_succ hc; have hg_m := contDiffOnNat_of_succ hg
    obtain ⟨hcc, dc, hdc, hcs⟩ := hc; obtain ⟨hgc, dg, hdg, hgs⟩ := hg
    refine ⟨hcc.smul hgc, fun x ↦ (dc x).smulRight (g x) + c x • dg x,
      fun x hx ↦ (hdc x hx).smul (hdg x hx), ?_⟩
    have hg_fst : ContDiffOnNat m (fun p : E × E ↦ g p.1) (s ×ˢ Set.univ) :=
      contDiffOnNat_comp_clm (ContinuousLinearMap.fst ℝ E E) hg_m fun (p : E × E) hp ↦ hp.1
    have hc_fst : ContDiffOnNat m (fun p : E × E ↦ c p.1) (s ×ˢ Set.univ) :=
      contDiffOnNat_comp_clm (ContinuousLinearMap.fst ℝ E E) hc_m fun (p : E × E) hp ↦ hp.1
    exact contDiffOnNat_add (ih hcs hg_fst) (ih hc_fst hgs)

private theorem contDiffOnNat_prodMk {G : Type w} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      {f : E → F} {g : E → G} {s : Set E},
      ContDiffOnNat m f s → ContDiffOnNat m g s → ContDiffOnNat m (fun x ↦ (f x, g x)) s := by
  induction m with
  | zero => intro _ _ _ _ _ _ _ hf hg; exact ContinuousOn.prodMk hf hg
  | succ _ ih => intro _ _ _ _ _ _ _ ⟨hfc, df, hdf, hfs⟩ ⟨hgc, dg, hdg, hgs⟩; exact
      ⟨hfc.prodMk hgc, fun x ↦ (df x).prod (dg x),
        fun x hx ↦ (hdf x hx).prodMk (hdg x hx), ih hfs hgs⟩
end ContDiffHelpersAddGroup

private theorem contDiffOnNat_pi {ι : Type*} {H : ι → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℝ (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalAddGroup (H i)] [∀ i, ContinuousSMul ℝ (H i)] {m : ℕ} :
    ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {f : E → ∀ i, H i}
      {s : Set E}, ContDiffOnNat m f s ↔ ∀ i, ContDiffOnNat m (fun x ↦ f x i) s := by
  induction m with
  | zero => intro _ _ _ _ _ _; exact continuousOn_pi
  | succ _ ih =>
    intro E _ _ _ f s
    refine ⟨fun hf i ↦ contDiffOnNat_clm_comp (ContinuousLinearMap.proj i) hf, fun h ↦ ?_⟩
    choose df hdf_deriv hdf_smooth using fun i ↦ (h i).2
    refine ⟨continuousOn_pi.mpr fun i ↦ (h i).1, fun x ↦ ContinuousLinearMap.pi fun i ↦ df i x,
      fun x hx ↦ ?_, ih.mpr hdf_smooth⟩
    rw [hasDirectionalDerivAt_iff_tendsto]; intro v; rw [tendsto_pi_nhds]
    exact fun i ↦ hasDirectionalDerivAt_iff_tendsto.mp (hdf_deriv i x hx) v

section ContDiffBasicAPI
variable {E₀ E F : Type*} [AddCommGroup E₀] [Module ℝ E₀] [TopologicalSpace E₀]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
/-- Every `ContDiffOn n f s` map is continuous on `s`. -/
theorem ContDiffOn.continuousOn {n : ℕ∞} {f : E → F} {s : Set E}
    (hf : ContDiffOn n f s) : ContinuousOn f s := contDiffOnNat_continuousOn (hf 0 bot_le)

/-- Every globally `ContDiff n f` map is continuous. -/
theorem ContDiff.continuous {n : ℕ∞} {f : E → F} (hf : ContDiff n f) : Continuous f :=
  continuousOn_univ.mp (ContDiffOn.continuousOn hf)

/-- Characterization of `ContDiffOn (m : ℕ∞)` by `ContDiffOnNat m`. -/
theorem contDiffOn_nat_iff {m : ℕ} {f : E → F} {s : Set E} :
    ContDiffOn (m : ℕ∞) f s ↔ ContDiffOnNat m f s :=
  ⟨fun h ↦ h m le_rfl, fun h m' hm' ↦ contDiffOnNat_of_le (m := m') h (Nat.cast_le.mp hm')⟩

/-- Characterization of `ContDiffOn 0 f s` as `ContinuousOn f s`. -/
theorem contDiffOn_zero_iff {f : E → F} {s : Set E} : ContDiffOn 0 f s ↔ ContinuousOn f s :=
  contDiffOn_nat_iff (m := 0)

/-- Characterization of `ContDiffOn 1 f s` via joint continuity of directional derivatives. -/
theorem contDiffOn_one_iff {f : E → F} {s : Set E} :
    ContDiffOn 1 f s ↔ ContinuousOn f s ∧ ∃ df : E → E →L[ℝ] F,
      (∀ x ∈ s, HasDirectionalDerivAt f (df x) x) ∧
        ContinuousOn (fun p : E × E ↦ df p.1 p.2) (s ×ˢ Set.univ) := contDiffOn_nat_iff (m := 1)

/-- Characterization of `ContDiffOn ⊤ f s` ($C^\infty$) via all finite orders `m : ℕ`. -/
theorem contDiffOn_top_iff {f : E → F} {s : Set E} :
    ContDiffOn ⊤ f s ↔ ∀ m : ℕ, ContDiffOnNat m f s := ⟨fun h m ↦ h m le_top, fun h m _ ↦ h m⟩

/-- Order monotonicity of `ContDiffOn` under `m ≤ n`. -/
theorem ContDiffOn.of_le {m n : ℕ∞} {f : E → F} {s : Set E}
    (hf : ContDiffOn n f s) (hmn : m ≤ n) : ContDiffOn m f s := fun k hkm ↦ hf k (hkm.trans hmn)

/-- Domain monotonicity of `ContDiffOn` under `t ⊆ s`. -/
theorem ContDiffOn.mono {n : ℕ∞} {f : E → F} {s t : Set E}
    (hf : ContDiffOn n f s) (hts : t ⊆ s) : ContDiffOn n f t :=
  fun m hm ↦ contDiffOnNat_mono (hf m hm) hts

/-- Restriction of a globally `ContDiff n f` map to any subset `s`. -/
theorem ContDiff.contDiffOn {n : ℕ∞} {f : E → F} (hf : ContDiff n f) {s : Set E} :
    ContDiffOn n f s := ContDiffOn.mono hf (subset_univ s)

/-- Precomposition of `ContDiffOn` with a continuous linear map `A : E₀ →L[ℝ] E`. -/
theorem ContDiffOn.comp_clm (A : E₀ →L[ℝ] E) {n : ℕ∞} {f : E → F} {s₀ : Set E₀} {s : Set E}
    (hf : ContDiffOn n f s) (hmaps : MapsTo A s₀ s) : ContDiffOn n (fun x ↦ f (A x)) s₀ :=
  fun m hm ↦ contDiffOnNat_comp_clm A (hf m hm) hmaps
end ContDiffBasicAPI

section ContDiffAlgebraAPI
variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
/-- Open-set congruence for `ContDiffOn`. -/
theorem ContDiffOn.congr [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {n : ℕ∞} {f f₁ : E → F} {s : Set E}
    (hs : IsOpen s) (hf : ContDiffOn n f s) (hfg : ∀ x ∈ s, f₁ x = f x) : ContDiffOn n f₁ s :=
  fun m hm ↦ contDiffOnNat_congr hs (hf m hm) hfg

/-- Every constant map is `ContDiffOn` of arbitrary order `n : ℕ∞`. -/
theorem ContDiffOn.const {n : ℕ∞} (c : F) {s : Set E} : ContDiffOn n (fun _ : E ↦ c) s :=
  fun m _ ↦ contDiffOnNat_const m c s

/-- Every constant map is globally `ContDiff` of arbitrary order `n : ℕ∞`. -/
theorem ContDiff.const {n : ℕ∞} (c : F) : ContDiff n (fun _ : E ↦ c) := ContDiffOn.const c

/-- Every continuous linear map `L : E →L[ℝ] F` is `ContDiffOn` of arbitrary order `n : ℕ∞`. -/
theorem ContDiffOn.clm {n : ℕ∞} (L : E →L[ℝ] F) {s : Set E} : ContDiffOn n L s :=
  fun m _ ↦ contDiffOnNat_clm m L s

/-- Every continuous linear map `L : E →L[ℝ] F` is globally `ContDiff` of arbitrary order `n`. -/
theorem ContDiff.clm {n : ℕ∞} (L : E →L[ℝ] F) : ContDiff n L := ContDiffOn.clm L

/-- The identity map is globally `ContDiff` of arbitrary order `n : ℕ∞`. -/
theorem ContDiff.id {n : ℕ∞} : ContDiff n (id : F → F) := ContDiff.clm (.id ℝ F)

/-- First projection `Prod.fst : F × E → F` is globally `ContDiff` of arbitrary order `n`. -/
theorem ContDiff.fst {n : ℕ∞} : ContDiff n (Prod.fst : F × E → F) := ContDiff.clm (.fst ℝ F E)

/-- Second projection `Prod.snd : E × F → F` is globally `ContDiff` of arbitrary order `n`. -/
theorem ContDiff.snd {n : ℕ∞} : ContDiff n (Prod.snd : E × F → F) := ContDiff.clm (.snd ℝ E F)

/-- Postcomposition of `ContDiffOn` with a continuous linear map `L : F →L[ℝ] G`. -/
theorem ContDiffOn.clm_comp (L : F →L[ℝ] G) {n : ℕ∞} {f : E → F} {s : Set E}
    (hf : ContDiffOn n f s) : ContDiffOn n (fun x ↦ L (f x)) s :=
  fun m hm ↦ contDiffOnNat_clm_comp L (hf m hm)

/-- Sum of two `ContDiffOn` maps. -/
theorem ContDiffOn.add {n : ℕ∞} {f g : E → F} {s : Set E}
    (hf : ContDiffOn n f s) (hg : ContDiffOn n g s) : ContDiffOn n (fun x ↦ f x + g x) s :=
  fun m hm ↦ contDiffOnNat_add (hf m hm) (hg m hm)

/-- Negation of a `ContDiffOn` map. -/
theorem ContDiffOn.neg {n : ℕ∞} {f : E → F} {s : Set E} (hf : ContDiffOn n f s) :
    ContDiffOn n (fun x ↦ -f x) s := fun m hm ↦ contDiffOnNat_neg (hf m hm)

/-- Difference of two `ContDiffOn` maps. -/
theorem ContDiffOn.sub {n : ℕ∞} {f g : E → F} {s : Set E}
    (hf : ContDiffOn n f s) (hg : ContDiffOn n g s) : ContDiffOn n (fun x ↦ f x - g x) s := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication of `g : E → F` by `c : E → ℝ` preserves `ContDiffOn`. -/
theorem ContDiffOn.smul {n : ℕ∞} {c : E → ℝ} {g : E → F} {s : Set E}
    (hc : ContDiffOn n c s) (hg : ContDiffOn n g s) : ContDiffOn n (fun x ↦ c x • g x) s :=
  fun m hm ↦ contDiffOnNat_smul (hc m hm) (hg m hm)

/-- Scalar multiplication of `g : E → F` by `c : E → ℝ` preserves global `ContDiff`. -/
theorem ContDiff.smul {n : ℕ∞} {c : E → ℝ} {g : E → F} (hc : ContDiff n c) (hg : ContDiff n g) :
    ContDiff n (fun x ↦ c x • g x) := ContDiffOn.smul hc hg

/-- Constant scalar multiplication by `r : ℝ` preserves `ContDiffOn`. -/
theorem ContDiffOn.const_smul (r : ℝ) {n : ℕ∞} {f : E → F} {s : Set E}
    (hf : ContDiffOn n f s) : ContDiffOn n (fun x ↦ r • f x) s := (ContDiffOn.const r).smul hf

/-- Binary product `x ↦ (f x, g x)` of two `ContDiffOn` maps. -/
theorem ContDiffOn.prodMk {n : ℕ∞} {f : E → F} {g : E → G} {s : Set E}
    (hf : ContDiffOn n f s) (hg : ContDiffOn n g s) : ContDiffOn n (fun x ↦ (f x, g x)) s :=
  fun m hm ↦ contDiffOnNat_prodMk (hf m hm) (hg m hm)

/-- Universal product property for `BastianiDiff.ContDiffOn` into `∀ i : ι, H i`. -/
theorem contDiffOn_pi {ι : Type*} {H : ι → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℝ (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalAddGroup (H i)] [∀ i, ContinuousSMul ℝ (H i)]
    {n : ℕ∞} {f : E → ∀ i, H i} {s : Set E} :
    ContDiffOn n f s ↔ ∀ i, ContDiffOn n (fun x ↦ f x i) s := by
  simp only [contDiffOn_iff, contDiffOnNat_pi]
  exact ⟨fun h i m hm ↦ h m hm i, fun h m hm i ↦ h i m hm⟩

/-- Global product characterization for `BastianiDiff.ContDiff` into `∀ i : ι, H i`. -/
theorem contDiff_pi {ι : Type*} {H : ι → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module ℝ (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalAddGroup (H i)] [∀ i, ContinuousSMul ℝ (H i)]
    {n : ℕ∞} {f : E → ∀ i, H i} : ContDiff n f ↔ ∀ i, ContDiff n (fun x ↦ f x i) := contDiffOn_pi
end ContDiffAlgebraAPI

/-! ### Higher-order Bastiani chain rule (`ContDiffOn.comp` and `ContDiff.comp`) -/

section ChainRule
universe u v w
private theorem contDiffOnNat_comp {G : Type w}
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [PolynormableSpace ℝ G] {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
      {F : Type v} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
      [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
      {f : E → F} {g : F → G} {s : Set E} {t : Set F},
      ContDiffOnNat m g t → ContDiffOnNat m f s →
        IsOpen s → IsOpen t → MapsTo f s t → ContDiffOnNat m (g ∘ f) s := by
  have := PolynormableSpace.isTopologicalAddGroup ℝ G
  induction m with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg hf _ _ hmaps; exact hg.comp hf hmaps
  | succ m ih =>
    intro E _ _ _ _ _ F _ _ _ _ _ f g s t hg hf hs ht hmaps
    have hf_m := contDiffOnNat_of_succ hf
    obtain ⟨hgc, dg, hdg_deriv, hdg_smooth⟩ := hg; obtain ⟨hfc, df, hdf_deriv, hdf_smooth⟩ := hf
    refine ⟨hgc.comp hfc hmaps, fun x ↦ (dg (f x)).comp (df x), fun x hx ↦
      (hdf_deriv x hx).comp (ht.mem_nhds (hmaps hx)) hdg_deriv
        (contDiffOnNat_continuousOn hdg_smooth), ?_⟩
    have hf_fst : ContDiffOnNat m (fun p : E × E ↦ f p.1) (s ×ˢ Set.univ) :=
      contDiffOnNat_comp_clm (ContinuousLinearMap.fst ℝ E E) hf_m fun (p : E × E) hp ↦ hp.1
    exact ih hdg_smooth (contDiffOnNat_prodMk hf_fst hdf_smooth)
      (hs.prod isOpen_univ) (ht.prod isOpen_univ) fun p hp ↦ ⟨hmaps hp.1, trivial⟩

variable {E : Type u} {F : Type v} {G : Type w}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [PolynormableSpace ℝ G]
/-- **Michal–Bastiani $C^n$ chain rule on open sets**: if `f : E → F` is `ContDiffOn n` on an open
set `s`, `g : F → G` into a polynormable space `G` is `ContDiffOn n` on an open set `t`, and
`MapsTo f s t`, then `g ∘ f` is `ContDiffOn n` on `s`. -/
theorem ContDiffOn.comp {n : ℕ∞} {f : E → F} {g : F → G} {s : Set E} {t : Set F}
    (hg : ContDiffOn n g t) (hf : ContDiffOn n f s)
    (hs : IsOpen s) (ht : IsOpen t) (hmaps : MapsTo f s t) : ContDiffOn n (g ∘ f) s :=
  fun m hm ↦ contDiffOnNat_comp (hg m hm) (hf m hm) hs ht hmaps

/-- **Global Michal–Bastiani $C^n$ chain rule** into a polynormable target space `G`. -/
theorem ContDiff.comp {n : ℕ∞} {f : E → F} {g : F → G}
    (hg : ContDiff n g) (hf : ContDiff n f) : ContDiff n (g ∘ f) :=
  ContDiffOn.comp hg hf isOpen_univ isOpen_univ (mapsTo_univ f Set.univ)
end ChainRule

/-! ### Closed submodule restriction, local Banach completion criterion, and normed bridge -/

section Submodule
universe u v
private theorem contDiffOnNat_of_subtypeVal {F : Type v}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {S : Submodule ℝ F} (hS : IsClosed (S : Set F)) {m : ℕ} :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {f : E → S} {s : Set E},
      IsOpen s → ContDiffOnNat m (fun x ↦ (f x : F)) s → ContDiffOnNat m f s := by
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ hf; exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hf
  | succ _ ih =>
    intro E _ _ _ _ _ f s hs ⟨hfc, df, hdf_deriv, hdf_smooth⟩; classical
    have hmem : ∀ x ∈ s, ∀ v : E, df x v ∈ S := fun x hx v ↦
      hS.mem_of_tendsto (hasDirectionalDerivAt_iff_tendsto.mp (hdf_deriv x hx) v)
        (Filter.Eventually.of_forall fun t ↦ S.smul_mem t⁻¹ (S.sub_mem (f (x +
            t • v)).property (f x).property))
    let dg : E → E →L[ℝ] S := fun x ↦ if hx : x ∈ s then
      { toLinearMap := (df x).toLinearMap.codRestrict S (hmem x hx)
        cont := Topology.IsInducing.subtypeVal.continuous_iff.mpr (df x).continuous } else 0
    have hdg_val : ∀ x ∈ s, ∀ v : E, ((dg x v : S) : F) = df x v := fun x hx v ↦ by simp [dg, hx]
    refine ⟨Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hfc, dg, fun x hx ↦ ?_, ?_⟩
    · rw [hasDirectionalDerivAt_iff_tendsto]; intro v
      rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
      have hlim := hasDirectionalDerivAt_iff_tendsto.mp (hdf_deriv x hx) v
      rwa [← hdg_val x hx v] at hlim
    · exact ih (hs.prod isOpen_univ)
        (contDiffOnNat_congr (hs.prod isOpen_univ) hdf_smooth fun p hp ↦ hdg_val p.1 hp.1 p.2)

variable {E : Type u} {F : Type v} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
/-- Composing `f : E → S` valued in `S : Submodule ℝ F` with `(↑) : S → F` preserves `ContDiffOn`.
-/
theorem ContDiffOn.subtypeVal {S : Submodule ℝ F} {n : ℕ∞} {f : E → S} {s : Set E}
    (hf : ContDiffOn n f s) : ContDiffOn n (fun x ↦ (f x : F)) s :=
  hf.clm_comp ⟨S.subtype, continuous_subtypeVal⟩

/-- For a closed submodule `S : Submodule ℝ F` and open `s`, `f : E → S` is `ContDiffOn n` on `s`
iff `(x ↦ (f x : F))` is `ContDiffOn n` on `s`. -/
theorem contDiffOn_subtypeVal_iff [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {S : Submodule ℝ F} (hS : IsClosed (S : Set F)) {n : ℕ∞} {f : E → S} {s : Set E}
    (hs : IsOpen s) : ContDiffOn n (fun x ↦ (f x : F)) s ↔ ContDiffOn n f s :=
  ⟨fun hf m hm ↦ contDiffOnNat_of_subtypeVal hS hs (hf m hm), ContDiffOn.subtypeVal⟩

/-- **Closed submodule corestriction** for `ContDiffOn n` maps on an open set `s`. -/
theorem ContDiffOn.codRestrict_submodule [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {S : Submodule ℝ F} {n : ℕ∞} {f : E → F} {s : Set E}
    (hf : ContDiffOn n f s) (hS : IsClosed (S : Set F)) (hs : IsOpen s) (hfS : ∀ x, f x ∈ S) :
    ContDiffOn n (Set.codRestrict f S hfS) s := (contDiffOn_subtypeVal_iff hS hs).mp hf
end Submodule

section LocalCompletionCriterion
variable {E F ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F]
  [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℝ F] [T2Space F] [CompleteSpace F]
/-- **Seminorm-projection smoothness criterion**: if `WithSeminorms p` generates the topology of
a complete Hausdorff uniform vector space `F`, `s` is open, and every local Banach completion
projection `x ↦ (p i).toLocalCompletion (f x)` is `ContDiffOn n` on `s`, then `ContDiffOn n f s`.
-/
theorem contDiffOn_of_toLocalCompletion {p : SeminormFamily ℝ F ι} (hp : WithSeminorms p)
    {n : ℕ∞} {f : E → F} {s : Set E} (hs : IsOpen s)
    (hproj : ∀ i : ι, ContDiffOn n (fun x ↦ (p i).toLocalCompletion (f x)) s) :
    ContDiffOn n f s := by
  let J : F →ₗ[ℝ] ∀ i : ι, (p i).LocalCompletion := LinearMap.pi fun i ↦ (p i).toLocalCompletion
  have hcomap_i : ∀ i : ι, (𝓝 (0 : (p i).LocalCompletion)).comap ((p i).toLocalCompletion) =
      (𝓝 (0 : ℝ)).comap (p i) := fun i ↦ le_antisymm
    (fun U ⟨V, hV, hVU⟩ ↦ ⟨(fun z : (p i).LocalCompletion ↦ ‖z‖) ⁻¹' V,
      (continuous_norm.tendsto' 0 0 norm_zero).eventually hV,
      fun y hy ↦ hVU (by simpa only [mem_preimage, Seminorm.norm_toLocalCompletion] using hy)⟩)
    (fun U ⟨V, hV, hVU⟩ ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
      refine ⟨Metric.ball (0 : ℝ) ε, Metric.ball_mem_nhds 0 hε, fun y hy ↦ hVU (hball ?_)⟩
      rw [mem_preimage, Metric.mem_ball, dist_zero_right] at hy
      rw [Metric.mem_ball, dist_zero_right, Seminorm.norm_toLocalCompletion]
      exact (le_abs_self (p i y)).trans_lt hy)
  have hp_nhds := hp; rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hp_nhds
  have hnhds0 : 𝓝 (0 : F) = (𝓝 (0 : ∀ i : ι, (p i).LocalCompletion)).comap J := by
    rw [hp_nhds, nhds_pi, Filter.pi, Filter.comap_iInf]
    exact iInf_congr fun i ↦ by rw [Filter.comap_comap, ← hcomap_i i]; rfl
  have hJ_ind : Topology.IsInducing J := by
    rw [Topology.isInducing_iff_nhds]; intro x
    have hsub_comm : ((fun z : ∀ i, (p i).LocalCompletion ↦ z - J x) ∘ J) =
        (J ∘ fun y : F ↦ y - x) := funext fun y ↦ (map_sub J y x).symm
    rw [← nhds_translation_sub x, ← nhds_translation_sub (J x), hnhds0,
      Filter.comap_comap, Filter.comap_comap, hsub_comm]
  have hJ_inj : Function.Injective J := fun x y hxy ↦
    Specializes.eq (by rw [Specializes, hJ_ind.nhds_eq_comap, hJ_ind.nhds_eq_comap, hxy])
  have hJ_uind : IsUniformInducing J :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := J.toAddMonoidHom) hJ_ind
  have hJ_closed : IsClosed (LinearMap.range J : Set (∀ i : ι, (p i).LocalCompletion)) := by
    rw [LinearMap.coe_range]; exact hJ_uind.isComplete_range.isClosed
  let e : F ≃ₗ[ℝ] LinearMap.range J := LinearEquiv.ofInjective J hJ_inj
  have he_symm_cont : Continuous e.symm := by
    rw [hJ_ind.continuous_iff]
    have hcoe : J ∘ e.symm = (Subtype.val : LinearMap.range J → _) := funext fun z ↦ by
      change (e (e.symm z) : ∀ i, (p i).LocalCompletion) = z; rw [e.apply_symm_apply]
    rw [hcoe]; exact continuous_subtypeVal
  let L_inv : LinearMap.range J →L[ℝ] F := ⟨e.symm.toLinearMap, he_symm_cont⟩
  have hf_pi : ContDiffOn n (fun x ↦ J (f x)) s := contDiffOn_pi.mpr hproj
  have hf_res := (hf_pi.codRestrict_submodule hJ_closed hs
    fun x ↦ LinearMap.mem_range_self J (f x)).clm_comp L_inv
  have hL_eq : (fun x ↦ L_inv (Set.codRestrict (fun x ↦ J (f x)) (LinearMap.range J)
      (fun x ↦ LinearMap.mem_range_self J (f x)) x)) = f :=
    funext fun x ↦ e.symm_apply_apply (f x)
  rwa [hL_eq] at hf_res

/-- Equivalence between `ContDiffOn n f s` into a complete Hausdorff `WithSeminorms p` space `F`
and `ContDiffOn n` of all local Banach completion projections `(p i).toLocalCompletion`. -/
theorem contDiffOn_iff_toLocalCompletion {p : SeminormFamily ℝ F ι} (hp : WithSeminorms p)
    {n : ℕ∞} {f : E → F} {s : Set E} (hs : IsOpen s) :
    ContDiffOn n f s ↔ ∀ i : ι, ContDiffOn n (fun x ↦ (p i).toLocalCompletion (f x)) s :=
  ⟨fun hf i ↦ hf.clm_comp
      ⟨(p i).toLocalCompletion, (p i).continuous_toLocalCompletion (hp.continuous_seminorm i)⟩,
    contDiffOn_of_toLocalCompletion hp hs⟩
end LocalCompletionCriterion

section NormedBridgeAndWitnesses
universe u v
private theorem contDiffOnNat_of_normed {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → F} {s : Set E},
      IsOpen s → _root_.ContDiffOn ℝ (m : ℕ∞ω) f s → ContDiffOnNat m f s := by
  induction m with
  | zero => intro _ _ _ _ _ _ hf; exact hf.continuousOn
  | succ m ih =>
    intro E _ _ f s hs hf
    have hf_succ : _root_.ContDiffOn ℝ ((m : ℕ∞ω) + 1) f s := by exact_mod_cast hf
    obtain ⟨hdiff, _, hfderiv⟩ := (contDiffOn_succ_iff_fderiv_of_isOpen hs).mp hf_succ
    refine ⟨hf.continuousOn, fderiv ℝ f, fun x hx ↦ HasDirectionalDerivAt.of_hasFDerivAt
      (hdiff.differentiableAt (hs.mem_nhds hx)).hasFDerivAt, ?_⟩
    have h1 : _root_.ContDiffOn ℝ (m : ℕ∞ω) (fun p : E × E ↦ fderiv ℝ f p.1)
        (s ×ˢ Set.univ) := hfderiv.comp contDiff_fst.contDiffOn fun p hp ↦ hp.1
    exact ih (hs.prod isOpen_univ) (h1.clm_apply contDiff_snd.contDiffOn)

/-- **Normed-space bridge**: every Fréchet `_root_.ContDiffOn ℝ n f s` map between real normed
spaces on an open set `s` is Michal–Bastiani `BastianiDiff.ContDiffOn n f s`. -/
theorem ContDiffOn.of_normed {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {f : E → F} {s : Set E} (hs : IsOpen s) (hf : _root_.ContDiffOn ℝ n f s) :
    ContDiffOn n f s := fun m hm ↦ contDiffOnNat_of_normed hs (hf.of_le (by exact_mod_cast hm))

/-- Global normed-space bridge: every Fréchet `_root_.ContDiff ℝ n f` map between real normed
spaces is `BastianiDiff.ContDiff n f`. -/
theorem ContDiff.of_normed {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {f : E → F} (hf : _root_.ContDiff ℝ n f) : ContDiff n f :=
  ContDiffOn.of_normed isOpen_univ hf.contDiffOn

/-- Positive infinite-dimensional non-normed Fréchet witness: on the sequence space `ℕ → ℝ`,
coordinatewise squaring `u ↦ (fun k ↦ (u k) ^ 2)` is globally $C^\infty$ in the Bastiani sense. -/
theorem contDiff_top_coordSq_nat_pi : ContDiff ⊤ (fun (u : ℕ → ℝ) (k : ℕ) ↦ (u k) ^ 2) := by
  rw [contDiff_pi]; intro k
  have hsq : ContDiff ⊤ (fun r : ℝ ↦ r ^ 2) := by
    simpa only [id_eq, smul_eq_mul, pow_two] using
      (ContDiff.id (F := ℝ) (n := ⊤)).smul (ContDiff.id (F := ℝ) (n := ⊤))
  exact hsq.comp (ContDiff.clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) k))

/-- Sharpness separation on `ℝ`: the absolute value `abs : ℝ → ℝ` is `BastianiDiff.ContDiff 0`
(continuous) yet not `BastianiDiff.ContDiff 1`. -/
theorem not_contDiff_one_abs : ContDiff 0 (abs : ℝ → ℝ) ∧ ¬ ContDiff 1 (abs : ℝ → ℝ) := by
  refine ⟨contDiffOn_zero_iff.mpr continuous_abs.continuousOn, fun h ↦ ?_⟩
  obtain ⟨_, df, hdf, _⟩ := contDiffOn_one_iff.mp h
  have h0 := hasDirectionalDerivAt_iff_tendsto.mp (hdf 0 trivial) 1
  have hpos : Tendsto (fun t : ℝ ↦ t⁻¹ • (|0 + t • (1 : ℝ)| - |0|)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [abs_of_pos ht, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  have hneg : Tendsto (fun t : ℝ ↦ t⁻¹ • (|0 + t • (1 : ℝ)| - |0|)) (𝓝[<] 0) (𝓝 (-1 : ℝ)) := by
    refine (tendsto_const_nhds (x := (-1 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    simp [abs_of_neg ht, smul_eq_mul, mul_neg, inv_mul_cancel₀ ht.ne]
  have h1 : df 0 1 = 1 := tendsto_nhds_unique (h0.mono_left (nhdsGT_le_nhdsNE 0)) hpos
  have h2 : df 0 1 = -1 := tendsto_nhds_unique (h0.mono_left (nhdsLT_le_nhdsNE 0)) hneg
  linarith
end NormedBridgeAndWitnesses

end BastianiDiff
