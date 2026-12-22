/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SemiConcave
public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Compactness.Compact

/-!
# Regularity, Smooth Envelopes, and Integral Preservation for Weakly Convex Functions

Regularity and calculus theorems for weakly convex and weakly concave functions on real inner
product and Hilbert spaces, building on `NonsmoothOptimization.IsWeaklyConvexOn`,
`PaperLib.Optimization.IsWeaklyConvexOn`, and `TauCeti.IsSemiConcaveOn`:

1. **Bridge and `C²` Hessian-bound weak convexity**: equivalence between
   `NonsmoothOptimization.IsWeaklyConvexOn` and `PaperLib.Optimization.IsWeaklyConvexOn` for
   nonnegative moduli (`isWeaklyConvexOn_iff_tauCeti`), weak convexity/concavity from Lipschitz
   Fréchet derivatives (`IsWeaklyConvexOn.of_fderiv_lipschitzOn`,
   `IsWeaklyConcaveOn.of_fderiv_lipschitzOn`)
   and bounded Hessians on open convex neighborhoods (`IsWeaklyConvexOn.of_hessian_norm_le`,
   `IsWeaklyConcaveOn.of_hessian_norm_le`), and Rockafellar's lower-`C²` theorem for compact `C²`
   parametric families (`exists_isWeaklyConvexOn_of_continuousOn_hessian`,
   `exists_isWeaklyConvexOn_of_contDiffOn_compact`, `isWeaklyConvexOn_sSup_of_uniform`,
   `exists_isWeaklyConvexOn_sSup_of_compact_contDiffOn`).
2. **Vial's `C¹` regularity theorem**: on finite-dimensional real inner product spaces, functions
   that are simultaneously weakly convex and weakly concave on an open convex set `U` are
   differentiable, `C¹`, and have locally Lipschitz gradient on `U`
   (`differentiableOn_of_isWeaklyConvexOn_of_isWeaklyConcaveOn`,
   `hasGradientAt_of_isWeaklyConvexOn_of_isWeaklyConcaveOn`,
   `contDiffOn_one_of_isWeaklyConvexOn_of_isWeaklyConcaveOn`,
   `locallyLipschitzOn_gradient_of_isWeaklyConvexOn_of_isWeaklyConcaveOn`).
3. **Supporting envelope / Danskin gradient formula**: gradient coincidence for differentiable
   minorants tangent at a point (`hasGradientAt_of_isMax_of_hasGradientAt`,
   `gradient_eq_of_isMax_of_hasGradientAt`,
   `hasGradientAt_sSup_of_differentiableAt_of_mem_argmax`).
4. **Integration preservation and differentiation under the integral sign**: preservation of weak
   convexity and weak concavity under Bochner integration (`isWeaklyConvexOn_integral`,
   `isWeaklyConcaveOn_integral`), and dominated gradient interchange under the integral sign
   (`hasGradientAt_integral_of_bound`).
5. **Non-vacuity and boundary-sharpness witnesses**: global `C¹` doubly weakly convex quadratic
   witness on arbitrary `[Nontrivial E]` (`neg_half_norm_sq_doubly_weaklyConvexOn`) and boundary
   non-differentiability witness on `EuclideanSpace ℝ (Fin 1)` demonstrating necessity of the open
   domain hypothesis in Vial's theorem (`abs_coord0_isWeaklyConvexOn_Ici_not_differentiableAt`).

## Main declarations

- `NonsmoothOptimization.isWeaklyConvexOn_iff_tauCeti`
- `NonsmoothOptimization.IsWeaklyConvexOn.of_fderiv_lipschitzOn`,
  `NonsmoothOptimization.IsWeaklyConcaveOn.of_fderiv_lipschitzOn`,
  `NonsmoothOptimization.isWeaklyConcaveOn_of_fderiv_lipschitzOn`
- `NonsmoothOptimization.IsWeaklyConvexOn.of_hessian_norm_le`,
  `NonsmoothOptimization.IsWeaklyConcaveOn.of_hessian_norm_le`
- `NonsmoothOptimization.sSup_image_eq_iSup_subtype`,
  `NonsmoothOptimization.isWeaklyConvexOn_sSup_of_uniform`,
  `NonsmoothOptimization.exists_isWeaklyConvexOn_of_continuousOn_hessian`,
  `NonsmoothOptimization.exists_isWeaklyConvexOn_of_contDiffOn_compact`,
  `NonsmoothOptimization.exists_isWeaklyConvexOn_sSup_of_compact_contDiffOn`
- `NonsmoothOptimization.differentiableOn_of_isWeaklyConvexOn_of_isWeaklyConcaveOn`,
  `NonsmoothOptimization.hasGradientAt_of_isWeaklyConvexOn_of_isWeaklyConcaveOn`,
  `NonsmoothOptimization.contDiffOn_one_of_isWeaklyConvexOn_of_isWeaklyConcaveOn`,
  `NonsmoothOptimization.locallyLipschitzOn_gradient_of_isWeaklyConvexOn_of_isWeaklyConcaveOn`
- `NonsmoothOptimization.hasGradientAt_of_isMax_of_hasGradientAt`,
  `NonsmoothOptimization.gradient_eq_of_isMax_of_hasGradientAt`,
  `NonsmoothOptimization.hasGradientAt_sSup_of_differentiableAt_of_mem_argmax`
- `NonsmoothOptimization.isWeaklyConvexOn_integral`,
  `NonsmoothOptimization.isWeaklyConcaveOn_integral`,
  `NonsmoothOptimization.hasGradientAt_integral_of_bound`
- `NonsmoothOptimization.neg_half_norm_sq_doubly_weaklyConvexOn`,
  `NonsmoothOptimization.abs_coord0_isWeaklyConvexOn_Ici_not_differentiableAt`

## References

* Hassaan Hashmi, Spyridon Pougkakiotis, Dionysios S. Kalogerias, *Model-Free Learning of
  Two-Stage Beamformers for Passive IRS-Aided Network Design*, arXiv:2304.11464 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace NonsmoothOptimization

/-! ### Bridge and `C²` Hessian-Bound Weak Convexity -/

section HessianWeakConvexity

/-- Equivalence between `NonsmoothOptimization.IsWeaklyConvexOn` and
`PaperLib.Optimization.IsWeaklyConvexOn` when the modulus `ρ` is nonnegative. -/
theorem isWeaklyConvexOn_iff_tauCeti {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {C : Set E} {f : E → ℝ} :
    IsWeaklyConvexOn ρ C f ↔ PaperLib.Optimization.IsWeaklyConvexOn ρ f C := by
  rw [isWeaklyConvexOn_iff, PaperLib.Optimization.isWeaklyConvexOn_iff]
  exact ⟨fun h ↦ ⟨hρ, h⟩, fun h ↦ h.2⟩

private lemma innerSL_toDual_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ℓ : StrongDual ℝ E) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ E).symm ℓ) = ℓ := by
  ext v
  have h : InnerProductSpace.toDual ℝ E ((InnerProductSpace.toDual ℝ E).symm ℓ) = ℓ :=
    LinearIsometryEquiv.apply_symm_apply _ ℓ
  rw [innerSL_apply_apply, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := E), h]

private lemma isLipschitzGradOn_of_fderiv_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {C : Set E} {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hL : 0 ≤ L) (hf : ∀ x ∈ C, HasFDerivAt f (f' x) x)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) :
    PaperLib.Optimization.IsLipschitzGradOn L f
      (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (f' x)) C := by
  refine PaperLib.Optimization.isLipschitzGradOn_iff.2 ⟨hL, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · simpa only [innerSL_toDual_symm] using hf x hx
  · rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hlip x hx y hy

/-- A function on a convex subset `C` of a real Hilbert space with `L`-Lipschitz Fréchet
derivative on `C` (`0 ≤ L`) is `L`-weakly convex on `C`. -/
theorem IsWeaklyConvexOn.of_fderiv_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {C : Set E} {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hC : Convex ℝ C) (hL : 0 ≤ L)
    (hf : ∀ x ∈ C, HasFDerivAt f (f' x) x)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) :
    IsWeaklyConvexOn L C f :=
  (isWeaklyConvexOn_iff_tauCeti hL).2
    ((isLipschitzGradOn_of_fderiv_lipschitzOn hL hf hlip).isWeaklyConvexOn hC)

/-- A function on a convex subset `C` of a real Hilbert space with `L`-Lipschitz Fréchet
derivative on `C` (`0 ≤ L`) is `L`-weakly concave on `C`. -/
theorem IsWeaklyConcaveOn.of_fderiv_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {C : Set E} {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hC : Convex ℝ C) (hL : 0 ≤ L)
    (hf : ∀ x ∈ C, HasFDerivAt f (f' x) x)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) :
    IsWeaklyConcaveOn L C f :=
  (isWeaklyConvexOn_iff_tauCeti hL).2
    ((isLipschitzGradOn_of_fderiv_lipschitzOn hL hf hlip).isWeaklyConvexOn_neg hC)

/-- A function on a convex subset `C` of a real Hilbert space with `L`-Lipschitz Fréchet
derivative on `C` (`0 ≤ L`) is `L`-weakly concave on `C`. -/
theorem isWeaklyConcaveOn_of_fderiv_lipschitzOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {C : Set E} {f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hC : Convex ℝ C) (hL : 0 ≤ L)
    (hf : ∀ x ∈ C, HasFDerivAt f (f' x) x)
    (hlip : ∀ x ∈ C, ∀ y ∈ C, ‖f' x - f' y‖ ≤ L * ‖x - y‖) :
    IsWeaklyConcaveOn L C f :=
  IsWeaklyConcaveOn.of_fderiv_lipschitzOn hC hL hf hlip

private lemma fderiv_lipschitzOn_of_hessian_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {U C : Set E} {f : E → ℝ}
    (hU : IsOpen U) (hCU : C ⊆ U) (hC : Convex ℝ C) (hf : ContDiffOn ℝ 2 f U)
    (hH : ∀ x ∈ C, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ L) :
    (∀ x ∈ C, HasFDerivAt f (fderiv ℝ f x) x) ∧
      ∀ x ∈ C, ∀ y ∈ C, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖ := by
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (m := 1) le_rfl
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds (hCU hx))
    exact (hfx.differentiableAt (by simp)).hasFDerivAt
  · refine hC.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z hz ↦ ?_) hH hy hx
    have hz1 : ContDiffAt ℝ 1 (fderiv ℝ f) z := hf1.contDiffAt (hU.mem_nhds (hCU hz))
    exact (hz1.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt

/-- **Hessian norm bound implies weak convexity**: if `U` is open, `C ⊆ U` is convex, `f` is `C²`
on `U`, and `‖fderiv ℝ (fderiv ℝ f) x‖ ≤ L` on `C` with `0 ≤ L`, then `f` is `L`-weakly convex
on `C`. -/
theorem IsWeaklyConvexOn.of_hessian_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {U C : Set E} {f : E → ℝ}
    (hU : IsOpen U) (hCU : C ⊆ U) (hC : Convex ℝ C) (hL : 0 ≤ L) (hf : ContDiffOn ℝ 2 f U)
    (hH : ∀ x ∈ C, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ L) :
    IsWeaklyConvexOn L C f :=
  let ⟨hd, hlip⟩ := fderiv_lipschitzOn_of_hessian_norm_le hU hCU hC hf hH
  IsWeaklyConvexOn.of_fderiv_lipschitzOn hC hL hd hlip

/-- **Hessian norm bound implies weak concavity**: if `U` is open, `C ⊆ U` is convex, `f` is `C²`
on `U`, and `‖fderiv ℝ (fderiv ℝ f) x‖ ≤ L` on `C` with `0 ≤ L`, then `f` is `L`-weakly concave
on `C`. -/
theorem IsWeaklyConcaveOn.of_hessian_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {U C : Set E} {f : E → ℝ}
    (hU : IsOpen U) (hCU : C ⊆ U) (hC : Convex ℝ C) (hL : 0 ≤ L) (hf : ContDiffOn ℝ 2 f U)
    (hH : ∀ x ∈ C, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ L) :
    IsWeaklyConcaveOn L C f :=
  let ⟨hd, hlip⟩ := fderiv_lipschitzOn_of_hessian_norm_le hU hCU hC hf hH
  IsWeaklyConcaveOn.of_fderiv_lipschitzOn hC hL hd hlip

/-- Rewrites `sSup (g '' K)` as `⨆ w : K, g w.1`. -/
theorem sSup_image_eq_iSup_subtype {α : Type*} (K : Set α) (g : α → ℝ) :
    sSup (g '' K) = ⨆ w : K, g w.val :=
  congrArg sSup (Set.image_eq_range g K)

/-- Pointwise `sSup` over a nonempty index set `K` preserves uniform weak convexity on `C`. -/
theorem isWeaklyConvexOn_sSup_of_uniform {α E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set α} (hK : K.Nonempty) {ρ : ℝ} {C : Set E}
    {Φ : α → E → ℝ} (hC : Convex ℝ C) (hΦ : ∀ w ∈ K, IsWeaklyConvexOn ρ C (Φ w))
    (hbd : ∀ x ∈ C, BddAbove ((fun w ↦ Φ w x) '' K)) :
    IsWeaklyConvexOn ρ C (fun x ↦ sSup ((fun w ↦ Φ w x) '' K)) := by
  have : Nonempty K := hK.to_subtype
  simp_rw [sSup_image_eq_iSup_subtype]
  exact IsWeaklyConvexOn.iSup hC (fun w ↦ hΦ w.val w.property) fun x hx ↦ by
    simpa only [Set.image_eq_range] using hbd x hx

/-- Uniform weak convexity on a compact convex set `C ⊆ U` for a compact family of `C²`
functions whose spatial Hessian `(w, x) ↦ fderiv ℝ (fderiv ℝ (Φ w)) x` is jointly continuous
on `K ×ˢ C`. -/
theorem exists_isWeaklyConvexOn_of_continuousOn_hessian {W E : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set W} {U C : Set E} {Φ : W → E → ℝ}
    (hK : IsCompact K) (hU : IsOpen U) (hC : IsCompact C) (hC_conv : Convex ℝ C)
    (hCU : C ⊆ U) (hΦ : ∀ w ∈ K, ContDiffOn ℝ 2 (Φ w) U)
    (hH : ContinuousOn (fun p : W × E ↦ fderiv ℝ (fderiv ℝ (Φ p.1)) p.2) (K ×ˢ C)) :
    ∃ ρ ≥ 0, ∀ w ∈ K, IsWeaklyConvexOn ρ C (Φ w) := by
  obtain ⟨M, hM⟩ := ((hK.prod hC).image_of_continuousOn hH.norm).bddAbove
  refine ⟨max M 0, le_max_right M 0, fun w hw ↦ ?_⟩
  exact IsWeaklyConvexOn.of_hessian_norm_le hU hCU hC_conv (le_max_right M 0) (hΦ w hw)
    fun x hx ↦ (hM ⟨(w, x), ⟨hw, hx⟩, rfl⟩).trans (le_max_left M 0)

/-- Uniform weak convexity on a compact convex set `C` for a compact family `Φ` jointly `C²` on an
open neighborhood `V` of `K ×ˢ C`. -/
theorem exists_isWeaklyConvexOn_of_contDiffOn_compact {W E : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set W} {C : Set E} {V : Set (W × E)} {Φ : W → E → ℝ}
    (hK : IsCompact K) (hC : IsCompact C) (hC_conv : Convex ℝ C)
    (hV : IsOpen V) (hKCV : K ×ˢ C ⊆ V)
    (hΦ : ContDiffOn ℝ 2 (fun p : W × E ↦ Φ p.1 p.2) V) :
    ∃ ρ ≥ 0, ∀ w ∈ K, IsWeaklyConvexOn ρ C (Φ w) := by
  obtain ⟨W₀, U, -, hU, hKW₀, hCU, hWU_V⟩ := generalized_tube_lemma hK hC hV hKCV
  let F : W × E → ℝ := fun p ↦ Φ p.1 p.2
  let ι : E →L[ℝ] W × E := ContinuousLinearMap.inr ℝ W E
  let P₁ : (W × E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (W × E) ℝ).flip ι
  have hΦ_U : ∀ w ∈ K, ContDiffOn ℝ 2 (Φ w) U := fun w hw ↦
    hΦ.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
      fun x hx ↦ hWU_V ⟨hKW₀ hw, hx⟩
  have hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) V := hΦ.fderiv_of_isOpen hV (m := 1) le_rfl
  have hF2 : ContinuousOn (fderiv ℝ (fderiv ℝ F)) V := hF1.continuousOn_fderiv_of_isOpen hV le_rfl
  have hinr : ∀ w : W, ∀ x : E, HasFDerivAt (fun y : E ↦ (w, y)) ι x := fun w x ↦ by
    have heq : ContinuousLinearMap.prod (0 : E →L[ℝ] W) (ContinuousLinearMap.id ℝ E) = ι := by
      ext <;> simp [ι]
    exact ((hasFDerivAt_const w x).prodMk (hasFDerivAt_id x)).congr_fderiv heq
  have hslice_eq : ∀ w ∈ K, ∀ x ∈ U, fderiv ℝ (Φ w) x = P₁ (fderiv ℝ F (w, x)) := by
    intro w hw x hx
    have hFV : DifferentiableAt ℝ F (w, x) :=
      (hΦ.contDiffAt (hV.mem_nhds (hWU_V ⟨hKW₀ hw, hx⟩))).differentiableAt (by simp)
    exact (hFV.hasFDerivAt.comp x (hinr w x)).fderiv
  have hhess_eq : ∀ p ∈ K ×ˢ C,
      fderiv ℝ (fderiv ℝ (Φ p.1)) p.2 =
        P₁.comp ((fderiv ℝ (fderiv ℝ F) p).comp ι) := by
    rintro ⟨w, x⟩ ⟨hw, hx⟩
    have hxU : x ∈ U := hCU hx
    have hF1_diff : DifferentiableAt ℝ (fderiv ℝ F) (w, x) :=
      (hF1.contDiffAt (hV.mem_nhds (hWU_V ⟨hKW₀ hw, hxU⟩))).differentiableAt one_ne_zero
    have hcomp : HasFDerivAt (fun y : E ↦ P₁ (fderiv ℝ F (w, y)))
        (P₁.comp ((fderiv ℝ (fderiv ℝ F) (w, x)).comp ι)) x :=
      P₁.hasFDerivAt.comp x (hF1_diff.hasFDerivAt.comp x (hinr w x))
    have hev : fderiv ℝ (Φ w) =ᶠ[𝓝 x] fun y ↦ P₁ (fderiv ℝ F (w, y)) :=
      eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ hslice_eq w hw y hy
    exact (hcomp.congr_of_eventuallyEq hev).fderiv
  let T : ((W × E) →L[ℝ] (W × E →L[ℝ] ℝ)) →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ)) :=
    (ContinuousLinearMap.compL ℝ E (W × E →L[ℝ] ℝ) (E →L[ℝ] ℝ) P₁).comp
      ((ContinuousLinearMap.compL ℝ E (W × E) (W × E →L[ℝ] ℝ)).flip ι)
  have hH_cont : ContinuousOn (fun p : W × E ↦ fderiv ℝ (fderiv ℝ (Φ p.1)) p.2) (K ×ˢ C) :=
    (T.continuous.comp_continuousOn (hF2.mono hKCV)).congr fun p hp ↦ hhess_eq p hp
  exact exists_isWeaklyConvexOn_of_continuousOn_hessian hK hU hC hC_conv hCU hΦ_U hH_cont

/-- **Rockafellar's lower-`C²` theorem for compact `C²` parametric families**: the pointwise
supremum `x ↦ sSup ((fun w ↦ Φ w x) '' K)` over a nonempty compact set `K` of a jointly `C²`
family on an open neighborhood `V` of `K ×ˢ C` is `ρ`-weakly convex on compact convex `C` for
some `ρ ≥ 0`. -/
theorem exists_isWeaklyConvexOn_sSup_of_compact_contDiffOn {W E : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {K : Set W} {C : Set E} {V : Set (W × E)} {Φ : W → E → ℝ}
    (hK : IsCompact K) (hK_ne : K.Nonempty) (hC : IsCompact C) (hC_conv : Convex ℝ C)
    (hV : IsOpen V) (hKCV : K ×ˢ C ⊆ V)
    (hΦ : ContDiffOn ℝ 2 (fun p : W × E ↦ Φ p.1 p.2) V) :
    ∃ ρ ≥ 0, IsWeaklyConvexOn ρ C (fun x ↦ sSup ((fun w ↦ Φ w x) '' K)) := by
  obtain ⟨ρ, hρ, hwc⟩ :=
    exists_isWeaklyConvexOn_of_contDiffOn_compact hK hC hC_conv hV hKCV hΦ
  refine ⟨ρ, hρ, isWeaklyConvexOn_sSup_of_uniform hK_ne hC_conv hwc fun x hx ↦ ?_⟩
  have hcont : ContinuousOn (fun w ↦ Φ w x) K :=
    hΦ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun w hw ↦ hKCV ⟨hw, hx⟩
  exact (hK.image_of_continuousOn hcont).bddAbove

end HessianWeakConvexity

/-! ### Vial's `C¹` Regularity Theorem -/

section VialRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isSemiConcaveOn_shift_of_doubly_weakly {ρ₁ ρ₂ : ℝ} {U : Set E} {f : E → ℝ}
    (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hconv : IsWeaklyConvexOn ρ₁ U f) (hconc : IsWeaklyConcaveOn ρ₂ U f) :
    ConvexOn ℝ U (fun x ↦ f x + (ρ₁ / 2) * ‖x‖ ^ 2) ∧
      TauCeti.IsSemiConcaveOn (ρ₁ + ρ₂) U (fun x ↦ f x + (ρ₁ / 2) * ‖x‖ ^ 2) := by
  have hu : ConvexOn ℝ U (fun x ↦ f x + (ρ₁ / 2) * ‖x‖ ^ 2) := isWeaklyConvexOn_iff.1 hconv
  have hconc' : ConvexOn ℝ U (fun x ↦ -f x + (ρ₂ / 2) * ‖x‖ ^ 2) :=
    isWeaklyConvexOn_iff.1 hconc
  have hsub : ConvexOn ℝ U
      (fun x ↦ ((ρ₁ + ρ₂) / 2) * ‖x‖ ^ 2 - (f x + (ρ₁ / 2) * ‖x‖ ^ 2)) :=
    hconc'.congr fun x _ ↦ by ring
  exact ⟨hu, (TauCeti.isSemiConcaveOn_iff_convexOn hUo hUc).2 hsub⟩

private lemma hasGradientAt_half_mul_norm_sq_wcr (c : ℝ) (x : E) :
    HasGradientAt (fun z : E ↦ (c / 2) * ‖z‖ ^ 2) (c • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((HasFDerivAt.norm_sq (hasFDerivAt_id x)).const_mul (c / 2)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, id_eq]
  ring

/-- **Vial's theorem (differentiability)**: a function that is simultaneously `ρ₁`-weakly convex
and `ρ₂`-weakly concave on an open convex subset `U` of a finite-dimensional real inner product
space is differentiable on `U`. -/
theorem differentiableOn_of_isWeaklyConvexOn_of_isWeaklyConcaveOn {ρ₁ ρ₂ : ℝ} {U : Set E}
    {f : E → ℝ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hconv : IsWeaklyConvexOn ρ₁ U f) (hconc : IsWeaklyConcaveOn ρ₂ U f) :
    DifferentiableOn ℝ f U := by
  obtain ⟨hu, hsemi⟩ := isSemiConcaveOn_shift_of_doubly_weakly hUo hUc hconv hconc
  have hdu := TauCeti.differentiableOn_of_convexOn_of_isSemiConcaveOn hUo hUo Subset.rfl hu hsemi
  have hdq : DifferentiableOn ℝ (fun x : E ↦ (ρ₁ / 2) * ‖x‖ ^ 2) U :=
    (((contDiff_norm_sq (E := E) (n := 1) ℝ).differentiable one_ne_zero).const_mul
      (ρ₁ / 2)).differentiableOn
  refine (hdu.sub hdq).congr fun x _ ↦ by simp

/-- **Vial's theorem (pointwise gradient)**: a doubly weakly convex/concave function on an open
convex subset `U` of a finite-dimensional real inner product space satisfies
`HasGradientAt f (∇ f x) x` at every `x ∈ U`. -/
theorem hasGradientAt_of_isWeaklyConvexOn_of_isWeaklyConcaveOn {ρ₁ ρ₂ : ℝ} {U : Set E}
    {f : E → ℝ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hconv : IsWeaklyConvexOn ρ₁ U f) (hconc : IsWeaklyConcaveOn ρ₂ U f)
    {x : E} (hx : x ∈ U) :
    HasGradientAt f (∇ f x) x :=
  ((differentiableOn_of_isWeaklyConvexOn_of_isWeaklyConcaveOn hUo hUc hconv hconc x
    hx).differentiableAt (hUo.mem_nhds hx)).hasGradientAt

/-- **Vial's theorem (`C¹` regularity)**: a function that is simultaneously `ρ₁`-weakly convex and
`ρ₂`-weakly concave on an open convex subset `U` of a finite-dimensional real inner product space
is `C¹` on `U`. -/
theorem contDiffOn_one_of_isWeaklyConvexOn_of_isWeaklyConcaveOn {ρ₁ ρ₂ : ℝ} {U : Set E}
    {f : E → ℝ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hconv : IsWeaklyConvexOn ρ₁ U f) (hconc : IsWeaklyConcaveOn ρ₂ U f) :
    ContDiffOn ℝ 1 f U := by
  obtain ⟨hu, hsemi⟩ := isSemiConcaveOn_shift_of_doubly_weakly hUo hUc hconv hconc
  have hdu := TauCeti.differentiableOn_of_convexOn_of_isSemiConcaveOn hUo hUo Subset.rfl hu hsemi
  have hcu := TauCeti.contDiffOn_one_of_convexOn_of_differentiableOn hUo hUo Subset.rfl hu hdu
  have hcq : ContDiffOn ℝ 1 (fun x : E ↦ (ρ₁ / 2) * ‖x‖ ^ 2) U :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn
  refine (hcu.sub hcq).congr fun x _ ↦ by simp

/-- **Vial's theorem (`C^{1,1}` local Lipschitz gradient)**: a function that is simultaneously
`ρ₁`-weakly convex and `ρ₂`-weakly concave on an open convex subset `U` of a finite-dimensional
real inner product space has locally Lipschitz gradient on `U`. -/
theorem locallyLipschitzOn_gradient_of_isWeaklyConvexOn_of_isWeaklyConcaveOn {ρ₁ ρ₂ : ℝ}
    {U : Set E} {f : E → ℝ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hconv : IsWeaklyConvexOn ρ₁ U f) (hconc : IsWeaklyConcaveOn ρ₂ U f) :
    LocallyLipschitzOn U (∇ f) := by
  set u : E → ℝ := fun w ↦ f w + (ρ₁ / 2) * ‖w‖ ^ 2
  obtain ⟨hu, hsemi⟩ := isSemiConcaveOn_shift_of_doubly_weakly hUo hUc hconv hconc
  have hdu := TauCeti.differentiableOn_of_convexOn_of_isSemiConcaveOn hUo hUo Subset.rfl hu hsemi
  have hlip_u := TauCeti.locallyLipschitzOn_gradient_of_convexOn_of_isSemiConcaveOn
    hUo hUo Subset.rfl hu hsemi
  have hgrad_eq : ∀ x ∈ U, ∇ f x = ∇ u x - ρ₁ • x := fun x hx ↦ by
    have hgu : HasGradientAt u (∇ u x) x :=
      ((hdu x hx).differentiableAt (hUo.mem_nhds hx)).hasGradientAt
    have hgf : HasGradientAt f (∇ u x - ρ₁ • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      exact HasFDerivAt.congr_of_eventuallyEq
        (hgu.sub (hasGradientAt_half_mul_norm_sq_wcr (E := E) ρ₁ x))
        (Eventually.of_forall fun z ↦ by simp [u])
    exact hgf.gradient
  intro x hx
  obtain ⟨K, t, ht, hKt⟩ := hlip_u hx
  refine ⟨K + ‖ρ₁‖₊, U ∩ t, Filter.inter_mem self_mem_nhdsWithin ht, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  rw [hgrad_eq y hy.1, hgrad_eq z hz.1, dist_eq_norm]
  have htri : ‖(∇ u y - ρ₁ • y) - (∇ u z - ρ₁ • z)‖ ≤
      ‖∇ u y - ∇ u z‖ + ‖ρ₁ • (y - z)‖ := by
    rw [show (∇ u y - ρ₁ • y) - (∇ u z - ρ₁ • z) = (∇ u y - ∇ u z) - ρ₁ • (y - z) by module]
    exact norm_sub_le _ _
  have h1 := hKt.dist_le_mul y hy.2 z hz.2
  rw [dist_eq_norm, dist_eq_norm] at h1
  have h2 : ‖ρ₁ • (y - z)‖ = (‖ρ₁‖₊ : ℝ) * ‖y - z‖ := by
    rw [norm_smul, Real.norm_eq_abs, coe_nnNorm, Real.norm_eq_abs]
  rw [NNReal.coe_add, add_mul, dist_eq_norm]
  linarith

end VialRegularity

/-! ### Supporting Envelope and Danskin Gradient Formula -/

section EnvelopeDanskin

/-- **Supporting envelope gradient lemma**: if `f_w ≤ f_max` on a neighborhood `U ∈ 𝓝 x`,
`f_w x = f_max x`, `f_max` is differentiable at `x`, and `HasGradientAt f_w g x`, then
`HasGradientAt f_max g x`. -/
theorem hasGradientAt_of_isMax_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f_max f_w : E → ℝ} {U : Set E} {x g : E}
    (hU : U ∈ 𝓝 x) (hle : ∀ y ∈ U, f_w y ≤ f_max y) (heq : f_w x = f_max x)
    (hdiff : DifferentiableAt ℝ f_max x) (hg : HasGradientAt f_w g x) :
    HasGradientAt f_max g x := by
  have hmin : IsLocalMin (fun y ↦ f_max y - f_w y) x :=
    eventually_of_mem hU fun y hy ↦ by
      simp only [sub_self, heq, sub_nonneg]; exact hle y hy
  have hfd : HasFDerivAt (fun y ↦ f_max y - f_w y)
      (InnerProductSpace.toDual ℝ E (∇ f_max x) - InnerProductSpace.toDual ℝ E g) x :=
    hdiff.hasGradientAt.hasFDerivAt.sub hg.hasFDerivAt
  have hzero := hmin.hasFDerivAt_eq_zero hfd
  have hgrad_eq : ∇ f_max x = g :=
    (InnerProductSpace.toDual ℝ E).injective (sub_eq_zero.1 hzero)
  simpa only [hgrad_eq] using hdiff.hasGradientAt

/-- **Supporting envelope gradient equality**: under the hypotheses of
`hasGradientAt_of_isMax_of_hasGradientAt`, `∇ f_max x = g`. -/
theorem gradient_eq_of_isMax_of_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f_max f_w : E → ℝ} {U : Set E} {x g : E}
    (hU : U ∈ 𝓝 x) (hle : ∀ y ∈ U, f_w y ≤ f_max y) (heq : f_w x = f_max x)
    (hdiff : DifferentiableAt ℝ f_max x) (hg : HasGradientAt f_w g x) :
    ∇ f_max x = g :=
  (hasGradientAt_of_isMax_of_hasGradientAt hU hle heq hdiff hg).gradient

/-- **Danskin gradient formula for differentiable pointwise suprema**: if an active maximizer
`w ∈ K` at `x` has gradient `g` at `x` and `y ↦ sSup ((fun v ↦ Φ v y) '' K)` is bounded above on a
neighborhood `U ∈ 𝓝 x` and differentiable at `x`, then `HasGradientAt` holds with gradient `g`. -/
theorem hasGradientAt_sSup_of_differentiableAt_of_mem_argmax {α E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Φ : α → E → ℝ} {K : Set α} {U : Set E}
    {w : α} {x g : E} (hU : U ∈ 𝓝 x) (hw : w ∈ K)
    (hbd : ∀ y ∈ U, BddAbove ((fun v ↦ Φ v y) '' K))
    (hmax : IsMaxOn (fun v ↦ Φ v x) K w)
    (hdiff : DifferentiableAt ℝ (fun y ↦ sSup ((fun v ↦ Φ v y) '' K)) x)
    (hg : HasGradientAt (Φ w) g x) :
    HasGradientAt (fun y ↦ sSup ((fun v ↦ Φ v y) '' K)) g x := by
  have hle : ∀ y ∈ U, Φ w y ≤ sSup ((fun v ↦ Φ v y) '' K) := fun y hy ↦
    le_csSup (hbd y hy) ⟨w, hw, rfl⟩
  have heq : Φ w x = sSup ((fun v ↦ Φ v x) '' K) := by
    refine le_antisymm (hle x (mem_of_mem_nhds hU)) ?_
    exact csSup_le ⟨Φ w x, ⟨w, hw, rfl⟩⟩ fun r ⟨v, hv, hvr⟩ ↦ hvr ▸ hmax hv
  exact hasGradientAt_of_isMax_of_hasGradientAt hU hle heq hdiff hg

end EnvelopeDanskin

/-! ### Integration Preservation and Differentiation Under the Integral Sign -/

section IntegralPreservation

/-- Integration preserves weak convexity: if `ω ↦ φ x ω` is integrable for all `x ∈ C`, `ρ` is
integrable, and `IsWeaklyConvexOn (ρ ω) C (fun x ↦ φ x ω)` holds `P`-almost everywhere, then
`x ↦ ∫ ω, φ x ω ∂P` is `(∫ ω, ρ ω ∂P)`-weakly convex on convex `C`. -/
theorem isWeaklyConvexOn_integral {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E} {ρ : Ω → ℝ} {φ : E → Ω → ℝ}
    (hC : Convex ℝ C) (hρ : Integrable ρ P) (hφ : ∀ x ∈ C, Integrable (fun ω ↦ φ x ω) P)
    (hwc : ∀ᵐ ω ∂P, IsWeaklyConvexOn (ρ ω) C (fun x ↦ φ x ω)) :
    IsWeaklyConvexOn (∫ ω, ρ ω ∂P) C (fun x ↦ ∫ ω, φ x ω ∂P) := by
  refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hz : z ∈ C := hC hx hy ha hb hab
  have h_ae : (fun ω ↦ φ z ω + (ρ ω / 2) * ‖z‖ ^ 2) ≤ᵐ[P]
      (fun ω ↦ a * (φ x ω + (ρ ω / 2) * ‖x‖ ^ 2) + b * (φ y ω + (ρ ω / 2) * ‖y‖ ^ 2)) :=
    hwc.mono fun ω hω ↦ by simpa only [smul_eq_mul] using hω.2 hx hy ha hb hab
  have hint_shift : ∀ u ∈ C, Integrable (fun ω ↦ φ u ω + (ρ ω / 2) * ‖u‖ ^ 2) P :=
    fun u hu ↦ (hφ u hu).add ((hρ.div_const 2).mul_const (‖u‖ ^ 2))
  have hint_a : Integrable (fun ω ↦ a * (φ x ω + (ρ ω / 2) * ‖x‖ ^ 2)) P :=
    (hint_shift x hx).const_mul a
  have hint_b : Integrable (fun ω ↦ b * (φ y ω + (ρ ω / 2) * ‖y‖ ^ 2)) P :=
    (hint_shift y hy).const_mul b
  have hmono := integral_mono_ae (hint_shift z hz) (hint_a.add hint_b) h_ae
  simp only [Pi.add_apply] at hmono
  have hnorm_int : ∀ u ∈ C,
      ∫ ω, (φ u ω + (ρ ω / 2) * ‖u‖ ^ 2) ∂P =
        (∫ ω, φ u ω ∂P) + ((∫ ω, ρ ω ∂P) / 2) * ‖u‖ ^ 2 := fun u hu ↦ by
    rw [integral_add (hφ u hu) ((hρ.div_const 2).mul_const (‖u‖ ^ 2)),
      integral_mul_const, integral_div]
  rw [integral_add hint_a hint_b, integral_const_mul, integral_const_mul,
    hnorm_int z hz, hnorm_int x hx, hnorm_int y hy] at hmono
  simpa only [smul_eq_mul] using hmono

/-- Integration preserves weak concavity: if `ω ↦ φ x ω` is integrable for all `x ∈ C`, `ρ` is
integrable, and `IsWeaklyConcaveOn (ρ ω) C (fun x ↦ φ x ω)` holds `P`-almost everywhere, then
`x ↦ ∫ ω, φ x ω ∂P` is `(∫ ω, ρ ω ∂P)`-weakly concave on convex `C`. -/
theorem isWeaklyConcaveOn_integral {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E} {ρ : Ω → ℝ} {φ : E → Ω → ℝ}
    (hC : Convex ℝ C) (hρ : Integrable ρ P) (hφ : ∀ x ∈ C, Integrable (fun ω ↦ φ x ω) P)
    (hwc : ∀ᵐ ω ∂P, IsWeaklyConcaveOn (ρ ω) C (fun x ↦ φ x ω)) :
    IsWeaklyConcaveOn (∫ ω, ρ ω ∂P) C (fun x ↦ ∫ ω, φ x ω ∂P) := by
  have hneg := isWeaklyConvexOn_integral hC hρ (fun x hx ↦ (hφ x hx).neg) hwc
  rw [isWeaklyConcaveOn_iff, ← isWeaklyConvexOn_iff]
  exact hneg.congr fun x _ ↦ by simp [integral_neg]

/-- **Differentiation under the integral sign with a dominated gradient bound**: on a real Hilbert
space `E`, if `x ↦ φ x ω` has gradient `g x ω` on an open neighborhood `U` of `x₀` with
`‖g x ω‖ ≤ B ω` for an integrable bound `B`, then `HasGradientAt (fun x ↦ ∫ ω, φ x ω ∂P)
(∫ ω, g x₀ ω ∂P) x₀`. -/
theorem hasGradientAt_integral_of_bound {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {U : Set E} {x₀ : E}
    {B : Ω → ℝ} {φ : E → Ω → ℝ} {g : E → Ω → E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hB : Integrable B P)
    (hφ_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun ω ↦ φ x ω) P)
    (hφ_int : Integrable (fun ω ↦ φ x₀ ω) P)
    (hg_meas : AEStronglyMeasurable (fun ω ↦ g x₀ ω) P)
    (hgrad : ∀ᵐ ω ∂P, ∀ x ∈ U, HasGradientAt (fun z ↦ φ z ω) (g x ω) x)
    (hbound : ∀ᵐ ω ∂P, ∀ x ∈ U, ‖g x ω‖ ≤ B ω) :
    HasGradientAt (fun x ↦ ∫ ω, φ x ω ∂P) (∫ ω, g x₀ ω ∂P) x₀ := by
  let F' : E → Ω → E →L[ℝ] ℝ := fun x ω ↦ InnerProductSpace.toDual ℝ E (g x ω)
  have hF'_meas : AEStronglyMeasurable (F' x₀) P :=
    (InnerProductSpace.toDual ℝ E).continuous.comp_aestronglyMeasurable hg_meas
  have hF'_bound : ∀ᵐ ω ∂P, ∀ x ∈ U, ‖F' x ω‖ ≤ B ω :=
    hbound.mono fun ω hω x hx ↦ by
      simpa only [F', LinearIsometryEquiv.norm_map] using hω x hx
  have hF'_diff : ∀ᵐ ω ∂P, ∀ x ∈ U, HasFDerivAt (fun z ↦ φ z ω) (F' x ω) x :=
    hgrad.mono fun ω hω x hx ↦ (hω x hx).hasFDerivAt
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hx₀)
    hφ_meas hφ_int hF'_meas hF'_bound hB hF'_diff
  have hcomm : InnerProductSpace.toDual ℝ E (∫ ω, g x₀ ω ∂P) = ∫ ω, F' x₀ ω ∂P :=
    ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.integral_comp_comm
      (fun ω ↦ g x₀ ω)).symm
  rw [hasGradientAt_iff_hasFDerivAt, hcomm]
  exact hfd

end IntegralPreservation

/-! ### Non-Vacuity and Boundary-Sharpness Witnesses -/

section Witnesses

/-- **Positive `[Nontrivial E]` witness**: `f x := -‖x‖ ^ 2 / 2` is non-constant, not convex
(`0`-weakly convex), yet simultaneously `1`-weakly convex, `1`-weakly concave, and `C¹` on
`Set.univ`. -/
theorem neg_half_norm_sq_doubly_weaklyConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    let f : E → ℝ := fun x ↦ -(‖x‖ ^ 2 / 2)
    (∃ x y : E, f x ≠ f y) ∧ ¬ IsWeaklyConvexOn 0 Set.univ f ∧
      IsWeaklyConvexOn 1 Set.univ f ∧ IsWeaklyConcaveOn 1 Set.univ f ∧
      ContDiffOn ℝ 1 f Set.univ := by
  intro f
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  refine ⟨⟨0, v, by simp [f, hv_sq.ne']⟩, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hsec := h0.2 (mem_univ v) (mem_univ (-v))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) = 0 := by rw [smul_neg, add_neg_cancel]
    dsimp only at hsec
    rw [hmid] at hsec
    simp only [f, norm_zero, zero_pow two_ne_zero, zero_div, neg_zero, zero_mul, add_zero,
      norm_neg, smul_eq_mul] at hsec
    nlinarith
  · rw [isWeaklyConvexOn_iff]
    exact (convexOn_const (0 : ℝ) convex_univ).congr fun x _ ↦ by dsimp only [f]; ring
  · rw [isWeaklyConcaveOn_iff]
    refine (ConvexOn.congr (f := fun x : E ↦ ‖x‖ ^ 2) ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      fun x _ ↦ by simp only [f]; ring)
    simp only [smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    obtain rfl : b = 1 - a := by linarith
    exact hsq.trans (by nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb])
  · exact ((contDiff_norm_sq ℝ).div_const 2).neg.contDiffOn

/-- **Boundary-sharpness witness on `EuclideanSpace ℝ (Fin 1)`**: `f x := |x 0|` is simultaneously
`0`-weakly convex and `0`-weakly concave on the closed half-line `Set.Ici 0` (and is a `sSup` of
two linear functions `± x 0`), yet `¬ DifferentiableAt ℝ f 0`, demonstrating that openness of the
domain cannot be omitted in Vial's theorem. -/
theorem abs_coord0_isWeaklyConvexOn_Ici_not_differentiableAt :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ |x 0|
    Convex ℝ (Set.Ici (0 : EuclideanSpace ℝ (Fin 1))) ∧
      IsWeaklyConvexOn 0 (Set.Ici 0) f ∧ IsWeaklyConcaveOn 0 (Set.Ici 0) f ∧
      (∀ x, f x = sSup ((fun s : ℝ ↦ s * x 0) '' ({-1, 1} : Set ℝ))) ∧
      ¬ DifferentiableAt ℝ f 0 := by
  intro f
  have hIci : Convex ℝ (Set.Ici (0 : EuclideanSpace ℝ (Fin 1))) :=
    fun x hx y hy a b ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  have hpos : ∀ {x y : EuclideanSpace ℝ (Fin 1)} {a b : ℝ}, x ∈ Set.Ici 0 → y ∈ Set.Ici 0 →
      0 ≤ a → 0 ≤ b → f (a • x + b • y) = a * f x + b * f y := fun {x y a b} hx hy ha hb ↦ by
    have hx0 : 0 ≤ x 0 := hx 0
    have hy0 : 0 ≤ y 0 := hy 0
    have hxy0 : 0 ≤ a * x 0 + b * y 0 := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
    simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      abs_of_nonneg hx0, abs_of_nonneg hy0, abs_of_nonneg hxy0]
  refine ⟨hIci, ?_, ?_, ?_, ?_⟩
  · rw [isWeaklyConvexOn_iff]
    refine ⟨hIci, fun x hx y hy a b ha hb _ ↦ ?_⟩
    simp only [zero_div, zero_mul, add_zero, smul_eq_mul, hpos hx hy ha hb, le_rfl]
  · rw [isWeaklyConcaveOn_iff]
    refine ⟨hIci, fun x hx y hy a b ha hb _ ↦ ?_⟩
    simp only [zero_div, zero_mul, add_zero, smul_eq_mul, hpos hx hy ha hb]
    linarith
  · intro x
    have hle : ∀ r ∈ (fun s : ℝ ↦ s * x 0) '' ({-1, 1} : Set ℝ), r ≤ f x := by
      rintro _ ⟨s, rfl | rfl, rfl⟩
      · simpa [f] using neg_le_abs (x 0)
      · simpa [f] using le_abs_self (x 0)
    refine le_antisymm ?_ (csSup_le ⟨x 0, 1, Or.inr rfl, one_mul _⟩ hle)
    rcases le_total 0 (x 0) with hx0 | hx0
    · simpa only [f, abs_of_nonneg hx0] using
        le_csSup ⟨f x, hle⟩ ⟨1, Or.inr rfl, one_mul _⟩
    · simpa only [f, abs_of_nonpos hx0, neg_one_mul] using
        le_csSup ⟨f x, hle⟩ ⟨-1, Or.inl rfl, rfl⟩
  · intro hd
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • e
    have hγ0 : γ 0 = 0 := zero_smul ℝ e
    have hcomp : DifferentiableAt ℝ (f ∘ γ) 0 :=
      (hγ0.symm ▸ hd).comp (0 : ℝ) (differentiableAt_id.smul_const e)
    have hfun : f ∘ γ = fun t : ℝ ↦ |t| := funext fun t ↦ by simp [f, γ, e]
    rw [hfun] at hcomp
    exact not_differentiableAt_abs_zero hcomp

end Witnesses

end NonsmoothOptimization
