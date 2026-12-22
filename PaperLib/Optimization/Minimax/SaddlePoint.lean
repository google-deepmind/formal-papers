/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.SionMinimax
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.SaddlePoint
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Strong.Basic
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic

/-!
# Reflexive Banach Saddle-Point Structure, Weak Compactness, and Coercive Existence

Abstract and convex--concave saddle-point structure, weak-topology upper semicontinuity transfer
for quasiconcave slices, bounded weak-compact saddle-point existence on reflexive real normed
spaces via Sion's minimax theorem, and unbounded coercive saddle-point existence and uniqueness
on reflexive real normed spaces, together with infinite-dimensional / non-coercive sharpness
witnesses.

## Main declarations

* `Optimization.isSaddlePointOn_swap_eq`, `Optimization.isSaddlePointOn_csSup_csInf_eq`,
  `Optimization.iSup₂_iInf₂_eq_iInf₂_iSup₂_of_isSaddlePointOn`,
  `Optimization.csSup_csInf_eq_csInf_csSup_of_isSaddlePointOn`: rectangularity, 4-way value
  equality, slice `sSup`/`sInf` identity, `EReal` minimax equality, and guarded real minimax
  equality at any feasible saddle point.
* `Optimization.isSaddlePointOn_rect_eq_of_convexOn_concaveOn`,
  `Optimization.left_eq_of_isSaddlePointOn_strictConvexOn`,
  `Optimization.right_eq_of_isSaddlePointOn_strictConcaveOn`,
  `Optimization.eq_of_isSaddlePointOn_strictConvexOn_strictConcaveOn`: convex--concave saddle-set
  stability and coordinate uniqueness under strict convexity/concavity.
* `Optimization.upperSemicontinuousOn_weak_of_quasiconcaveOn`,
  `Optimization.exists_isSaddlePointOn_of_isClosed_of_convex_of_isBounded`: weak upper
  semicontinuity of quasiconcave slices and bounded weak-compact saddle existence on reflexive
  normed spaces.
* `Optimization.exists_isSaddlePointOn_of_coercive`,
  `Optimization.existsUnique_isSaddlePointOn_of_coercive`: unbounded coercive saddle existence
  and uniqueness on reflexive normed spaces.
* `Optimization.existsUnique_isSaddlePointOn_lp2_witness`,
  `Optimization.tanh_sub_no_saddlePoint_witness`,
  `Optimization.exp_sub_exp_neg_zero_gap_no_saddlePoint_witness`: infinite-dimensional Hilbert
  witness and non-coercive sharpness counterexamples.

## References

* Alexander Mielke, *Non-equilibrium steady states as saddle points and EDP-convergence for
  slow-fast gradient systems*, arXiv:2303.07175 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter Metric Set Topology

namespace Optimization

/-! ### Abstract and convex--concave saddle-point structure -/

section SaddleStructure

/-- Rectangular value equality for two feasible saddle points over a partial order: if
`(x₁, y₁)` and `(x₂, y₂)` are saddle points of `L` on `U × V`, then
`L x₁ y₁ = L x₂ y₂`, `L x₁ y₂ = L x₁ y₁`, and `L x₂ y₁ = L x₁ y₁`. -/
theorem isSaddlePointOn_swap_eq {E F β : Type*} [PartialOrder β]
    {U : Set E} {V : Set F} {L : E → F → β} {x₁ x₂ : E} {y₁ y₂ : F}
    (hx₁ : x₁ ∈ U) (hy₁ : y₁ ∈ V) (hx₂ : x₂ ∈ U) (hy₂ : y₂ ∈ V)
    (h₁ : IsSaddlePointOn U V L x₁ y₁) (h₂ : IsSaddlePointOn U V L x₂ y₂) :
    L x₁ y₁ = L x₂ y₂ ∧ L x₁ y₂ = L x₁ y₁ ∧ L x₂ y₁ = L x₁ y₁ := by
  have hrect := GameTheory.isSaddlePointOn_rectangular_value hx₁ hy₁ hx₂ hy₂ h₁ h₂
  exact ⟨hrect.2.2.1.trans (hrect.2.2.2.1.trans hrect.2.2.2.2),
    hrect.2.2.1.symm, (hrect.2.2.1.trans hrect.2.2.2.1).symm⟩

/-- Slice supremum and slice infimum at any feasible saddle point of a real-valued kernel:
`sSup ((fun y ↦ L xStar y) '' V) = L xStar yStar` and
`L xStar yStar = sInf ((fun x ↦ L x yStar) '' U)`. -/
theorem isSaddlePointOn_csSup_csInf_eq {E F : Type*}
    {U : Set E} {V : Set F} {L : E → F → ℝ} {xStar : E} {yStar : F}
    (hx : xStar ∈ U) (hy : yStar ∈ V) (h : IsSaddlePointOn U V L xStar yStar) :
    sSup ((fun y ↦ L xStar y) '' V) = L xStar yStar ∧
      L xStar yStar = sInf ((fun x ↦ L x yStar) '' U) := by
  have hsup : sSup ((fun y ↦ L xStar y) '' V) = L xStar yStar :=
    le_antisymm
      (csSup_le (Set.Nonempty.image _ ⟨yStar, hy⟩) fun _ ⟨y, hy', e⟩ ↦ e ▸ h xStar hx y hy')
      (le_csSup ⟨L xStar yStar, fun _ ⟨y, hy', e⟩ ↦ e ▸ h xStar hx y hy'⟩ ⟨yStar, hy, rfl⟩)
  have hinf : sInf ((fun x ↦ L x yStar) '' U) = L xStar yStar :=
    le_antisymm
      (csInf_le ⟨L xStar yStar, fun _ ⟨x, hx', e⟩ ↦ e ▸ h x hx' yStar hy⟩ ⟨xStar, hx, rfl⟩)
      (le_csInf (Set.Nonempty.image _ ⟨xStar, hx⟩) fun _ ⟨x, hx', e⟩ ↦ e ▸ h x hx' yStar hy)
  exact ⟨hsup, hinf.symm⟩

/-- `EReal`-valued minimax equality at any feasible saddle point `(xStar, yStar) ∈ U × V` of a
real-valued kernel `L : E → F → ℝ`. -/
theorem iSup₂_iInf₂_eq_iInf₂_iSup₂_of_isSaddlePointOn {E F : Type*}
    {U : Set E} {V : Set F} {L : E → F → ℝ} {xStar : E} {yStar : F}
    (hx : xStar ∈ U) (hy : yStar ∈ V) (h : IsSaddlePointOn U V L xStar yStar) :
    (⨆ y ∈ V, ⨅ x ∈ U, (L x y : EReal)) = (L xStar yStar : EReal) ∧
      (L xStar yStar : EReal) = ⨅ x ∈ U, ⨆ y ∈ V, (L x y : EReal) := by
  have hE : IsSaddlePointOn U V (fun x y ↦ (L x y : EReal)) xStar yStar :=
    fun x hx' y hy' ↦ EReal.coe_le_coe_iff.mpr (h x hx' y hy')
  obtain ⟨hinf_sup, hsup_inf⟩ := isSaddlePointOn_value hx hy hE
  exact ⟨hsup_inf, hinf_sup.symm⟩

/-- Guarded real-valued `sSup`/`sInf` minimax equality at a feasible saddle point
`(xStar, yStar) ∈ U × V`, assuming every column slice is bounded below on `U` and every row
slice is bounded above on `V`. -/
theorem csSup_csInf_eq_csInf_csSup_of_isSaddlePointOn {E F : Type*}
    {U : Set E} {V : Set F} {L : E → F → ℝ} {xStar : E} {yStar : F}
    (hx : xStar ∈ U) (hy : yStar ∈ V) (h : IsSaddlePointOn U V L xStar yStar)
    (hbdd_below : ∀ y ∈ V, BddBelow ((fun x ↦ L x y) '' U))
    (hbdd_above : ∀ x ∈ U, BddAbove ((fun y ↦ L x y) '' V)) :
    sSup ((fun y ↦ sInf ((fun x ↦ L x y) '' U)) '' V) = L xStar yStar ∧
      L xStar yStar = sInf ((fun x ↦ sSup ((fun y ↦ L x y) '' V)) '' U) := by
  rw [← GameTheory.maximinValue_def, ← GameTheory.minimaxValue_def]
  exact ⟨GameTheory.maximinValue_eq_of_isSaddlePointOn hx hy h hbdd_below,
    (GameTheory.minimaxValue_eq_of_isSaddlePointOn hx hy h hbdd_above).symm⟩

/-- Rectangular stability of convex--concave saddle points: if `(x₁, y₁)` and `(x₂, y₂)` are
feasible saddle points of a convex--concave kernel `L : E → F → ℝ` on `U × V`, then every
convex combination `(1 - s) • x₁ + s • x₂` (`s ∈ [0, 1]`) paired with `(1 - t) • y₁ + t • y₂`
(`t ∈ [0, 1]`) is again a saddle point with the same saddle value `L x₁ y₁`. -/
theorem isSaddlePointOn_rect_eq_of_convexOn_concaveOn
    {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    {U : Set E} {V : Set F} {L : E → F → ℝ} {x₁ x₂ : E} {y₁ y₂ : F}
    (hx₁ : x₁ ∈ U) (hy₁ : y₁ ∈ V) (hx₂ : x₂ ∈ U) (hy₂ : y₂ ∈ V)
    (h₁ : IsSaddlePointOn U V L x₁ y₁) (h₂ : IsSaddlePointOn U V L x₂ y₂)
    (hconv : ∀ y ∈ V, ConvexOn ℝ U (fun x ↦ L x y))
    (hconc : ∀ x ∈ U, ConcaveOn ℝ V (fun y ↦ L x y))
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsSaddlePointOn U V L ((1 - s) • x₁ + s • x₂) ((1 - t) • y₁ + t • y₂) ∧
      L ((1 - s) • x₁ + s • x₂) ((1 - t) • y₁ + t • y₂) = L x₁ y₁ := by
  have hval := isSaddlePointOn_swap_eq hx₁ hy₁ hx₂ hy₂ h₁ h₂
  have hs0 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hs1 : (1 - s) + s = 1 := sub_add_cancel 1 s
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have ht1 : (1 - t) + t = 1 := sub_add_cancel 1 t
  have hxU : (1 - s) • x₁ + s • x₂ ∈ U := (hconv y₁ hy₁).1 hx₁ hx₂ hs0 hs.1 hs1
  have hyV : (1 - t) • y₁ + t • y₂ ∈ V := (hconc x₁ hx₁).1 hy₁ hy₂ ht0 ht.1 ht1
  have hleft : ∀ v ∈ V, L ((1 - s) • x₁ + s • x₂) v ≤ L x₁ y₁ := fun v hv ↦ by
    have hcv : L ((1 - s) • x₁ + s • x₂) v ≤ (1 - s) * L x₁ v + s * L x₂ v := by
      simpa [smul_eq_mul] using (hconv v hv).2 hx₁ hx₂ hs0 hs.1 hs1
    have h1v := mul_le_mul_of_nonneg_left (h₁ x₁ hx₁ v hv) hs0
    have h2v := mul_le_mul_of_nonneg_left ((h₂ x₂ hx₂ v hv).trans hval.1.symm.le) hs.1
    linarith
  have hright : ∀ u ∈ U, L x₁ y₁ ≤ L u ((1 - t) • y₁ + t • y₂) := fun u hu ↦ by
    have hcc : (1 - t) * L u y₁ + t * L u y₂ ≤ L u ((1 - t) • y₁ + t • y₂) := by
      simpa [smul_eq_mul] using (hconc u hu).2 hy₁ hy₂ ht0 ht.1 ht1
    have hu1 := mul_le_mul_of_nonneg_left (h₁ u hu y₁ hy₁) ht0
    have hu2 := mul_le_mul_of_nonneg_left (hval.1.le.trans (h₂ u hu y₂ hy₂)) ht.1
    linarith
  exact ⟨fun u hu v hv ↦ (hleft v hv).trans (hright u hu), le_antisymm (hleft _ hyV) (hright _ hxU)⟩

/-- Uniqueness of the primal saddle coordinate when `L · y₁` is strictly convex on `U`. -/
theorem left_eq_of_isSaddlePointOn_strictConvexOn
    {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    {U : Set E} {V : Set F} {L : E → F → ℝ} {x₁ x₂ : E} {y₁ y₂ : F}
    (hx₁ : x₁ ∈ U) (hy₁ : y₁ ∈ V) (hx₂ : x₂ ∈ U) (hy₂ : y₂ ∈ V)
    (h₁ : IsSaddlePointOn U V L x₁ y₁) (h₂ : IsSaddlePointOn U V L x₂ y₂)
    (hsconv : StrictConvexOn ℝ U (fun x ↦ L x y₁)) :
    x₁ = x₂ := by
  by_contra hne
  have hval := isSaddlePointOn_swap_eq hx₁ hy₁ hx₂ hy₂ h₁ h₂
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ U := hsconv.1 hx₁ hx₂ hhalf.le hhalf.le hsum
  have hstrict : L ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) y₁ <
      (1 / 2 : ℝ) * L x₁ y₁ + (1 / 2 : ℝ) * L x₂ y₁ := by
    simpa [smul_eq_mul] using hsconv.2 hx₁ hx₂ hne hhalf hhalf hsum
  have hle : L x₁ y₁ ≤ L ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) y₁ := h₁ _ hmid y₁ hy₁
  linarith [hval.2.2]

/-- Uniqueness of the dual saddle coordinate when `L x₁ ·` is strictly concave on `V`. -/
theorem right_eq_of_isSaddlePointOn_strictConcaveOn
    {E F : Type*} [AddCommMonoid F] [Module ℝ F]
    {U : Set E} {V : Set F} {L : E → F → ℝ} {x₁ x₂ : E} {y₁ y₂ : F}
    (hx₁ : x₁ ∈ U) (hy₁ : y₁ ∈ V) (hx₂ : x₂ ∈ U) (hy₂ : y₂ ∈ V)
    (h₁ : IsSaddlePointOn U V L x₁ y₁) (h₂ : IsSaddlePointOn U V L x₂ y₂)
    (hsconc : StrictConcaveOn ℝ V (fun y ↦ L x₁ y)) :
    y₁ = y₂ := by
  by_contra hne
  have hval := isSaddlePointOn_swap_eq hx₁ hy₁ hx₂ hy₂ h₁ h₂
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ ∈ V := hsconc.1 hy₁ hy₂ hhalf.le hhalf.le hsum
  have hstrict : (1 / 2 : ℝ) * L x₁ y₁ + (1 / 2 : ℝ) * L x₁ y₂ <
      L x₁ ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) := by
    simpa [smul_eq_mul] using hsconc.2 hy₁ hy₂ hne hhalf hhalf hsum
  have hle : L x₁ ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) ≤ L x₁ y₁ := h₁ x₁ hx₁ _ hmid
  linarith [hval.2.1]

/-- Joint uniqueness of saddle points under strict convexity of `L · y₁` on `U` and strict
concavity of `L x₁ ·` on `V`. -/
theorem eq_of_isSaddlePointOn_strictConvexOn_strictConcaveOn
    {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    {U : Set E} {V : Set F} {L : E → F → ℝ} {x₁ x₂ : E} {y₁ y₂ : F}
    (hx₁ : x₁ ∈ U) (hy₁ : y₁ ∈ V) (hx₂ : x₂ ∈ U) (hy₂ : y₂ ∈ V)
    (h₁ : IsSaddlePointOn U V L x₁ y₁) (h₂ : IsSaddlePointOn U V L x₂ y₂)
    (hsconv : StrictConvexOn ℝ U (fun x ↦ L x y₁))
    (hsconc : StrictConcaveOn ℝ V (fun y ↦ L x₁ y)) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨left_eq_of_isSaddlePointOn_strictConvexOn hx₁ hy₁ hx₂ hy₂ h₁ h₂ hsconv,
    right_eq_of_isSaddlePointOn_strictConcaveOn hx₁ hy₁ hx₂ hy₂ h₁ h₂ hsconc⟩

end SaddleStructure

/-! ### Weak-topology semicontinuity and bounded weak-compact saddle existence -/

section WeakCompactSaddle

/-- Symmetric weak upper semicontinuity: in a real locally convex space, an upper semicontinuous
quasiconcave function `f` on `U` remains upper semicontinuous on `toWeakSpace ℝ E '' U` in the
weak topology. -/
theorem upperSemicontinuousOn_weak_of_quasiconcaveOn
    {E β : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [LinearOrder β]
    {U : Set E} {f : E → β}
    (husc : UpperSemicontinuousOn f U) (hqconc : QuasiconcaveOn ℝ U f) :
    UpperSemicontinuousOn (fun w : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm w))
      (toWeakSpace ℝ E '' U) :=
  hqconc.dual.lowerSemicontinuousOn_comp_toWeakSpace_symm husc

private lemma quasiconvexOn_weak_image {E β : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Preorder β] {U : Set E} {f : E → β} (hf : QuasiconvexOn ℝ U f) :
    QuasiconvexOn ℝ (toWeakSpace ℝ E '' U)
      (fun w : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm w)) := by
  intro r
  have himg : {w ∈ toWeakSpace ℝ E '' U | f ((toWeakSpace ℝ E).symm w) ≤ r} =
      (toWeakSpace ℝ E : E →ₗ[ℝ] WeakSpace ℝ E) '' {x ∈ U | f x ≤ r} := by
    ext w
    constructor
    · rintro ⟨⟨x, hxU, rfl⟩, hfx⟩
      exact ⟨x, ⟨hxU, by simpa using hfx⟩, rfl⟩
    · rintro ⟨x, ⟨hxU, hfx⟩, rfl⟩
      exact ⟨⟨x, hxU, rfl⟩, by simpa using hfx⟩
  rw [himg]
  exact (hf r).linear_image (toWeakSpace ℝ E : E →ₗ[ℝ] WeakSpace ℝ E)

private lemma quasiconcaveOn_weak_image {E β : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Preorder β] {U : Set E} {f : E → β} (hf : QuasiconcaveOn ℝ U f) :
    QuasiconcaveOn ℝ (toWeakSpace ℝ E '' U)
      (fun w : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm w)) :=
  quasiconvexOn_weak_image (β := βᵒᵈ) hf.dual

/-- **Bounded weak-compact saddle existence**: on reflexive real normed spaces `E` and `F`, if
`U ⊆ E` and `V ⊆ F` are nonempty, norm-closed, convex, and bounded, and `L : E → F → ℝ` has
lower semicontinuous quasiconvex `U`-slices and upper semicontinuous quasiconcave `V`-slices,
then `L` admits a saddle point `(xStar, yStar) ∈ U × V`. -/
theorem exists_isSaddlePointOn_of_isClosed_of_convex_of_isBounded
    {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {V : Set F} {L : E → F → ℝ}
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F))
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    (hU_bdd : Bornology.IsBounded U)
    (hV_ne : V.Nonempty) (hV_closed : IsClosed V) (hV_conv : Convex ℝ V)
    (hV_bdd : Bornology.IsBounded V)
    (hlsc : ∀ y ∈ V, LowerSemicontinuousOn (fun x ↦ L x y) U)
    (hqconv : ∀ y ∈ V, QuasiconvexOn ℝ U (fun x ↦ L x y))
    (husc : ∀ x ∈ U, UpperSemicontinuousOn (fun y ↦ L x y) V)
    (hqconc : ∀ x ∈ U, QuasiconcaveOn ℝ V (fun y ↦ L x y)) :
    ∃ xStar ∈ U, ∃ yStar ∈ V, IsSaddlePointOn U V L xStar yStar := by
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' ℝ
  have : LocallyConvexSpace ℝ F := NormedSpace.toLocallyConvexSpace' ℝ
  let Uw : Set (WeakSpace ℝ E) := toWeakSpace ℝ E '' U
  let Vw : Set (WeakSpace ℝ F) := toWeakSpace ℝ F '' V
  let Lw : WeakSpace ℝ E → WeakSpace ℝ F → ℝ :=
    fun u v ↦ L ((toWeakSpace ℝ E).symm u) ((toWeakSpace ℝ F).symm v)
  have hUw_comp : IsCompact Uw :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hE hU_closed hU_conv hU_bdd
  have hVw_comp : IsCompact Vw :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hF hV_closed hV_conv hV_bdd
  have hUw_conv : Convex ℝ Uw := hU_conv.linear_image (toWeakSpace ℝ E : E →ₗ[ℝ] WeakSpace ℝ E)
  have hVw_conv : Convex ℝ Vw := hV_conv.linear_image (toWeakSpace ℝ F : F →ₗ[ℝ] WeakSpace ℝ F)
  have hlsc_w : ∀ v ∈ Vw, LowerSemicontinuousOn (fun u ↦ Lw u v) Uw := by
    rintro v ⟨y, hy, rfl⟩
    simpa [Lw, LinearEquiv.symm_apply_apply] using
      (hqconv y hy).lowerSemicontinuousOn_comp_toWeakSpace_symm (hlsc y hy)
  have hqconv_w : ∀ v ∈ Vw, QuasiconvexOn ℝ Uw (fun u ↦ Lw u v) := by
    rintro v ⟨y, hy, rfl⟩
    simpa [Lw, LinearEquiv.symm_apply_apply] using quasiconvexOn_weak_image (hqconv y hy)
  have husc_w : ∀ u ∈ Uw, UpperSemicontinuousOn (fun v ↦ Lw u v) Vw := by
    rintro u ⟨x, hx, rfl⟩
    simpa [Lw, LinearEquiv.symm_apply_apply] using
      upperSemicontinuousOn_weak_of_quasiconcaveOn (husc x hx) (hqconc x hx)
  have hqconc_w : ∀ u ∈ Uw, QuasiconcaveOn ℝ Vw (fun v ↦ Lw u v) := by
    rintro u ⟨x, hx, rfl⟩
    simpa [Lw, LinearEquiv.symm_apply_apply] using quasiconcaveOn_weak_image (hqconc x hx)
  obtain ⟨vStar, hvStar, hv_eq⟩ := exists_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn
    (hV_ne.image _) hVw_conv hVw_comp hlsc_w hqconv_w husc_w hqconc_w
  obtain ⟨uStar, huStar, hu_eq⟩ := exists_iSup_eq_iSup_iInf_of_quasiconvexOn_quasiconcaveOn
    (hU_ne.image _) hUw_conv hUw_comp hlsc_w hqconv_w husc_w hqconc_w
  have heq_minimax := iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn
    (hV_ne.image _) hVw_conv hVw_comp hlsc_w hqconv_w husc_w hqconc_w
  have hsaddle_w : IsSaddlePointOn Uw Vw (fun u v ↦ (Lw u v : EReal)) uStar vStar := by
    rw [isSaddlePointOn_iff' huStar hvStar]
    exact (hu_eq.trans (heq_minimax.trans hv_eq.symm)).le
  obtain ⟨xStar, hxStar, rfl⟩ := huStar
  obtain ⟨yStar, hyStar, rfl⟩ := hvStar
  refine ⟨xStar, hxStar, yStar, hyStar, fun x hx y hy ↦ ?_⟩
  exact EReal.coe_le_coe_iff.mp <| by
    simpa [Lw] using hsaddle_w (toWeakSpace ℝ E x) ⟨x, hx, rfl⟩ (toWeakSpace ℝ F y) ⟨y, hy, rfl⟩

end WeakCompactSaddle

/-! ### Unbounded coercive saddle-point existence and uniqueness -/

section CoerciveSaddle

private lemma exists_radius_forall_gt_of_tendsto_cobounded {E : Type*}
    [SeminormedAddCommGroup E] {U : Set E} {g : E → ℝ}
    (hg : Filter.Tendsto g (Bornology.cobounded E ⊓ Filter.principal U) Filter.atTop)
    (r₀ C : ℝ) :
    ∃ R, r₀ ≤ R ∧ ∀ x ∈ U, R < ‖x‖ → C < g x := by
  have hmem : {x : E | C + 1 ≤ g x} ∈ Bornology.cobounded E ⊓ Filter.principal U :=
    hg (Ici_mem_atTop (C + 1))
  obtain ⟨R₀, -, hR₀⟩ := (Filter.hasBasis_cobounded_norm.inf_principal U).mem_iff.mp hmem
  refine ⟨max R₀ r₀, le_max_right _ _, fun x hx hnorm ↦ ?_⟩
  have hle : C + 1 ≤ g x := hR₀ ⟨(le_max_left R₀ r₀).trans hnorm.le, hx⟩
  linarith

private lemma exists_bddBelow_of_tendsto_cobounded {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → ℝ} {x₀ : E}
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hU_closed : IsClosed U) (hlsc : LowerSemicontinuousOn g U)
    (hqconv : QuasiconvexOn ℝ U g) (hx₀ : x₀ ∈ U)
    (hcoerc : Filter.Tendsto g (Bornology.cobounded E ⊓ Filter.principal U) Filter.atTop) :
    ∃ m : ℝ, ∀ x ∈ U, m ≤ g x := by
  have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' ℝ
  obtain ⟨R₁, hR₁, hgt⟩ := exists_radius_forall_gt_of_tendsto_cobounded hcoerc ‖x₀‖ (g x₀)
  let U₁ : Set E := U ∩ closedBall 0 R₁
  have hx₀_U₁ : x₀ ∈ U₁ := ⟨hx₀, mem_closedBall_zero_iff.mpr hR₁⟩
  have hU₁_closed : IsClosed U₁ := hU_closed.inter isClosed_closedBall
  have hU₁_conv : Convex ℝ U₁ := hqconv.convex.inter (convex_closedBall 0 R₁)
  have hcomp : IsCompact (toWeakSpace ℝ E '' U₁) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      hE hU₁_closed hU₁_conv (isBounded_closedBall.subset inter_subset_right)
  have hlsc_w : LowerSemicontinuousOn (fun w : WeakSpace ℝ E ↦ g ((toWeakSpace ℝ E).symm w))
      (toWeakSpace ℝ E '' U₁) :=
    (Convex.quasiconvexOn_restrict hqconv inter_subset_left
      hU₁_conv).lowerSemicontinuousOn_comp_toWeakSpace_symm (hlsc.mono inter_subset_left)
  have hU₁_ne : (toWeakSpace ℝ E '' U₁).Nonempty := ⟨toWeakSpace ℝ E x₀, x₀, hx₀_U₁, rfl⟩
  obtain ⟨wmin, hwmin, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hU₁_ne hcomp hlsc_w
  obtain ⟨xmin, -, rfl⟩ := hwmin
  have hxmin_le : g xmin ≤ g x₀ := by simpa using hmin ⟨x₀, hx₀_U₁, rfl⟩
  refine ⟨g xmin, fun x hx ↦ ?_⟩
  by_cases hball : ‖x‖ ≤ R₁
  · simpa using hmin ⟨x, ⟨hx, mem_closedBall_zero_iff.mpr hball⟩, rfl⟩
  · exact hxmin_le.trans (hgt x hx (lt_of_not_ge hball)).le

private lemma le_of_convexOn_inter_closedBall {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → ℝ} {xStar : E} {Rx R : ℝ}
    (hg : ConvexOn ℝ U g) (hxStar : xStar ∈ U) (hxStar_norm : ‖xStar‖ ≤ Rx)
    (hR : Rx + 1 ≤ R) (hmin : ∀ z ∈ U ∩ closedBall 0 R, g xStar ≤ g z) :
    ∀ x ∈ U, g xStar ≤ g x := by
  intro x hx
  let θ : ℝ := (2 * (‖x - xStar‖ + 1))⁻¹
  have hden_pos : 0 < ‖x - xStar‖ + 1 := by positivity
  have hθ_pos : 0 < θ := by positivity
  have hθ_le_half : θ ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ 2 * (‖x - xStar‖ + 1) := by linarith [norm_nonneg (x - xStar)]
    simpa [θ, one_div] using inv_anti₀ zero_lt_two h2
  have hθ_le_one : θ ≤ 1 := hθ_le_half.trans (by norm_num)
  have hθ_mul : θ * ‖x - xStar‖ ≤ 1 := by
    have hlt : ‖x - xStar‖ ≤ 2 * (‖x - xStar‖ + 1) := by linarith [norm_nonneg (x - xStar)]
    calc
      θ * ‖x - xStar‖ = ‖x - xStar‖ / (2 * (‖x - xStar‖ + 1)) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr hlt
  let z : E := (1 - θ) • xStar + θ • x
  have hzU : z ∈ U := hg.1 hxStar hx (sub_nonneg.mpr hθ_le_one) hθ_pos.le (sub_add_cancel 1 θ)
  have hz_ball : z ∈ closedBall 0 R := by
    rw [mem_closedBall_zero_iff, show z = xStar + θ • (x - xStar) by dsimp [z]; module]
    calc
      ‖xStar + θ • (x - xStar)‖ ≤ ‖xStar‖ + ‖θ • (x - xStar)‖ := norm_add_le _ _
      _ = ‖xStar‖ + θ * ‖x - xStar‖ := by rw [norm_smul, Real.norm_of_nonneg hθ_pos.le]
      _ ≤ Rx + 1 := add_le_add hxStar_norm hθ_mul
      _ ≤ R := hR
  have hz_min : g xStar ≤ g z := hmin z ⟨hzU, hz_ball⟩
  have hconv_z : g z ≤ (1 - θ) * g xStar + θ * g x := by
    simpa [z, smul_eq_mul] using
      hg.2 hxStar hx (sub_nonneg.mpr hθ_le_one) hθ_pos.le (sub_add_cancel 1 θ)
  exact (mul_le_mul_iff_right₀ hθ_pos).mp (by linarith)

/-- **Coercive saddle-point existence on reflexive normed spaces**: on reflexive real normed spaces
`E` and `F`, if `U ⊆ E` and `V ⊆ F` are closed sets containing anchor points `x₀ ∈ U` and
`y₀ ∈ V`, `L : E → F → ℝ` has lower semicontinuous convex `U`-slices and upper semicontinuous
concave `V`-slices, and the anchor slices satisfy `L x y₀ → +∞` as `‖x‖ → ∞` within `U` and
`-L x₀ y → +∞` as `‖y‖ → ∞` within `V`, then `L` admits a saddle point `(xStar, yStar) ∈ U × V`. -/
theorem exists_isSaddlePointOn_of_coercive
    {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {V : Set F} {L : E → F → ℝ} {x₀ : E} {y₀ : F}
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F))
    (hU_closed : IsClosed U) (hV_closed : IsClosed V)
    (hlsc : ∀ y ∈ V, LowerSemicontinuousOn (fun x ↦ L x y) U)
    (hconv : ∀ y ∈ V, ConvexOn ℝ U (fun x ↦ L x y))
    (husc : ∀ x ∈ U, UpperSemicontinuousOn (fun y ↦ L x y) V)
    (hconc : ∀ x ∈ U, ConcaveOn ℝ V (fun y ↦ L x y))
    (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ V)
    (hcoerc_x : Filter.Tendsto (fun x ↦ L x y₀)
      (Bornology.cobounded E ⊓ Filter.principal U) Filter.atTop)
    (hcoerc_y : Filter.Tendsto (fun y ↦ -L x₀ y)
      (Bornology.cobounded F ⊓ Filter.principal V) Filter.atTop) :
    ∃ xStar ∈ U, ∃ yStar ∈ V, IsSaddlePointOn U V L xStar yStar := by
  obtain ⟨mU, hmU⟩ := exists_bddBelow_of_tendsto_cobounded hE hU_closed (hlsc y₀ hy₀)
    (hconv y₀ hy₀).quasiconvexOn hx₀ hcoerc_x
  obtain ⟨mV_neg, hmV_neg⟩ := exists_bddBelow_of_tendsto_cobounded hF hV_closed
    (lowerSemicontinuousOn_neg_iff.mpr (husc x₀ hx₀)) (hconc x₀ hx₀).neg.quasiconvexOn hy₀ hcoerc_y
  let MV : ℝ := -mV_neg
  have hMV : ∀ y ∈ V, L x₀ y ≤ MV := fun y hy ↦ by
    have h := hmV_neg y hy
    dsimp only [Pi.neg_apply] at h
    linarith
  obtain ⟨Rx, hRx_norm, hRx⟩ := exists_radius_forall_gt_of_tendsto_cobounded hcoerc_x ‖x₀‖ MV
  obtain ⟨Ry, hRy_norm, hRy⟩ := exists_radius_forall_gt_of_tendsto_cobounded hcoerc_y ‖y₀‖ (-mU)
  let R : ℝ := max Rx Ry + 1
  let UR : Set E := U ∩ closedBall 0 R
  let VR : Set F := V ∩ closedBall 0 R
  have hx₀_UR : x₀ ∈ UR :=
    ⟨hx₀, mem_closedBall_zero_iff.mpr (hRx_norm.trans (by linarith [le_max_left Rx Ry]))⟩
  have hy₀_VR : y₀ ∈ VR :=
    ⟨hy₀, mem_closedBall_zero_iff.mpr (hRy_norm.trans (by linarith [le_max_right Rx Ry]))⟩
  have hUR_conv : Convex ℝ UR := (hconv y₀ hy₀).1.inter (convex_closedBall 0 R)
  have hVR_conv : Convex ℝ VR := (hconc x₀ hx₀).1.inter (convex_closedBall 0 R)
  obtain ⟨xStar, hxStar_UR, yStar, hyStar_VR, hsaddle_R⟩ :=
    exists_isSaddlePointOn_of_isClosed_of_convex_of_isBounded hE hF
      ⟨x₀, hx₀_UR⟩ (hU_closed.inter isClosed_closedBall) hUR_conv
        (isBounded_closedBall.subset inter_subset_right)
      ⟨y₀, hy₀_VR⟩ (hV_closed.inter isClosed_closedBall) hVR_conv
        (isBounded_closedBall.subset inter_subset_right)
      (fun y hy ↦ (hlsc y hy.1).mono inter_subset_left)
      (fun y hy ↦ Convex.quasiconvexOn_restrict (hconv y hy.1).quasiconvexOn
        inter_subset_left hUR_conv)
      (fun x hx ↦ (husc x hx.1).mono inter_subset_left)
      (fun x hx ↦ Convex.quasiconcaveOn_restrict (hconc x hx.1).quasiconcaveOn
        inter_subset_left hVR_conv)
  have hsaddle_anchor : L xStar y₀ ≤ L x₀ yStar := hsaddle_R x₀ hx₀_UR y₀ hy₀_VR
  have hxStar_norm : ‖xStar‖ ≤ Rx := by
    by_contra hlt
    linarith [hRx xStar hxStar_UR.1 (lt_of_not_ge hlt), hMV yStar hyStar_VR.1]
  have hyStar_norm : ‖yStar‖ ≤ Ry := by
    by_contra hlt
    linarith [hRy yStar hyStar_VR.1 (lt_of_not_ge hlt), hmU xStar hxStar_UR.1]
  have hleft_global : ∀ x ∈ U, L xStar yStar ≤ L x yStar :=
    le_of_convexOn_inter_closedBall (hconv yStar hyStar_VR.1) hxStar_UR.1 hxStar_norm
      (by linarith [le_max_left Rx Ry]) (fun z hz ↦ hsaddle_R z hz yStar hyStar_VR)
  have hright_global : ∀ y ∈ V, L xStar y ≤ L xStar yStar := fun y hy ↦
    neg_le_neg_iff.mp <| le_of_convexOn_inter_closedBall (hconc xStar hxStar_UR.1).neg
      hyStar_VR.1 hyStar_norm (by linarith [le_max_right Rx Ry])
      (fun w hw ↦ neg_le_neg (hsaddle_R xStar hxStar_UR w hw)) y hy
  exact ⟨xStar, hxStar_UR.1, yStar, hyStar_VR.1,
    fun x hx y hy ↦ (hright_global y hy).trans (hleft_global x hx)⟩

/-- **Unique coercive saddle-point existence on reflexive normed spaces**: adding strict
convexity of `L · y` on `U` and strict concavity of `L x ·` on `V` to
`exists_isSaddlePointOn_of_coercive` yields a unique feasible saddle point
`(xStar, yStar) ∈ U × V`. -/
theorem existsUnique_isSaddlePointOn_of_coercive
    {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {V : Set F} {L : E → F → ℝ} {x₀ : E} {y₀ : F}
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F))
    (hU_closed : IsClosed U) (hV_closed : IsClosed V)
    (hlsc : ∀ y ∈ V, LowerSemicontinuousOn (fun x ↦ L x y) U)
    (hsconv : ∀ y ∈ V, StrictConvexOn ℝ U (fun x ↦ L x y))
    (husc : ∀ x ∈ U, UpperSemicontinuousOn (fun y ↦ L x y) V)
    (hsconc : ∀ x ∈ U, StrictConcaveOn ℝ V (fun y ↦ L x y))
    (hx₀ : x₀ ∈ U) (hy₀ : y₀ ∈ V)
    (hcoerc_x : Filter.Tendsto (fun x ↦ L x y₀)
      (Bornology.cobounded E ⊓ Filter.principal U) Filter.atTop)
    (hcoerc_y : Filter.Tendsto (fun y ↦ -L x₀ y)
      (Bornology.cobounded F ⊓ Filter.principal V) Filter.atTop) :
    ∃! p : E × F, p.1 ∈ U ∧ p.2 ∈ V ∧ IsSaddlePointOn U V L p.1 p.2 := by
  obtain ⟨xStar, hxStar, yStar, hyStar, hsaddle⟩ :=
    exists_isSaddlePointOn_of_coercive hE hF hU_closed hV_closed hlsc
      (fun y hy ↦ (hsconv y hy).convexOn) husc (fun x hx ↦ (hsconc x hx).concaveOn)
      hx₀ hy₀ hcoerc_x hcoerc_y
  refine ⟨(xStar, yStar), ⟨hxStar, hyStar, hsaddle⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  obtain ⟨hx_eq, hy_eq⟩ := eq_of_isSaddlePointOn_strictConvexOn_strictConcaveOn
    hx hy hxStar hyStar hxy hsaddle (hsconv y hy) (hsconc x hx)
  exact Prod.ext hx_eq hy_eq

end CoerciveSaddle

/-! ### Infinite-dimensional and non-coercive sharpness witnesses -/

section Witnesses

private lemma ereal_iInf_univ_eq {g : ℝ → ℝ} {a : ℝ}
    (hbdd : ∀ x, a ≤ g x) (hnear : ∀ r, a < r → ∃ x, g x ≤ r) :
    (⨅ x ∈ (Set.univ : Set ℝ), (g x : EReal)) = (a : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun x _ ↦ EReal.coe_le_coe_iff.mpr (hbdd x))
  rw [← EReal.le_of_forall_lt_iff_le]
  intro r hr
  obtain ⟨x, hx⟩ := hnear r (EReal.coe_lt_coe_iff.mp hr)
  exact (iInf₂_le x (mem_univ x)).trans (EReal.coe_le_coe_iff.mpr hx)

private lemma ereal_iSup_univ_eq {g : ℝ → ℝ} {b : ℝ}
    (hbdd : ∀ x, g x ≤ b) (hnear : ∀ r, r < b → ∃ x, r ≤ g x) :
    (⨆ x ∈ (Set.univ : Set ℝ), (g x : EReal)) = (b : EReal) := by
  refine le_antisymm (iSup₂_le fun x _ ↦ EReal.coe_le_coe_iff.mpr (hbdd x)) ?_
  rw [← EReal.ge_of_forall_gt_iff_ge]
  intro r hr
  obtain ⟨x, hx⟩ := hnear r (EReal.coe_lt_coe_iff.mp hr)
  exact (EReal.coe_le_coe_iff.mpr hx).trans (le_iSup₂_of_le x (mem_univ x) le_rfl)

/-- Non-vacuity witness on the infinite-dimensional real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`:
`lp (fun _ : ℕ ↦ ℝ) 2` is not finite-dimensional and is reflexive, the quadratic saddle kernel
`L u v := ‖u‖ ^ 2 - ‖v‖ ^ 2` satisfies every hypothesis of
`existsUnique_isSaddlePointOn_of_coercive` on `Set.univ ×ˢ Set.univ`, and its unique saddle point
is `(0, 0)`. -/
theorem existsUnique_isSaddlePointOn_lp2_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let L : H → H → ℝ := fun u v ↦ ‖u‖ ^ 2 - ‖v‖ ^ 2
    ¬ FiniteDimensional ℝ H ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) ∧
      (∃! p : H × H, p.1 ∈ Set.univ ∧ p.2 ∈ Set.univ ∧
        IsSaddlePointOn Set.univ Set.univ L p.1 p.2) ∧
      IsSaddlePointOn Set.univ Set.univ L 0 0 ∧
      (∀ u v : H, IsSaddlePointOn Set.univ Set.univ L u v → u = 0 ∧ v = 0) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let L : H → H → ℝ := fun u v ↦ ‖u‖ ^ 2 - ‖v‖ ^ 2
  have hnot_fin : ¬ FiniteDimensional ℝ H := by
    intro hfin
    have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single 2 n (1 : ℝ)) := by
      rw [linearIndependent_iff']
      intro s g hg i hi
      have hcoord := congrArg (fun f : H ↦ f i) hg
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, FunLike.coe_zero, Pi.zero_apply] at hcoord
      have hsum : ∑ j ∈ s, g j * (lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ)) i = g i := by
        rw [Finset.sum_eq_single i]
        · simp [lp.single_apply]
        · intro j _ hj; simp [lp.single_apply, hj.symm]
        · intro hnot; exact False.elim (hnot hi)
      rwa [hsum] at hcoord
    exact hli.finite.false
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hsconv_norm_sq : StrictConvexOn ℝ Set.univ (fun u : H ↦ ‖u‖ ^ 2) := by
    have hstrong : StrongConvexOn Set.univ 2 (fun u : H ↦ ‖u‖ ^ 2) := by
      rw [strongConvexOn_iff_convex]
      have hzero : (fun u : H ↦ ‖u‖ ^ 2 - (2 : ℝ) / 2 * ‖u‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
        ext u; ring
      rw [hzero]
      exact convexOn_const 0 convex_univ
    exact hstrong.strictConvexOn (by norm_num)
  have hsconv_L : ∀ v ∈ (Set.univ : Set H), StrictConvexOn ℝ Set.univ (fun u ↦ L u v) := by
    refine fun v _ ↦ ⟨convex_univ, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
    have h := hsconv_norm_sq.2 hx hy hne ha hb hab
    have hsum : a * ‖v‖ ^ 2 + b * ‖v‖ ^ 2 = ‖v‖ ^ 2 := by rw [← add_mul, hab, one_mul]
    simp only [L, smul_eq_mul] at h ⊢
    linarith
  have hsconc_L : ∀ u ∈ (Set.univ : Set H), StrictConcaveOn ℝ Set.univ (fun v ↦ L u v) := by
    refine fun u _ ↦ ⟨convex_univ, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
    have h := hsconv_norm_sq.2 hx hy hne ha hb hab
    have hsum : a * ‖u‖ ^ 2 + b * ‖u‖ ^ 2 = ‖u‖ ^ 2 := by rw [← add_mul, hab, one_mul]
    simp only [L, smul_eq_mul] at h ⊢
    linarith
  have hlsc_L : ∀ v ∈ (Set.univ : Set H), LowerSemicontinuousOn (fun u ↦ L u v) Set.univ :=
    fun v _ ↦
      (by fun_prop : Continuous fun u : H ↦ ‖u‖ ^ 2 - ‖v‖ ^ 2).continuousOn.lowerSemicontinuousOn
  have husc_L : ∀ u ∈ (Set.univ : Set H), UpperSemicontinuousOn (fun v ↦ L u v) Set.univ :=
    fun u _ ↦
      (by fun_prop : Continuous fun v : H ↦ ‖u‖ ^ 2 - ‖v‖ ^ 2).continuousOn.upperSemicontinuousOn
  have hpow2 : Filter.Tendsto (fun r : ℝ ↦ r ^ 2) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hcoerc_x : Filter.Tendsto (fun u : H ↦ L u 0)
      (Bornology.cobounded H ⊓ Filter.principal Set.univ) Filter.atTop := by
    simpa [L, Filter.inf_principal, Function.comp_def] using
      hpow2.comp (tendsto_norm_cobounded_atTop (E := H))
  have hcoerc_y : Filter.Tendsto (fun v : H ↦ -L 0 v)
      (Bornology.cobounded H ⊓ Filter.principal Set.univ) Filter.atTop := by
    simpa [L, Filter.inf_principal, Function.comp_def] using
      hpow2.comp (tendsto_norm_cobounded_atTop (E := H))
  have hexuniq := existsUnique_isSaddlePointOn_of_coercive hrefl hrefl isClosed_univ isClosed_univ
    hlsc_L hsconv_L husc_L hsconc_L (mem_univ 0) (mem_univ 0) hcoerc_x hcoerc_y
  have hsaddle0 : IsSaddlePointOn Set.univ Set.univ L 0 0 := fun u _ v _ ↦ by
    have hu : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
    have hv : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
    change ‖(0 : H)‖ ^ 2 - ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 - ‖(0 : H)‖ ^ 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
      sub_zero]
    linarith
  have huniq : ∀ u v : H, IsSaddlePointOn Set.univ Set.univ L u v → u = 0 ∧ v = 0 := fun u v huv ↦
    eq_of_isSaddlePointOn_strictConvexOn_strictConcaveOn (mem_univ u) (mem_univ v)
      (mem_univ 0) (mem_univ 0) huv hsaddle0 (hsconv_L v (mem_univ v)) (hsconc_L u (mem_univ u))
  exact ⟨hnot_fin, hrefl, hexuniq, hsaddle0, huniq⟩

/-- Non-coercive duality gap counterexample: `L x y = Real.tanh (x - y)` has quasiconvex
continuous `x`-slices and quasiconcave continuous `y`-slices on `ℝ × ℝ`, yet fails coercivity,
exhibits the strict duality gap `maximinValue = -1 < 1 = minimaxValue` (both in `EReal` and in `ℝ`),
and admits no saddle point. -/
theorem tanh_sub_no_saddlePoint_witness :
    let L : ℝ → ℝ → ℝ := fun x y ↦ Real.tanh (x - y)
    (∀ y, Continuous (fun x ↦ L x y) ∧ QuasiconvexOn ℝ Set.univ (fun x ↦ L x y)) ∧
      (∀ x, Continuous (fun y ↦ L x y) ∧ QuasiconcaveOn ℝ Set.univ (fun y ↦ L x y)) ∧
      (⨆ y ∈ (Set.univ : Set ℝ), ⨅ x ∈ (Set.univ : Set ℝ), (L x y : EReal)) = (-1 : EReal) ∧
      (⨅ x ∈ (Set.univ : Set ℝ), ⨆ y ∈ (Set.univ : Set ℝ), (L x y : EReal)) = (1 : EReal) ∧
      GameTheory.maximinValue Set.univ Set.univ L = -1 ∧
      GameTheory.minimaxValue Set.univ Set.univ L = 1 ∧
      ¬ ∃ x y : ℝ, IsSaddlePointOn Set.univ Set.univ L x y := by
  let L : ℝ → ℝ → ℝ := fun x y ↦ Real.tanh (x - y)
  have htanh_mono : Monotone Real.tanh := by
    intro a b hab
    rw [Real.tanh_eq, Real.tanh_eq, div_le_div_iff₀
      (add_pos (Real.exp_pos _) (Real.exp_pos _)) (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    have hdiff : Real.exp (a - b) ≤ Real.exp (b - a) := Real.exp_le_exp.mpr (by linarith)
    have h1 : Real.exp (a - b) = Real.exp a * Real.exp (-b) := by rw [sub_eq_add_neg, Real.exp_add]
    have h2 : Real.exp (b - a) = Real.exp b * Real.exp (-a) := by rw [sub_eq_add_neg, Real.exp_add]
    have h3 : Real.exp a * Real.exp (-a) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h4 : Real.exp b * Real.exp (-b) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hcont_tanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun t ↦ (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) from
      funext Real.tanh_eq]
    exact Continuous.div (by fun_prop) (by fun_prop) fun t ↦
      (add_pos (Real.exp_pos t) (Real.exp_pos (-t))).ne'
  have hqconv_L : ∀ y : ℝ,
      Continuous (fun x ↦ L x y) ∧ QuasiconvexOn ℝ Set.univ (fun x ↦ L x y) := fun y ↦
    ⟨hcont_tanh.comp (continuous_id.sub continuous_const),
      Monotone.quasiconvexOn fun _ _ h ↦ htanh_mono (by linarith)⟩
  have hqconc_L : ∀ x : ℝ,
      Continuous (fun y ↦ L x y) ∧ QuasiconcaveOn ℝ Set.univ (fun y ↦ L x y) := fun x ↦
    ⟨hcont_tanh.comp (continuous_const.sub continuous_id),
      Antitone.quasiconcaveOn fun _ _ h ↦ htanh_mono (by linarith)⟩
  have himg_x : ∀ y : ℝ, (fun x ↦ L x y) '' Set.univ = Set.Ioo (-1 : ℝ) 1 := fun y ↦ by
    ext r
    refine ⟨fun ⟨x, _, e⟩ ↦ e ▸ ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩,
      fun hr ↦ ⟨Real.artanh r + y, mem_univ _, by simpa [L] using Real.tanh_artanh hr⟩⟩
  have himg_y : ∀ x : ℝ, (fun y ↦ L x y) '' Set.univ = Set.Ioo (-1 : ℝ) 1 := fun x ↦ by
    ext r
    refine ⟨fun ⟨y, _, e⟩ ↦ e ▸ ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩,
      fun hr ↦ ⟨x - Real.artanh r, mem_univ _, by simpa [L] using Real.tanh_artanh hr⟩⟩
  have hmaximin : GameTheory.maximinValue Set.univ Set.univ L = -1 := by
    rw [GameTheory.maximinValue_def]
    have hinf_real : ∀ y : ℝ, sInf ((fun x ↦ L x y) '' Set.univ) = -1 := fun y ↦ by
      rw [himg_x y, csInf_Ioo (by norm_num)]
    simp_rw [hinf_real]
    simp
  have hminimax : GameTheory.minimaxValue Set.univ Set.univ L = 1 := by
    rw [GameTheory.minimaxValue_def]
    have hsup_real : ∀ x : ℝ, sSup ((fun y ↦ L x y) '' Set.univ) = 1 := fun x ↦ by
      rw [himg_y x, csSup_Ioo (by norm_num)]
    simp_rw [hsup_real]
    simp
  have hinf_ereal : ∀ y : ℝ, (⨅ x ∈ (Set.univ : Set ℝ), (L x y : EReal)) = (-1 : EReal) :=
    fun y ↦ ereal_iInf_univ_eq (fun x ↦ (Real.neg_one_lt_tanh _).le) fun r hr ↦ by
      by_cases hr1 : r < 1
      · obtain ⟨x, -, hx⟩ := (himg_x y).symm.subset ⟨hr, hr1⟩; exact ⟨x, hx.le⟩
      · exact ⟨y, le_trans (by simp [L]) (le_of_not_gt hr1)⟩
  have hsup_ereal : ∀ x : ℝ, (⨆ y ∈ (Set.univ : Set ℝ), (L x y : EReal)) = (1 : EReal) :=
    fun x ↦ ereal_iSup_univ_eq (fun y ↦ (Real.tanh_lt_one _).le) fun r hr ↦ by
      by_cases hr1 : -1 < r
      · obtain ⟨y, -, hy⟩ := (himg_y x).symm.subset ⟨hr1, hr⟩; exact ⟨y, hy.ge⟩
      · exact ⟨x, le_trans (le_of_not_gt hr1) (by simp [L])⟩
  have hSI_ereal : (⨆ y ∈ (Set.univ : Set ℝ), ⨅ x ∈ (Set.univ : Set ℝ), (L x y : EReal)) =
      (-1 : EReal) := by
    simp_rw [hinf_ereal]
    simp
  have hIS_ereal : (⨅ x ∈ (Set.univ : Set ℝ), ⨆ y ∈ (Set.univ : Set ℝ), (L x y : EReal)) =
      (1 : EReal) := by
    simp_rw [hsup_ereal]
    simp
  have hno_saddle : ¬ ∃ x y : ℝ, IsSaddlePointOn Set.univ Set.univ L x y := by
    rintro ⟨x, y, hxy⟩
    obtain ⟨h1, h2⟩ :=
      iSup₂_iInf₂_eq_iInf₂_iSup₂_of_isSaddlePointOn (mem_univ x) (mem_univ y) hxy
    have hgap : ((-1 : ℝ) : EReal) = ((1 : ℝ) : EReal) := by
      simpa using hSI_ereal.symm.trans (h1.trans (h2.trans hIS_ereal))
    exact absurd (EReal.coe_eq_coe_iff.mp hgap) (by norm_num)
  exact ⟨hqconv_L, hqconc_L, hSI_ereal, hIS_ereal, hmaximin, hminimax, hno_saddle⟩

/-- Zero-gap no-saddle counterexample: `L x y = Real.exp x - Real.exp (-y)` has continuous
strictly convex `x`-slices and continuous strictly concave `y`-slices on `ℝ × ℝ`, satisfies
strong minimax equality `0 = 0` in both `EReal` and `ℝ`, yet admits no saddle point because
coercivity fails. -/
theorem exp_sub_exp_neg_zero_gap_no_saddlePoint_witness :
    let L : ℝ → ℝ → ℝ := fun x y ↦ Real.exp x - Real.exp (-y)
    (∀ y, Continuous (fun x ↦ L x y) ∧ StrictConvexOn ℝ Set.univ (fun x ↦ L x y)) ∧
      (∀ x, Continuous (fun y ↦ L x y) ∧ StrictConcaveOn ℝ Set.univ (fun y ↦ L x y)) ∧
      (⨆ y ∈ (Set.univ : Set ℝ), ⨅ x ∈ (Set.univ : Set ℝ), (L x y : EReal)) = (0 : EReal) ∧
      (⨅ x ∈ (Set.univ : Set ℝ), ⨆ y ∈ (Set.univ : Set ℝ), (L x y : EReal)) = (0 : EReal) ∧
      GameTheory.maximinValue Set.univ Set.univ L = 0 ∧
      GameTheory.minimaxValue Set.univ Set.univ L = 0 ∧
      ¬ ∃ x y : ℝ, IsSaddlePointOn Set.univ Set.univ L x y := by
  let L : ℝ → ℝ → ℝ := fun x y ↦ Real.exp x - Real.exp (-y)
  have hsconv_L : ∀ y : ℝ, Continuous (fun x ↦ L x y) ∧
      StrictConvexOn ℝ Set.univ (fun x ↦ L x y) := by
    refine fun y ↦ ⟨by fun_prop, ⟨convex_univ, fun x₁ _ x₂ _ hne a b ha hb hab ↦ ?_⟩⟩
    have h := strictConvexOn_exp.2 (mem_univ x₁) (mem_univ x₂) hne ha hb hab
    have hsum : a * Real.exp (-y) + b * Real.exp (-y) = Real.exp (-y) := by
      rw [← add_mul, hab, one_mul]
    simp only [L, smul_eq_mul] at h ⊢
    linarith
  have hsconc_L : ∀ x : ℝ, Continuous (fun y ↦ L x y) ∧
      StrictConcaveOn ℝ Set.univ (fun y ↦ L x y) := by
    refine fun x ↦ ⟨by fun_prop, ⟨convex_univ, fun y₁ _ y₂ _ hne a b ha hb hab ↦ ?_⟩⟩
    have h := strictConvexOn_exp.2 (mem_univ (-y₁)) (mem_univ (-y₂))
      (fun hneg ↦ hne (neg_inj.mp hneg)) ha hb hab
    have heq : a • (-y₁) + b • (-y₂) = -(a • y₁ + b • y₂) := by simp only [smul_eq_mul]; ring
    rw [heq] at h
    have hsum : a * Real.exp x + b * Real.exp x = Real.exp x := by rw [← add_mul, hab, one_mul]
    simp only [L, smul_eq_mul] at h ⊢
    linarith
  have himg_x : ∀ y : ℝ, (fun x ↦ L x y) '' Set.univ = Set.Ioi (-Real.exp (-y)) := fun y ↦ by
    ext r
    refine ⟨fun ⟨x, _, e⟩ ↦ e ▸ by simp only [L, mem_Ioi]; linarith [Real.exp_pos x], fun hr ↦ ?_⟩
    have hpos : 0 < r + Real.exp (-y) := by rw [mem_Ioi] at hr; linarith
    obtain ⟨x, hx⟩ := Real.range_exp.symm.subset hpos
    exact ⟨x, mem_univ _, by simp [L, hx]⟩
  have himg_y : ∀ x : ℝ, (fun y ↦ L x y) '' Set.univ = Set.Iio (Real.exp x) := fun x ↦ by
    ext r
    refine ⟨fun ⟨y, _, e⟩ ↦ e ▸ by simp only [L, mem_Iio]; linarith [Real.exp_pos (-y)], ?_⟩
    intro hr
    have hpos : 0 < Real.exp x - r := by rw [mem_Iio] at hr; linarith
    obtain ⟨t, ht⟩ := Real.range_exp.symm.subset hpos
    exact ⟨-t, mem_univ _, by simp [L, ht]⟩
  have himg_neg_exp : (fun y : ℝ ↦ -Real.exp (-y)) '' Set.univ = Set.Iio 0 := by
    ext r
    refine ⟨fun ⟨y, _, e⟩ ↦ e ▸ by simpa using Real.exp_pos (-y), fun hr ↦ ?_⟩
    obtain ⟨t, ht⟩ := Real.range_exp.symm.subset (by rw [mem_Iio] at hr; linarith : 0 < -r)
    exact ⟨-t, mem_univ _, by simp [ht]⟩
  have himg_exp : (fun x : ℝ ↦ Real.exp x) '' Set.univ = Set.Ioi 0 := by simp [Real.range_exp]
  have hmaximin : GameTheory.maximinValue Set.univ Set.univ L = 0 := by
    rw [GameTheory.maximinValue_def]
    have hinf_y : ∀ y : ℝ, sInf ((fun x ↦ L x y) '' Set.univ) = -Real.exp (-y) := fun y ↦ by
      rw [himg_x y, csInf_Ioi]
    simp_rw [hinf_y]
    rw [himg_neg_exp, csSup_Iio]
  have hminimax : GameTheory.minimaxValue Set.univ Set.univ L = 0 := by
    rw [GameTheory.minimaxValue_def]
    have hsup_x : ∀ x : ℝ, sSup ((fun y ↦ L x y) '' Set.univ) = Real.exp x := fun x ↦ by
      rw [himg_y x, csSup_Iio]
    simp_rw [hsup_x]
    rw [himg_exp, csInf_Ioi]
  have hinf_ereal : ∀ y : ℝ,
      (⨅ x ∈ (Set.univ : Set ℝ), (L x y : EReal)) = (-Real.exp (-y) : EReal) := fun y ↦
    ereal_iInf_univ_eq (fun x ↦ by simp only [L]; linarith [Real.exp_pos x]) fun r hr ↦
      let ⟨x, _, hx⟩ := (himg_x y).symm.subset hr
      ⟨x, hx.le⟩
  have hsup_ereal : ∀ x : ℝ,
      (⨆ y ∈ (Set.univ : Set ℝ), (L x y : EReal)) = (Real.exp x : EReal) := fun x ↦
    ereal_iSup_univ_eq (fun y ↦ by simp only [L]; linarith [Real.exp_pos (-y)]) fun r hr ↦
      let ⟨y, _, hy⟩ := (himg_y x).symm.subset hr
      ⟨y, hy.ge⟩
  have hSI_ereal : (⨆ y ∈ (Set.univ : Set ℝ), ⨅ x ∈ (Set.univ : Set ℝ), (L x y : EReal)) =
      (0 : EReal) := by
    simp_rw [hinf_ereal]
    exact ereal_iSup_univ_eq (fun y ↦ by linarith [Real.exp_pos (-y)]) fun r hr ↦
      let ⟨y, _, hy⟩ := himg_neg_exp.symm.subset hr
      ⟨y, hy.ge⟩
  have hIS_ereal : (⨅ x ∈ (Set.univ : Set ℝ), ⨆ y ∈ (Set.univ : Set ℝ), (L x y : EReal)) =
      (0 : EReal) := by
    simp_rw [hsup_ereal]
    exact ereal_iInf_univ_eq (fun x ↦ (Real.exp_pos x).le) fun r hr ↦
      let ⟨x, _, hx⟩ := himg_exp.symm.subset hr
      ⟨x, hx.le⟩
  have hno_saddle : ¬ ∃ x y : ℝ, IsSaddlePointOn Set.univ Set.univ L x y := by
    rintro ⟨x, y, hxy⟩
    have hexp : Real.exp x ≤ Real.exp (x - 1) := by
      simpa [L] using hxy (x - 1) (mem_univ _) y (mem_univ _)
    exact (Real.exp_lt_exp.mpr (sub_one_lt x)).not_ge hexp
  exact ⟨hsconv_L, hsconc_L, hSI_ereal, hIS_ereal, hmaximin, hminimax, hno_saddle⟩

end Witnesses

end Optimization
