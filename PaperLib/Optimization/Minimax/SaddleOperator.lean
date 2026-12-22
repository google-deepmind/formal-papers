/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Compression.Cocoercive
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.SaddlePoint

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Convex.Jensen

/-!
# Product Hilbert Projections and Smooth Saddle-Point Variational Operators

Coordinatewise splitting of Hilbert metric projections onto product (`WithLp 2 (E₁ × E₂)`) and
finite $\ell^2$-product (`PiLp 2 E`) convex sets, variational-inequality formulation and sharp
block-Lipschitz estimates for smooth convex-concave saddle-point operators
`Optimization.saddleGradOp`, ergodic Cesàro averages with Jensen saddle-gap bounds, and the
perturbed proximal-point three-point norm identity.

## Main declarations

- **Product and `PiLp 2` Hilbert projection splitting (`Optimization`)**:
  `prodSetLp`, `prodSetLp_def`, `mem_prodSetLp_iff`, `nonempty_prodSetLp`, `isClosed_prodSetLp`,
  `isComplete_prodSetLp`, `convex_prodSetLp`, `hilbertProjection_prodSetLp`,
  `hilbertProjection_prodSetLp_fst`, `hilbertProjection_prodSetLp_snd`, `piSetLp`, `piSetLp_def`,
  `mem_piSetLp_iff`, `nonempty_piSetLp`, `isClosed_piSetLp`, `isComplete_piSetLp`,
  `convex_piSetLp`, `hilbertProjection_piSetLp`, `hilbertProjection_piSetLp_apply`.
- **Smooth convex-concave saddle-point operator (`Optimization`)**:
  `isSaddlePointOn_iff_isVariationalInequalitySol`, `isMonotoneOperatorOn_saddleGradOp`,
  `saddleBlockLipConst`, `saddleBlockLipConst_def`, `saddleBlockLipConst_nonneg`,
  `norm_saddleGradOp_sub_le`, `norm_saddleGradOp_sub_le_global`,
  `saddle_gap_le_inner_saddleGradOp`, `ergodicAvg`, `ergodicAvg_def`, `ergodicAvg_mem_convex`,
  `ergodicAvg_prod_fst`, `ergodicAvg_prod_snd`, `tendsto_ergodicAvg_of_tendsto`,
  `saddle_gap_ergodicAvg_le`.
- **Perturbed proximal-point identity (`Optimization`)**: `norm_sub_sq_eq_of_prox_perturbation`.

## References

* Yi Huang, Ziyang Meng, Jian Sun, Wei Ren, *A Unified Distributed Method for Constrained
  Networked Optimization via Saddle-Point Dynamics*, arXiv:2307.07318 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Product and `PiLp 2` Hilbert Projection Splitting -/

section ProductProjection
section ProdSet
variable {E₁ E₂ : Type*}

/-- Product feasible set `K₁ × K₂` inside the $\ell^2$-product `WithLp 2 (E₁ × E₂)`. -/
def prodSetLp (K₁ : Set E₁) (K₂ : Set E₂) : Set (WithLp 2 (E₁ × E₂)) :=
  {z | z.fst ∈ K₁ ∧ z.snd ∈ K₂}

/-- Definitional unfolding of `Optimization.prodSetLp`. -/
theorem prodSetLp_def (K₁ : Set E₁) (K₂ : Set E₂) :
    prodSetLp K₁ K₂ = {z : WithLp 2 (E₁ × E₂) | z.fst ∈ K₁ ∧ z.snd ∈ K₂} := rfl

@[simp, grind =] theorem mem_prodSetLp_iff {K₁ : Set E₁} {K₂ : Set E₂} {z : WithLp 2 (E₁ × E₂)} :
    z ∈ prodSetLp K₁ K₂ ↔ z.fst ∈ K₁ ∧ z.snd ∈ K₂ := Iff.rfl

/-- Nonemptiness of `Optimization.prodSetLp` when both factor sets are nonempty. -/
theorem nonempty_prodSetLp {K₁ : Set E₁} {K₂ : Set E₂}
    (hne₁ : K₁.Nonempty) (hne₂ : K₂.Nonempty) : (prodSetLp K₁ K₂).Nonempty :=
  ⟨WithLp.toLp 2 (hne₁.some, hne₂.some), hne₁.some_mem, hne₂.some_mem⟩

/-- Closedness of `Optimization.prodSetLp` when both factor sets are closed. -/
theorem isClosed_prodSetLp [TopologicalSpace E₁] [TopologicalSpace E₂]
    {K₁ : Set E₁} {K₂ : Set E₂} (hcl₁ : IsClosed K₁) (hcl₂ : IsClosed K₂) :
    IsClosed (prodSetLp K₁ K₂) := by
  have heq : prodSetLp K₁ K₂ =
      ((fun z : WithLp 2 (E₁ × E₂) ↦ z.fst) ⁻¹' K₁) ∩
        ((fun z : WithLp 2 (E₁ × E₂) ↦ z.snd) ⁻¹' K₂) := by ext z; simp
  rw [heq]
  have hc := WithLp.prod_continuous_ofLp 2 E₁ E₂
  exact (hcl₁.preimage (continuous_fst.comp hc)).inter (hcl₂.preimage (continuous_snd.comp hc))

/-- Completeness of `Optimization.prodSetLp` when both factor sets are complete. -/
theorem isComplete_prodSetLp [UniformSpace E₁] [UniformSpace E₂]
    {K₁ : Set E₁} {K₂ : Set E₂} (hcomp₁ : IsComplete K₁) (hcomp₂ : IsComplete K₂) :
    IsComplete (prodSetLp K₁ K₂) := by
  intro l hl hle
  have hl₁ := hl.map (uniformContinuous_fst.comp (WithLp.prod_uniformContinuous_ofLp 2 E₁ E₂))
  have hl₂ := hl.map (uniformContinuous_snd.comp (WithLp.prod_uniformContinuous_ofLp 2 E₁ E₂))
  obtain ⟨x₁, hx₁, h₁⟩ := hcomp₁ _ hl₁ fun _ hs ↦ hle fun _ hz ↦ hs hz.1
  obtain ⟨x₂, hx₂, h₂⟩ := hcomp₂ _ hl₂ fun _ hs ↦ hle fun _ hz ↦ hs hz.2
  refine ⟨WithLp.toLp 2 (x₁, x₂), ⟨hx₁, hx₂⟩, ?_⟩
  have hprod : l.map (WithLp.ofLp : WithLp 2 (E₁ × E₂) → E₁ × E₂) ≤ 𝓝 (x₁, x₂) := by
    rw [nhds_prod_eq, le_prod]; exact ⟨h₁, h₂⟩
  have htend : Tendsto (WithLp.toLp 2 : E₁ × E₂ → WithLp 2 (E₁ × E₂))
      (𝓝 (x₁, x₂)) (𝓝 (WithLp.toLp 2 (x₁, x₂))) :=
    (WithLp.prod_continuous_toLp 2 E₁ E₂).continuousAt
  exact le_trans (le_of_eq (by simp only [Function.comp_def, WithLp.toLp_ofLp, Filter.map_id']))
    (htend.comp hprod)

/-- Convexity of `Optimization.prodSetLp` over `ℝ` when both factor sets are convex. -/
theorem convex_prodSetLp [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {K₁ : Set E₁} {K₂ : Set E₂} (hconv₁ : Convex ℝ K₁) (hconv₂ : Convex ℝ K₂) :
    Convex ℝ (prodSetLp K₁ K₂) :=
  fun _ hx _ hy _ _ ha hb hab ↦ ⟨hconv₁ hx.1 hy.1 ha hb hab, hconv₂ hx.2 hy.2 ha hb hab⟩

/-- Coordinatewise splitting of `GameTheory.hilbertProjection` onto `Optimization.prodSetLp`. -/
theorem hilbertProjection_prodSetLp
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {K₁ : Set E₁} {K₂ : Set E₂}
    (hne₁ : K₁.Nonempty) (hcomp₁ : IsComplete K₁) (hconv₁ : Convex ℝ K₁)
    (hne₂ : K₂.Nonempty) (hcomp₂ : IsComplete K₂) (hconv₂ : Convex ℝ K₂)
    (z : WithLp 2 (E₁ × E₂)) :
    GameTheory.hilbertProjection (prodSetLp K₁ K₂)
        (nonempty_prodSetLp hne₁ hne₂) (isComplete_prodSetLp hcomp₁ hcomp₂)
        (convex_prodSetLp hconv₁ hconv₂) z =
      WithLp.toLp 2 (GameTheory.hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z.fst,
        GameTheory.hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z.snd) := by
  symm; rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨⟨GameTheory.hilbertProjection_mem K₁ hne₁ hcomp₁ hconv₁ z.fst,
      GameTheory.hilbertProjection_mem K₂ hne₂ hcomp₂ hconv₂ z.snd⟩, fun y hy ↦ ?_⟩
  rw [WithLp.prod_inner_apply]
  have h₁ := GameTheory.inner_hilbertProjection_le_zero hne₁ hcomp₁ hconv₁ z.fst hy.1
  have h₂ := GameTheory.inner_hilbertProjection_le_zero hne₂ hcomp₂ hconv₂ z.snd hy.2
  change ⟪z.fst - GameTheory.hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z.fst,
      y.fst - GameTheory.hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z.fst⟫_ℝ +
    ⟪z.snd - GameTheory.hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z.snd,
      y.snd - GameTheory.hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z.snd⟫_ℝ ≤ 0
  linarith

@[simp]
theorem hilbertProjection_prodSetLp_fst
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {K₁ : Set E₁} {K₂ : Set E₂}
    (hne₁ : K₁.Nonempty) (hcomp₁ : IsComplete K₁) (hconv₁ : Convex ℝ K₁)
    (hne₂ : K₂.Nonempty) (hcomp₂ : IsComplete K₂) (hconv₂ : Convex ℝ K₂)
    (z : WithLp 2 (E₁ × E₂)) :
    (GameTheory.hilbertProjection (prodSetLp K₁ K₂) (nonempty_prodSetLp hne₁ hne₂)
        (isComplete_prodSetLp hcomp₁ hcomp₂) (convex_prodSetLp hconv₁ hconv₂) z).fst =
      GameTheory.hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z.fst := by
  rw [hilbertProjection_prodSetLp hne₁ hcomp₁ hconv₁ hne₂ hcomp₂ hconv₂]; rfl

@[simp]
theorem hilbertProjection_prodSetLp_snd
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {K₁ : Set E₁} {K₂ : Set E₂}
    (hne₁ : K₁.Nonempty) (hcomp₁ : IsComplete K₁) (hconv₁ : Convex ℝ K₁)
    (hne₂ : K₂.Nonempty) (hcomp₂ : IsComplete K₂) (hconv₂ : Convex ℝ K₂)
    (z : WithLp 2 (E₁ × E₂)) :
    (GameTheory.hilbertProjection (prodSetLp K₁ K₂) (nonempty_prodSetLp hne₁ hne₂)
        (isComplete_prodSetLp hcomp₁ hcomp₂) (convex_prodSetLp hconv₁ hconv₂) z).snd =
      GameTheory.hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z.snd := by
  rw [hilbertProjection_prodSetLp hne₁ hcomp₁ hconv₁ hne₂ hcomp₂ hconv₂]; rfl

end ProdSet

section PiSet

section PiSetCore
variable {ι : Type*} (E : ι → Type*)

/-- Coordinatewise product feasible set `{x : PiLp 2 E | ∀ i, x i ∈ K i}`. -/
def piSetLp (K : ∀ i, Set (E i)) : Set (PiLp 2 E) := {x | ∀ i, x i ∈ K i}

/-- Definitional unfolding of `Optimization.piSetLp`. -/
theorem piSetLp_def (K : ∀ i, Set (E i)) :
    piSetLp E K = {x : PiLp 2 E | ∀ i, x i ∈ K i} := rfl

variable {E}

@[simp, grind =]
theorem mem_piSetLp_iff {K : ∀ i, Set (E i)} {x : PiLp 2 E} :
    x ∈ piSetLp E K ↔ ∀ i, x i ∈ K i := Iff.rfl

/-- Nonemptiness of `Optimization.piSetLp` when every factor `K i` is nonempty. -/
theorem nonempty_piSetLp {K : ∀ i, Set (E i)} (hne : ∀ i, (K i).Nonempty) :
    (piSetLp E K).Nonempty :=
  ⟨WithLp.toLp 2 (fun i ↦ (hne i).some), fun i ↦ (hne i).some_mem⟩

/-- Convexity of `Optimization.piSetLp` over `ℝ` when every factor `K i` is convex. -/
theorem convex_piSetLp [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {K : ∀ i, Set (E i)} (hconv : ∀ i, Convex ℝ (K i)) : Convex ℝ (piSetLp E K) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ hconv i (hx i) (hy i) ha hb hab

end PiSetCore

section PiSetTop
variable {ι : Type*} {E : ι → Type*}

/-- Closedness of `Optimization.piSetLp` when every factor `K i` is closed. -/
theorem isClosed_piSetLp [∀ i, TopologicalSpace (E i)] {K : ∀ i, Set (E i)}
    (hcl : ∀ i, IsClosed (K i)) : IsClosed (piSetLp E K) := by
  rw [show piSetLp E K = ⋂ i, (fun x : PiLp 2 E ↦ x i) ⁻¹' K i by ext; simp]
  exact isClosed_iInter fun i ↦ (hcl i).preimage (PiLp.continuous_apply 2 E i)

/-- Completeness of `Optimization.piSetLp` when every factor `K i` is complete. -/
theorem isComplete_piSetLp [∀ i, UniformSpace (E i)] {K : ∀ i, Set (E i)}
    (hcomp : ∀ i, IsComplete (K i)) : IsComplete (piSetLp E K) := by
  intro l hl hle
  have hl_c : ∀ i, Cauchy (l.map fun x : PiLp 2 E ↦ x i) := fun i ↦
    hl.map ((Pi.uniformContinuous_proj E i).comp (PiLp.uniformContinuous_ofLp 2 E))
  choose x hx hlim using fun i ↦ hcomp i _ (hl_c i) fun _ hs ↦ hle fun _ hx' ↦ hs (hx' i)
  refine ⟨WithLp.toLp 2 x, hx, ?_⟩
  have hle_pi : l.map (WithLp.ofLp : PiLp 2 E → ∀ i, E i) ≤ 𝓝 x := by
    rw [nhds_pi, le_pi]; exact hlim
  have htend : Tendsto (WithLp.toLp 2 : (∀ i, E i) → PiLp 2 E) (𝓝 x) (𝓝 (WithLp.toLp 2 x)) :=
    (PiLp.continuous_toLp 2 E).continuousAt
  exact le_trans (le_of_eq (by simp only [Function.comp_def, WithLp.toLp_ofLp, Filter.map_id']))
    (htend.comp hle_pi)

end PiSetTop

section PiSetInner
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Coordinatewise splitting of `GameTheory.hilbertProjection` onto `Optimization.piSetLp`. -/
theorem hilbertProjection_piSetLp {K : ∀ i, Set (E i)}
    (hne : ∀ i, (K i).Nonempty) (hcomp : ∀ i, IsComplete (K i))
    (hconv : ∀ i, Convex ℝ (K i)) (x : PiLp 2 E) :
    GameTheory.hilbertProjection (piSetLp E K) (nonempty_piSetLp hne)
        (isComplete_piSetLp hcomp) (convex_piSetLp hconv) x =
      WithLp.toLp 2 (fun i ↦
        GameTheory.hilbertProjection (K i) (hne i) (hcomp i) (hconv i) (x i)) := by
  symm; rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨fun i ↦ GameTheory.hilbertProjection_mem (K i) (hne i) (hcomp i) (hconv i) (x i),
    fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]
  exact Finset.sum_nonpos fun i _ ↦
    GameTheory.inner_hilbertProjection_le_zero (hne i) (hcomp i) (hconv i) (x i) (hy i)

@[simp]
theorem hilbertProjection_piSetLp_apply {K : ∀ i, Set (E i)}
    (hne : ∀ i, (K i).Nonempty) (hcomp : ∀ i, IsComplete (K i))
    (hconv : ∀ i, Convex ℝ (K i)) (x : PiLp 2 E) (i : ι) :
    GameTheory.hilbertProjection (piSetLp E K) (nonempty_piSetLp hne)
        (isComplete_piSetLp hcomp) (convex_piSetLp hconv) x i =
      GameTheory.hilbertProjection (K i) (hne i) (hcomp i) (hconv i) (x i) := by
  rw [hilbertProjection_piSetLp hne hcomp hconv]

end PiSetInner

end PiSet

end ProductProjection

/-! ### Smooth Convex-Concave Saddle-Point Operators on `WithLp 2 (E₁ × E₂)` -/

section SaddleOperator

section SaddleVI
variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Pointwise saddle-gap inequality:
`f z.fst w.snd - f w.fst z.snd ≤ ⟪z - w, saddleGradOp gx gy z⟫_ℝ` for `z, w ∈ prodSetLp X Y`. -/
theorem saddle_gap_le_inner_saddleGradOp {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {z w : WithLp 2 (E₁ × E₂)}
    (hz : z ∈ prodSetLp X Y) (hw : w ∈ prodSetLp X Y)
    (hconv : ConvexOn ℝ X (fun x ↦ f x z.snd)) (hconc : ConcaveOn ℝ Y (fun y ↦ f z.fst y))
    (hdx : HasFDerivAt (fun x ↦ f x z.snd) (innerSL ℝ (gx z.fst z.snd)) z.fst)
    (hdy : HasFDerivAt (fun y ↦ f z.fst y) (innerSL ℝ (gy z.fst z.snd)) z.snd) :
    f z.fst w.snd - f w.fst z.snd ≤ ⟪z - w, saddleGradOp gx gy z⟫_ℝ := by
  have hx_sc : StrongConcaveOn X 0 (fun x ↦ -f x z.snd) := strongConcaveOn_zero.mpr hconv.neg
  have hy_sc : StrongConcaveOn Y 0 (fun y ↦ f z.fst y) := strongConcaveOn_zero.mpr hconc
  have hdx_neg : HasFDerivAt (fun x ↦ -f x z.snd) (innerSL ℝ (-gx z.fst z.snd)) z.fst := by
    convert hdx.neg using 1; ext v; simp
  have hx_b := le_add_inner_sub_half_of_strongConcaveOn hx_sc hz.1 hw.1 hdx_neg
  have hy_b := le_add_inner_sub_half_of_strongConcaveOn hy_sc hz.2 hw.2 hdy
  simp only [zero_div, zero_mul, sub_zero, inner_neg_left] at hx_b hy_b
  have h1 : f z.fst z.snd - f w.fst z.snd ≤ ⟪z.fst - w.fst, gx z.fst z.snd⟫_ℝ := by
    have hrev : w.fst - z.fst = -(z.fst - w.fst) := by abel
    rw [hrev, inner_neg_right, real_inner_comm] at hx_b; linarith
  have h2 : f z.fst w.snd - f z.fst z.snd ≤ ⟪z.snd - w.snd, -gy z.fst z.snd⟫_ℝ := by
    have hrev : w.snd - z.snd = -(z.snd - w.snd) := by abel
    rw [hrev, inner_neg_right] at hy_b
    rw [inner_neg_right, real_inner_comm (gy z.fst z.snd) (z.snd - w.snd)]; linarith
  rw [WithLp.prod_inner_apply]
  change f z.fst w.snd - f w.fst z.snd ≤
    ⟪z.fst - w.fst, (saddleGradOp gx gy z).fst⟫_ℝ + ⟪z.snd - w.snd, (saddleGradOp gx gy z).snd⟫_ℝ
  rw [saddleGradOp_fst, saddleGradOp_snd]; linarith

/-- Variational inequality characterization of convex-concave saddle points:
`(xStar, yStar) ∈ X × Y` is a saddle point of `f` on `X × Y` iff
`WithLp.toLp 2 (xStar, yStar)` solves `VI(prodSetLp X Y, saddleGradOp gx gy)`. -/
theorem isSaddlePointOn_iff_isVariationalInequalitySol
    {X : Set E₁} {Y : Set E₂} (hX : Convex ℝ X) (hY : Convex ℝ Y)
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    {xStar : E₁} {yStar : E₂} (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y))
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : HasFDerivAt (fun x ↦ f x yStar) (innerSL ℝ (gx xStar yStar)) xStar)
    (hdy : HasFDerivAt (fun y ↦ f xStar y) (innerSL ℝ (gy xStar yStar)) yStar) :
    IsSaddlePointOn X Y f xStar yStar ↔
      GameTheory.IsVariationalInequalitySol (prodSetLp X Y) (saddleGradOp gx gy)
        (WithLp.toLp 2 (xStar, yStar)) := by
  set zStar : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (xStar, yStar)
  have hzStar : zStar ∈ prodSetLp X Y := ⟨hxStar, hyStar⟩
  refine ⟨fun hsaddle ↦ ⟨hzStar, fun w hw ↦ ?_⟩, fun hvi x hx y hy ↦ ?_⟩
  · have hdx_neg : HasFDerivAt (fun x ↦ -f x yStar) (innerSL ℝ (-gx xStar yStar)) xStar := by
      convert hdx.neg using 1; ext v; simp
    have hvi_y := inner_sub_nonpos_of_isMaxOn hY (fun y hy ↦ hsaddle xStar hxStar y hy)
      hyStar hdy w.snd hw.2
    have hvi_x := inner_sub_nonpos_of_isMaxOn hX (fun x hx ↦ neg_le_neg (hsaddle x hx yStar hyStar))
      hxStar hdx_neg w.fst hw.1
    rw [WithLp.prod_inner_apply]
    change 0 ≤ ⟪(saddleGradOp gx gy zStar).fst, (w - zStar).fst⟫_ℝ +
      ⟪(saddleGradOp gx gy zStar).snd, (w - zStar).snd⟫_ℝ
    rw [saddleGradOp_fst, saddleGradOp_snd, WithLp.sub_fst, WithLp.sub_snd, inner_neg_left]
    rw [inner_neg_left] at hvi_x
    have hx_nn : 0 ≤ ⟪gx xStar yStar, w.fst - xStar⟫_ℝ := by
      change -⟪gx xStar yStar, w.fst - xStar⟫_ℝ ≤ 0 at hvi_x; linarith
    have hy_np : ⟪gy xStar yStar, w.snd - yStar⟫_ℝ ≤ 0 := hvi_y
    change 0 ≤ ⟪gx xStar yStar, w.fst - xStar⟫_ℝ + -⟪gy xStar yStar, w.snd - yStar⟫_ℝ
    linarith
  · have hw_mem : WithLp.toLp 2 (x, y) ∈ prodSetLp X Y := ⟨hx, hy⟩
    have hgap := saddle_gap_le_inner_saddleGradOp hzStar hw_mem
      (hconv yStar hyStar) (hconc xStar hxStar) hdx hdy
    have hinner := hvi.2 (WithLp.toLp 2 (x, y)) hw_mem
    have hneg : zStar - WithLp.toLp 2 (x, y) = -(WithLp.toLp 2 (x, y) - zStar) := by abel
    rw [real_inner_comm, hneg, inner_neg_right] at hgap
    change f xStar y - f x yStar ≤ -⟪saddleGradOp gx gy zStar, WithLp.toLp 2 (x, y) - zStar⟫_ℝ
      at hgap
    linarith

/-- Monotonicity of `Optimization.saddleGradOp gx gy` on `prodSetLp X Y`. -/
theorem isMonotoneOperatorOn_saddleGradOp {X : Set E₁} {Y : Set E₂}
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y))
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y) :
    GameTheory.IsMonotoneOperatorOn (prodSetLp X Y) (saddleGradOp gx gy) := by
  intro z₁ hz₁ z₂ hz₂
  have h1 := saddle_gap_le_inner_saddleGradOp hz₁ hz₂ (hconv z₁.snd hz₁.2)
    (hconc z₁.fst hz₁.1) (hdx z₁.fst hz₁.1 z₁.snd hz₁.2) (hdy z₁.fst hz₁.1 z₁.snd hz₁.2)
  have h2 := saddle_gap_le_inner_saddleGradOp hz₂ hz₁ (hconv z₂.snd hz₂.2)
    (hconc z₂.fst hz₂.1) (hdx z₂.fst hz₂.1 z₂.snd hz₂.2) (hdy z₂.fst hz₂.1 z₂.snd hz₂.2)
  have hsum : 0 ≤ ⟪z₁ - z₂, saddleGradOp gx gy z₁⟫_ℝ - ⟪z₁ - z₂, saddleGradOp gx gy z₂⟫_ℝ := by
    have hrev : z₂ - z₁ = -(z₁ - z₂) := by abel
    rw [hrev, inner_neg_left] at h2; linarith
  rw [← inner_sub_right, real_inner_comm] at hsum; exact hsum

end SaddleVI

section SaddleLipschitz
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]

/-- Sharp joint block-Lipschitz constant `2 * max (max lxx lxy) (max lyx lyy)`. -/
def saddleBlockLipConst (lxx lxy lyx lyy : ℝ) : ℝ :=
  2 * max (max lxx lxy) (max lyx lyy)

/-- Definitional unfolding of `Optimization.saddleBlockLipConst`. -/
theorem saddleBlockLipConst_def (lxx lxy lyx lyy : ℝ) :
    saddleBlockLipConst lxx lxy lyx lyy = 2 * max (max lxx lxy) (max lyx lyy) := rfl

/-- Nonnegativity of `Optimization.saddleBlockLipConst` when `0 ≤ lxx`. -/
theorem saddleBlockLipConst_nonneg {lxx lxy lyx lyy : ℝ} (hl : 0 ≤ lxx) :
    0 ≤ saddleBlockLipConst lxx lxy lyx lyy :=
  mul_nonneg (by norm_num) (le_trans hl (le_trans (le_max_left _ _) (le_max_left _ _)))

/-- Sharp block-Lipschitz bound for `Optimization.saddleGradOp` on `prodSetLp X Y`. -/
theorem norm_saddleGradOp_sub_le {X : Set E₁} {Y : Set E₂}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} {lxx lxy lyx lyy : ℝ}
    (hlxx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y, ‖gx x₁ y - gx x₂ y‖ ≤ lxx * ‖x₁ - x₂‖)
    (hlxy : ∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ‖gx x y₁ - gx x y₂‖ ≤ lxy * ‖y₁ - y₂‖)
    (hlyx : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y ∈ Y, ‖gy x₁ y - gy x₂ y‖ ≤ lyx * ‖x₁ - x₂‖)
    (hlyy : ∀ x ∈ X, ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ‖gy x y₁ - gy x y₂‖ ≤ lyy * ‖y₁ - y₂‖)
    {z₁ z₂ : WithLp 2 (E₁ × E₂)} (hz₁ : z₁ ∈ prodSetLp X Y) (hz₂ : z₂ ∈ prodSetLp X Y) :
    ‖saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂‖ ≤
      saddleBlockLipConst lxx lxy lyx lyy * ‖z₁ - z₂‖ := by
  rcases eq_or_ne z₁ z₂ with rfl | hne
  · simp
  · set M : ℝ := max (max lxx lxy) (max lyx lyy)
    have hM_nn : 0 ≤ M := by
      by_cases hdx : z₁.fst = z₂.fst
      · have hdy : z₁.snd ≠ z₂.snd := fun h ↦ hne (WithLp.ofLp_injective 2 (Prod.ext hdx h))
        have h0 := (norm_nonneg _).trans (hlxy z₁.fst hz₁.1 z₁.snd hz₁.2 z₂.snd hz₂.2)
        exact (nonneg_of_mul_nonneg_left h0 (norm_sub_pos_iff.mpr hdy)).trans
          ((le_max_right lxx lxy).trans (le_max_left _ _))
      · have h0 := (norm_nonneg _).trans (hlxx z₁.fst hz₁.1 z₂.fst hz₂.1 z₁.snd hz₁.2)
        exact (nonneg_of_mul_nonneg_left h0 (norm_sub_pos_iff.mpr hdx)).trans
          ((le_max_left lxx lxy).trans (le_max_left _ _))
    have hfst : ‖(saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂).fst‖ ≤
        M * (‖z₁.fst - z₂.fst‖ + ‖z₁.snd - z₂.snd‖) := by
      rw [WithLp.sub_fst, saddleGradOp_fst, saddleGradOp_fst]
      have htri := norm_sub_le_norm_sub_add_norm_sub (gx z₁.fst z₁.snd) (gx z₂.fst z₁.snd)
        (gx z₂.fst z₂.snd)
      have h1 := hlxx z₁.fst hz₁.1 z₂.fst hz₂.1 z₁.snd hz₁.2
      have h2 := hlxy z₂.fst hz₂.1 z₁.snd hz₁.2 z₂.snd hz₂.2
      have hm1 : lxx ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have hm2 : lxy ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      nlinarith [norm_nonneg (z₁.fst - z₂.fst), norm_nonneg (z₁.snd - z₂.snd)]
    have hsnd : ‖(saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂).snd‖ ≤
        M * (‖z₁.fst - z₂.fst‖ + ‖z₁.snd - z₂.snd‖) := by
      rw [WithLp.sub_snd, saddleGradOp_snd, saddleGradOp_snd, neg_sub_neg, norm_sub_rev]
      have htri := norm_sub_le_norm_sub_add_norm_sub (gy z₁.fst z₁.snd) (gy z₂.fst z₁.snd)
        (gy z₂.fst z₂.snd)
      have h1 := hlyx z₁.fst hz₁.1 z₂.fst hz₂.1 z₁.snd hz₁.2
      have h2 := hlyy z₂.fst hz₂.1 z₁.snd hz₁.2 z₂.snd hz₂.2
      have hm1 : lyx ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hm2 : lyy ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      nlinarith [norm_nonneg (z₁.fst - z₂.fst), norm_nonneg (z₁.snd - z₂.snd)]
    have hsq : ‖saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂‖ ^ 2 ≤
        (saddleBlockLipConst lxx lxy lyx lyy * ‖z₁ - z₂‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst,
        WithLp.sub_snd]
      have hf2 := pow_le_pow_left₀ (norm_nonneg _) hfst 2
      have hs2 := pow_le_pow_left₀ (norm_nonneg _) hsnd 2
      have hquad : (‖z₁.fst - z₂.fst‖ + ‖z₁.snd - z₂.snd‖) ^ 2 ≤
          2 * (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2) := by
        nlinarith [sq_nonneg (‖z₁.fst - z₂.fst‖ - ‖z₁.snd - z₂.snd‖)]
      have hM2 : 2 * (M * (‖z₁.fst - z₂.fst‖ + ‖z₁.snd - z₂.snd‖)) ^ 2 ≤
          (2 * M) ^ 2 * (‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd - z₂.snd‖ ^ 2) := by
        nlinarith [sq_nonneg M]
      rw [WithLp.sub_fst] at hf2; rw [WithLp.sub_snd] at hs2
      simpa only [saddleBlockLipConst_def, WithLp.sub_fst, WithLp.sub_snd] using
        (add_le_add hf2 hs2).trans (by linarith)
    have hrhs_nn : 0 ≤ saddleBlockLipConst lxx lxy lyx lyy * ‖z₁ - z₂‖ :=
      mul_nonneg (mul_nonneg (by norm_num) hM_nn) (norm_nonneg _)
    nlinarith [norm_nonneg (saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂)]

/-- Global block-Lipschitz bound for `Optimization.saddleGradOp` on `WithLp 2 (E₁ × E₂)`. -/
theorem norm_saddleGradOp_sub_le_global {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    {lxx lxy lyx lyy : ℝ}
    (hlxx : ∀ x₁ x₂ y, ‖gx x₁ y - gx x₂ y‖ ≤ lxx * ‖x₁ - x₂‖)
    (hlxy : ∀ x y₁ y₂, ‖gx x y₁ - gx x y₂‖ ≤ lxy * ‖y₁ - y₂‖)
    (hlyx : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ lyx * ‖x₁ - x₂‖)
    (hlyy : ∀ x y₁ y₂, ‖gy x y₁ - gy x y₂‖ ≤ lyy * ‖y₁ - y₂‖)
    (z₁ z₂ : WithLp 2 (E₁ × E₂)) :
    ‖saddleGradOp gx gy z₁ - saddleGradOp gx gy z₂‖ ≤
      saddleBlockLipConst lxx lxy lyx lyy * ‖z₁ - z₂‖ :=
  norm_saddleGradOp_sub_le (X := Set.univ) (Y := Set.univ)
    (fun x₁ _ x₂ _ y _ ↦ hlxx x₁ x₂ y) (fun x _ y₁ _ y₂ _ ↦ hlxy x y₁ y₂)
    (fun x₁ _ x₂ _ y _ ↦ hlyx x₁ x₂ y) (fun x _ y₁ _ y₂ _ ↦ hlyy x y₁ y₂)
    ⟨Set.mem_univ _, Set.mem_univ _⟩ ⟨Set.mem_univ _, Set.mem_univ _⟩

end SaddleLipschitz

section ErgodicAvg

/-- Ergodic (Cesàro) time average `(T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, seq k`. -/
noncomputable def ergodicAvg {V : Type*} [AddCommGroup V] [Module ℝ V] (seq : ℕ → V) (T : ℕ) : V :=
  (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, seq k

/-- Definitional unfolding of `Optimization.ergodicAvg`. -/
theorem ergodicAvg_def {V : Type*} [AddCommGroup V] [Module ℝ V] (seq : ℕ → V) (T : ℕ) :
    ergodicAvg seq T = (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, seq k := rfl

/-- Convexity preservation of `Optimization.ergodicAvg seq T` for `1 ≤ T`. -/
theorem ergodicAvg_mem_convex {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V}
    (hconv : Convex ℝ K) {seq : ℕ → V} {T : ℕ} (hT : 1 ≤ T) (hmem : ∀ k < T, seq k ∈ K) :
    ergodicAvg seq T ∈ K := by
  rw [ergodicAvg_def, Finset.smul_sum]
  refine hconv.sum_mem (fun _ _ ↦ by positivity) ?_ (fun k hk ↦ hmem k (Finset.mem_range.mp hk))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hT))

@[simp, grind =]
theorem ergodicAvg_prod_fst {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (seq : ℕ → WithLp 2 (E₁ × E₂)) (T : ℕ) :
    (ergodicAvg seq T).fst = ergodicAvg (fun k ↦ (seq k).fst) T := by
  change (WithLp.fstₗ 2 ℝ E₁ E₂) (ergodicAvg seq T) = _; simp [ergodicAvg_def, map_smul, map_sum]

@[simp, grind =]
theorem ergodicAvg_prod_snd {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (seq : ℕ → WithLp 2 (E₁ × E₂)) (T : ℕ) :
    (ergodicAvg seq T).snd = ergodicAvg (fun k ↦ (seq k).snd) T := by
  change (WithLp.sndₗ 2 ℝ E₁ E₂) (ergodicAvg seq T) = _; simp [ergodicAvg_def, map_smul, map_sum]

/-- Cesàro limit preservation: `seq → zStar` implies `ergodicAvg seq → zStar`. -/
theorem tendsto_ergodicAvg_of_tendsto {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {seq : ℕ → V} {zStar : V} (h : Tendsto seq atTop (𝓝 zStar)) :
    Tendsto (ergodicAvg seq) atTop (𝓝 zStar) := by
  have heq : ergodicAvg seq = fun T : ℕ ↦ (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, seq k :=
    funext (ergodicAvg_def seq)
  rw [heq]; exact h.cesaro_smul

/-- Jensen ergodic saddle-gap bound for `Optimization.ergodicAvg` on `prodSetLp X Y`. -/
theorem saddle_gap_ergodicAvg_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {f : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y))
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hdx : ∀ x ∈ X, ∀ y ∈ Y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x ∈ X, ∀ y ∈ Y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    {seq : ℕ → WithLp 2 (E₁ × E₂)} {T : ℕ} (hT : 1 ≤ T)
    (hmem : ∀ k < T, seq k ∈ prodSetLp X Y) {w : WithLp 2 (E₁ × E₂)} (hw : w ∈ prodSetLp X Y) :
    f (ergodicAvg seq T).fst w.snd - f w.fst (ergodicAvg seq T).snd ≤
      (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ⟪seq k - w, saddleGradOp gx gy (seq k)⟫_ℝ := by
  have hw_sum : ∑ _k ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hT))
  have hfst_eq : (ergodicAvg seq T).fst = ∑ k ∈ Finset.range T, (T : ℝ)⁻¹ • (seq k).fst := by
    rw [ergodicAvg_prod_fst, ergodicAvg_def, Finset.smul_sum]
  have hsnd_eq : (ergodicAvg seq T).snd = ∑ k ∈ Finset.range T, (T : ℝ)⁻¹ • (seq k).snd := by
    rw [ergodicAvg_prod_snd, ergodicAvg_def, Finset.smul_sum]
  have hjen₁ : f (ergodicAvg seq T).fst w.snd ≤
      ∑ k ∈ Finset.range T, (T : ℝ)⁻¹ * f (seq k).fst w.snd := by
    rw [hfst_eq]; exact (hconv w.snd hw.2).map_sum_le (fun _ _ ↦ by positivity) hw_sum
      (fun k hk ↦ (hmem k (Finset.mem_range.mp hk)).1)
  have hjen₂ : ∑ k ∈ Finset.range T, (T : ℝ)⁻¹ * f w.fst (seq k).snd ≤
      f w.fst (ergodicAvg seq T).snd := by
    rw [hsnd_eq]; exact (hconc w.fst hw.1).le_map_sum (fun _ _ ↦ by positivity) hw_sum
      (fun k hk ↦ (hmem k (Finset.mem_range.mp hk)).2)
  have hgap_sum : ∑ k ∈ Finset.range T, (T : ℝ)⁻¹ * (f (seq k).fst w.snd - f w.fst (seq k).snd) ≤
      (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ⟪seq k - w, saddleGradOp gx gy (seq k)⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmk := hmem k (Finset.mem_range.mp hk)
    exact saddle_gap_le_inner_saddleGradOp hmk hw (hconv (seq k).snd hmk.2)
      (hconc (seq k).fst hmk.1) (hdx (seq k).fst hmk.1 (seq k).snd hmk.2)
      (hdy (seq k).fst hmk.1 (seq k).snd hmk.2)
  have hcomb : ∑ k ∈ Finset.range T, (T : ℝ)⁻¹ * f (seq k).fst w.snd -
      ∑ k ∈ Finset.range T, (T : ℝ)⁻¹ * f w.fst (seq k).snd =
      ∑ k ∈ Finset.range T, (T : ℝ)⁻¹ * (f (seq k).fst w.snd - f w.fst (seq k).snd) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

end ErgodicAvg

end SaddleOperator

/-! ### Perturbed Proximal-Point Three-Point Norm Identity -/

section ProxPerturbation

/-- Perturbed proximal-point three-point norm identity: if `zNext = zCurr - α • F zNext + ε`, then
`‖zNext - z‖ ^ 2 = ‖zCurr - z‖ ^ 2 - 2 * α * ⟪zNext - z, F zNext⟫_ℝ - ‖zNext - zCurr‖ ^ 2 +
2 * ⟪ε, zNext - z⟫_ℝ`. -/
theorem norm_sub_sq_eq_of_prox_perturbation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {α : ℝ} {zCurr zNext ε : H} (hstep : zNext = zCurr - α • F zNext + ε)
    (z : H) :
    ‖zNext - z‖ ^ 2 = ‖zCurr - z‖ ^ 2 - 2 * α * ⟪zNext - z, F zNext⟫_ℝ - ‖zNext - zCurr‖ ^ 2 +
        2 * ⟪ε, zNext - z⟫_ℝ := by
  have hid : ‖zCurr - z‖ ^ 2 =
      ‖zNext - zCurr‖ ^ 2 - 2 * ⟪zNext - zCurr, zNext - z⟫_ℝ + ‖zNext - z‖ ^ 2 := by
    rw [show zCurr - z = (zNext - z) - (zNext - zCurr) by abel, norm_sub_sq_real, real_inner_comm]
    ring
  have hsub : zNext - zCurr = -(α • F zNext) + ε := by nth_rw 1 [hstep]; abel
  have hinner : ⟪zNext - zCurr, zNext - z⟫_ℝ =
      -α * ⟪zNext - z, F zNext⟫_ℝ + ⟪ε, zNext - z⟫_ℝ := by
    rw [hsub, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_comm (F zNext)]; ring
  rw [hinner] at hid; linarith

end ProxPerturbation

end Optimization
