/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import PaperLib.Optimization.Nonconvex.WeaklyConvex

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Function.Uniform
import TauCeti.Analysis.Convex.Strong

/-!
# Composite Conditional Gradient Method and Strongly Convex Minimizer Stability

Projection-free composite minimization of `f + g` where `f : E → ℝ` carries linearizations
`df : E → E →ₗ[ℝ] ℝ` (or gradients `grad : H → H` on a real inner product space `H`) and
`g : E → EReal` is an extended-real convex regularizer, together with quantitative Lipschitz
perturbation stability for constrained, unconstrained, and composite-proximal strongly convex
minimizers.

## Main declarations

* `Optimization.compositeWolfeGap`, `Optimization.compositeWolfeGap_def`,
  `Optimization.compositeWolfeGap_nonneg`, `Optimization.compositeWolfeGap_toReal_nonneg`,
  `Optimization.le_compositeWolfeGap`, `Optimization.le_toReal_compositeWolfeGap`,
  `Optimization.compositeWolfeGap_le_coe_iff`,
  `Optimization.compositeWolfeGap_flip_eq_add_fenchelConjugate`,
  `Optimization.compositeWolfeGap_eq_add_fenchelConjugate`,
  `Optimization.compositeWolfeGap_innerₗ_eq_add_fenchelConjugate`,
  `Optimization.compositeWolfeGap_innerSL_eq_add_fenchelConjugate`,
  `Optimization.compositeWolfeGap_eq_coe_frankWolfeGap`: extended-real composite Wolfe gap, Fenchel
  conjugate duality identities on bare dual pairs and inner product spaces, and reduction to
  `TauCeti.frankWolfeGap` for indicator regularizers.
* `Optimization.forall_coe_add_le_iff_forall_ne_top_le`,
  `Optimization.compositeWolfeGap_eq_coe_of_forall_add_le`,
  `Optimization.compositeWolfeGap_ne_top_of_forall_add_le`,
  `Optimization.toReal_compositeWolfeGap_eq_of_forall_add_le`,
  `Optimization.erealCompositeObj_le_add_compositeWolfeGap`,
  `Optimization.compositeObj_sub_le_toReal_compositeWolfeGap`,
  `Optimization.compositeWolfeGap_eq_zero_iff`,
  `Optimization.compositeWolfeGap_eq_zero_iff_neg_mem_subdifferential`,
  `Optimization.compositeWolfeGap_innerₗ_eq_zero_iff_neg_mem_subdifferential`,
  `Optimization.isMinOn_compositeObj_of_compositeWolfeGap_eq_zero`,
  `Optimization.forall_erealCompositeObj_le_of_compositeWolfeGap_eq_zero`,
  `Optimization.compositeWolfeGap_eq_zero_of_isMinOn_compositeObj`,
  `Optimization.compositeWolfeGap_eq_zero_iff_isMinOn_compositeObj`,
  `Optimization.compositeWolfeGap_innerSL_eq_zero_iff_isMinOn_compositeObj`: linear-composite oracle
  attainment identities and first-order optimality certificates.
* `Optimization.apply_add_smul_sub_ne_top`, `Optimization.apply_smul_add_one_sub_smul_ne_top`,
  `Optimization.compositeObj_add_smul_sub_le_of_quad_upper_bound`,
  `Optimization.compositeObj_add_smul_sub_le_of_forall_add_le`,
  `Optimization.compositeObj_smul_add_one_sub_smul_le_of_forall_add_le`,
  `Optimization.compositeObj_add_smul_sub_le_of_isLipschitzGradOn`,
  `Optimization.compositeObj_smul_add_one_sub_smul_le_of_isLipschitzGradOn`,
  `Optimization.compositeObj_add_smul_sub_le_of_hasLipschitzGrad`: Beck's fundamental composite
  conditional-gradient one-step descent inequalities under quadratic upper bounds and Lipschitz
  gradients.
* `Optimization.adaptiveCgWeight`, `Optimization.adaptiveCgWeight_def`,
  `Optimization.one_sub_adaptiveCgWeight`, `Optimization.adaptiveCgWeight_mem_Icc`,
  `Optimization.one_sub_adaptiveCgWeight_mem_Icc`, `Optimization.adaptiveCgWeight_quad_le`,
  `Optimization.adaptiveCgWeight_quad_eq_of_le`, `Optimization.adaptiveCgWeight_quad_eq_of_ge`,
  `Optimization.compositeObj_adaptiveCgWeight_le`,
  `Optimization.compositeObj_lineSearch_le_of_forall_add_le`: adaptive short-step weight, exact
  unit-interval quadratic minimization, and universal dominance over `[0, 1]` for both adaptive
  and exact line-search conditional-gradient updates.
* `Optimization.mul_norm_sub_le_of_quad_growth_perturbation`,
  `Optimization.norm_sub_le_div_of_quad_growth_perturbation`,
  `Optimization.norm_sub_le_div_of_strongConvexOn_isMinOn`,
  `Optimization.norm_sub_le_div_of_strongConvexOn_lipschitzOnWith`,
  `Optimization.norm_sub_le_div_of_strongConvexOn_univ`,
  `Optimization.norm_sub_le_div_of_strongConvexOn_lipschitzWith`,
  `Optimization.strongConvexOn_norm_sub_sq_div`, `Optimization.strongConvexOn_proxComposite_on_dom`,
  `Optimization.norm_sub_le_mul_of_prox_ereal_perturbation`,
  `Optimization.norm_sub_le_two_mul_of_prox_ereal_lipschitz`: quantitative `L / μ` and `λ * L`
  Lipschitz perturbation bounds for strongly convex and extended-real composite-proximal
  minimizers.
* `Optimization.exists_compositeWolfeGap_zero_pos_and_top`,
  `Optimization.exists_adaptiveCgWeight_interior_and_boundary`,
  `Optimization.exists_strongConvexOn_isMinOn_norm_sub_eq_div`,
  `Optimization.not_forall_strongConvexOn_isMinOn_norm_sub_le_of_lt`: `[Nontrivial]` non-vacuity and
  exact `L / μ` attainment sharpness witnesses.

## References

* Jiaming Liang, *Primal-dual proximal bundle and conditional gradient methods for convex
  problems*, arXiv:2412.00585 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

open TauCeti
open PaperLib.Optimization (IsLipschitzGradOn isLipschitzGradOn_univ_iff_hasLipschitzGrad)

namespace Optimization

private lemma coe_add_iSup_ereal {ι : Sort*} (r : ℝ) (h : ι → EReal) :
    (r : EReal) + (⨆ i, h i) = ⨆ i, ((r : EReal) + h i) := by
  have hcancel : ∀ (a : ℝ) (z : EReal), ((-a : ℝ) : EReal) + ((a : EReal) + z) = z := fun a z ↦ by
    induction z with
    | bot => simp
    | top => simp
    | coe x => simp only [← EReal.coe_add, neg_add_cancel_left]
  refine le_antisymm ?_ (iSup_le fun i ↦ add_le_add le_rfl (le_iSup h i))
  have hle : ⨆ i, h i ≤ ((-r : ℝ) : EReal) + ⨆ i, ((r : EReal) + h i) :=
    iSup_le fun i ↦ by
      simpa only [hcancel r (h i)] using
        add_le_add (le_refl ((-r : ℝ) : EReal)) (le_iSup (fun j ↦ (r : EReal) + h j) i)
  have hle' := add_le_add (le_refl (r : EReal)) hle
  rwa [show (r : EReal) + (((-r : ℝ) : EReal) + ⨆ i, ((r : EReal) + h i)) =
      ⨆ i, ((r : EReal) + h i) by simpa using hcancel (-r) (⨆ i, ((r : EReal) + h i))] at hle'

private lemma add_coe_add_ereal (a : EReal) (r : ℝ) (b : EReal) :
    a + ((r : EReal) + b) = (r : EReal) + a + b := by
  induction a <;> induction b <;> simp [← EReal.coe_add, add_comm, add_left_comm]

private lemma coe_add_sub_ereal (r₁ r₂ : ℝ) (z : EReal) :
    (((r₁ + r₂ : ℝ) : EReal) - z) = (r₁ : EReal) + ((r₂ : EReal) - z) := by
  induction z <;> simp [← EReal.coe_add, ← EReal.coe_sub, add_sub_assoc]

/-! ### Composite Wolfe gap, Fenchel conjugate duality, and optimality certificates -/

/-- Equivalence between global `EReal` oracle minimality of `pBar` for `p ↦ (ℓ p : EReal) + g p`
and real minimality over `{p | g p ≠ ⊤}` whenever `g` never takes `⊥` and `g pBar ≠ ⊤`. -/
theorem forall_coe_add_le_iff_forall_ne_top_le {α : Type*} {ℓ : α → ℝ} {g : α → EReal} {pBar : α}
    (hbot : ∀ p, g p ≠ ⊥) (hpBar_top : g pBar ≠ ⊤) :
    (∀ p : α, ((ℓ pBar : ℝ) : EReal) + g pBar ≤ ((ℓ p : ℝ) : EReal) + g p) ↔
      ∀ p : α, g p ≠ ⊤ → ℓ pBar + (g pBar).toReal ≤ ℓ p + (g p).toReal := by
  refine ⟨fun h p hp_top ↦ ?_, fun h p ↦ ?_⟩
  · have hp := h p
    rwa [← EReal.coe_toReal hpBar_top (hbot pBar), ← EReal.coe_toReal hp_top (hbot p),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
  · rcases eq_or_ne (g p) ⊤ with hp_top | hp_top
    · rw [hp_top, EReal.coe_add_top]; exact le_top
    · rw [← EReal.coe_toReal hpBar_top (hbot pBar), ← EReal.coe_toReal hp_top (hbot p),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact h p hp_top

section CompositeWolfeGapVectorSpace

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The *composite Wolfe gap* (generalized Frank–Wolfe duality gap) at `x : E` for a linear
differential field `df : E → E →ₗ[ℝ] ℝ` and extended-real regularizer `g : E → EReal`:
`g x + ⨆ p : E, (((df x (x - p) : ℝ) : EReal) - g p)`. -/
def compositeWolfeGap (df : E → E →ₗ[ℝ] ℝ) (g : E → EReal) (x : E) : EReal :=
  g x + ⨆ p : E, (((df x (x - p) : ℝ) : EReal) - g p)

/-- Defining formula for `Optimization.compositeWolfeGap`. -/
theorem compositeWolfeGap_def (df : E → E →ₗ[ℝ] ℝ) (g : E → EReal) (x : E) :
    compositeWolfeGap df g x = g x + ⨆ p : E, (((df x (x - p) : ℝ) : EReal) - g p) := rfl

/-- When the regularizer is identically `⊤`, `compositeWolfeGap df ⊤ x = ⊥`. -/
@[simp, grind =] theorem compositeWolfeGap_top (df : E → E →ₗ[ℝ] ℝ) (x : E) :
    compositeWolfeGap df ⊤ x = ⊥ := by simp [compositeWolfeGap_def]

/-- When both the differential field and regularizer vanish, `compositeWolfeGap 0 0 x = 0`. -/
@[simp, grind =] theorem compositeWolfeGap_zero_zero (x : E) :
    compositeWolfeGap (0 : E → E →ₗ[ℝ] ℝ) 0 x = 0 := by simp [compositeWolfeGap_def]

/-- Every candidate `p : E` bounds `compositeWolfeGap df g x` from below in `EReal`. -/
theorem add_sub_le_compositeWolfeGap (df : E → E →ₗ[ℝ] ℝ) (g : E → EReal) (x p : E) :
    g x + (((df x (x - p) : ℝ) : EReal) - g p) ≤ compositeWolfeGap df g x :=
  add_le_add_right (le_iSup (fun z : E ↦ (((df x (x - z) : ℝ) : EReal) - g z)) p) (g x)

/-- Real-representative lower bound `df x (x - p) + (g x).toReal - (g p).toReal ≤
compositeWolfeGap df g x` whenever `g x` and `g p` are finite. -/
theorem le_compositeWolfeGap {df : E → E →ₗ[ℝ] ℝ} {g : E → EReal} {x p : E}
    (hx_bot : g x ≠ ⊥) (hx_top : g x ≠ ⊤) (hp_bot : g p ≠ ⊥) (hp_top : g p ≠ ⊤) :
    ((df x (x - p) + (g x).toReal - (g p).toReal : ℝ) : EReal) ≤ compositeWolfeGap df g x := by
  have hle := add_sub_le_compositeWolfeGap df g x p
  rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_sub,
    ← EReal.coe_add] at hle
  rwa [show (g x).toReal + (df x (x - p) - (g p).toReal) =
    df x (x - p) + (g x).toReal - (g p).toReal by ring] at hle

/-- At any point `x` where `g x` is finite (`g x ≠ ⊥` and `g x ≠ ⊤`), `compositeWolfeGap df g x`
is nonnegative. -/
theorem compositeWolfeGap_nonneg {df : E → E →ₗ[ℝ] ℝ} {g : E → EReal} {x : E}
    (hx_bot : g x ≠ ⊥) (hx_top : g x ≠ ⊤) : 0 ≤ compositeWolfeGap df g x := by
  simpa using le_compositeWolfeGap (df := df) hx_bot hx_top hx_bot hx_top

/-- At any point `x` where `g x` is finite, `compositeWolfeGap df g x ≠ ⊥`. -/
theorem compositeWolfeGap_ne_bot {df : E → E →ₗ[ℝ] ℝ} {g : E → EReal} {x : E}
    (hx_bot : g x ≠ ⊥) (hx_top : g x ≠ ⊤) : compositeWolfeGap df g x ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (compositeWolfeGap_nonneg hx_bot hx_top)

/-- At any point `x` where `g x` is finite, `(compositeWolfeGap df g x).toReal` is nonnegative
(including when `compositeWolfeGap df g x = ⊤`). -/
theorem compositeWolfeGap_toReal_nonneg {df : E → E →ₗ[ℝ] ℝ} {g : E → EReal} {x : E}
    (hx_bot : g x ≠ ⊥) (hx_top : g x ≠ ⊤) : 0 ≤ (compositeWolfeGap df g x).toReal :=
  EReal.toReal_nonneg (compositeWolfeGap_nonneg hx_bot hx_top)

/-- Real-valued lower bound `df x (x - p) + (g x).toReal - (g p).toReal ≤
(compositeWolfeGap df g x).toReal` when `g x`, `g p`, and `compositeWolfeGap df g x` are finite. -/
theorem le_toReal_compositeWolfeGap {df : E → E →ₗ[ℝ] ℝ} {g : E → EReal} {x p : E}
    (hx_bot : g x ≠ ⊥) (hx_top : g x ≠ ⊤) (hp_bot : g p ≠ ⊥) (hp_top : g p ≠ ⊤)
    (hgap_top : compositeWolfeGap df g x ≠ ⊤) :
    df x (x - p) + (g x).toReal - (g p).toReal ≤ (compositeWolfeGap df g x).toReal := by
  have hle := EReal.toReal_le_toReal (le_compositeWolfeGap hx_bot hx_top hp_bot hp_top)
    (EReal.coe_ne_bot _) hgap_top
  rwa [EReal.toReal_coe] at hle

/-- Real upper-bound characterization of `compositeWolfeGap df g x` when `g` never takes `⊥` and
`g x ≠ ⊤`: `compositeWolfeGap df g x ≤ c` iff `df x (x - p) + (g x).toReal - (g p).toReal ≤ c`
for every `p` with `g p ≠ ⊤`. -/
theorem compositeWolfeGap_le_coe_iff {df : E → E →ₗ[ℝ] ℝ} {g : E → EReal} {x : E} {c : ℝ}
    (hbot : ∀ p, g p ≠ ⊥) (hx_top : g x ≠ ⊤) :
    compositeWolfeGap df g x ≤ (c : EReal) ↔
      ∀ p : E, g p ≠ ⊤ → df x (x - p) + (g x).toReal - (g p).toReal ≤ c := by
  conv_lhs => rw [compositeWolfeGap_def, ← EReal.coe_toReal hx_top (hbot x), coe_add_iSup_ereal]
  rw [iSup_le_iff]
  refine ⟨fun h p hp_top ↦ ?_, fun h p ↦ ?_⟩
  · have hp := h p
    rw [← EReal.coe_toReal hp_top (hbot p), ← EReal.coe_sub, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hp
    linarith
  · rcases eq_or_ne (g p) ⊤ with hp_top | hp_top
    · rw [hp_top, EReal.sub_top, EReal.add_bot]; exact bot_le
    · rw [← EReal.coe_toReal hp_top (hbot p), ← EReal.coe_sub, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      linarith [h p hp_top]

/-- **General dual-pair Fenchel conjugate identity for `compositeWolfeGap`.** For any bilinear
pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` and dual field `grad : E → F`,
`compositeWolfeGap (fun z ↦ B.flip (grad z)) g x` equals
`B x (grad x) + g x + fenchelConjugate B g (-grad x)` unconditionally for every `g : E → EReal`. -/
theorem compositeWolfeGap_flip_eq_add_fenchelConjugate (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (grad : E → F) (g : E → EReal) (x : E) :
    compositeWolfeGap (fun z ↦ B.flip (grad z)) g x =
      ((B x (grad x) : ℝ) : EReal) + g x + fenchelConjugate B g (-grad x) := by
  rw [compositeWolfeGap_def, fenchelConjugate_apply]
  have hterm : ∀ p : E, (((B.flip (grad x) (x - p) : ℝ) : EReal) - g p) =
      ((B x (grad x) : ℝ) : EReal) + (((B p (-grad x) : ℝ) : EReal) - g p) := fun p ↦ by
    have hlin : B.flip (grad x) (x - p) = B x (grad x) + B p (-grad x) := by
      simp [LinearMap.flip_apply, sub_eq_add_neg]
    rw [hlin, coe_add_sub_ereal]
  simp_rw [hterm]; rw [← coe_add_iSup_ereal, add_coe_add_ereal]

/-- **Algebraic-dual Fenchel conjugate identity for `compositeWolfeGap`.** On any real vector
space `E`, `compositeWolfeGap df g x = df x x + g x + fenchelConjugate LinearMap.id.flip g (-df x)`
unconditionally for every `g : E → EReal`. -/
theorem compositeWolfeGap_eq_add_fenchelConjugate (df : E → E →ₗ[ℝ] ℝ) (g : E → EReal) (x : E) :
    compositeWolfeGap df g x =
      ((df x x : ℝ) : EReal) + g x +
        fenchelConjugate (LinearMap.id : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] E →ₗ[ℝ] ℝ).flip g (-df x) :=
  compositeWolfeGap_flip_eq_add_fenchelConjugate
    (LinearMap.id : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] E →ₗ[ℝ] ℝ).flip df g x

/-- **Reduction to `frankWolfeGap` for indicator regularizers.** When `g` vanishes on `C` and
takes `⊤` outside `C`, at any `x ∈ C` with bounded-above linearization image on `C`,
`compositeWolfeGap df g x = frankWolfeGap C df x`. -/
theorem compositeWolfeGap_eq_coe_frankWolfeGap {C : Set E} {df : E → E →ₗ[ℝ] ℝ} {g : E → EReal}
    {x : E} (hx : x ∈ C) (hbdd : BddAbove ((fun s ↦ df x (x - s)) '' C))
    (hg_on : ∀ p ∈ C, g p = 0) (hg_off : ∀ p, p ∉ C → g p = ⊤) :
    compositeWolfeGap df g x = ((frankWolfeGap C df x : ℝ) : EReal) := by
  have hbot : ∀ p, g p ≠ ⊥ := fun p ↦ by
    by_cases hp : p ∈ C <;> [rw [hg_on p hp]; rw [hg_off p hp]] <;> simp
  have hx_top : g x ≠ ⊤ := by rw [hg_on x hx]; exact EReal.zero_ne_top
  refine le_antisymm ?_ ?_
  · rw [compositeWolfeGap_le_coe_iff hbot hx_top]
    intro p hp_top
    have hpC : p ∈ C := by by_contra hnot; exact hp_top (hg_off p hnot)
    rw [hg_on x hx, hg_on p hpC, EReal.toReal_zero, add_zero, sub_zero]
    exact le_frankWolfeGap hbdd hpC
  · have ⟨M, hM⟩ := hbdd
    have hgap_ne_top : compositeWolfeGap df g x ≠ ⊤ := by
      refine ne_top_of_le_ne_top (EReal.coe_ne_top M) ?_
      rw [compositeWolfeGap_le_coe_iff hbot hx_top]
      intro p hp_top
      have hpC : p ∈ C := by by_contra hnot; exact hp_top (hg_off p hnot)
      rw [hg_on x hx, hg_on p hpC, EReal.toReal_zero, add_zero, sub_zero]
      exact hM (mem_image_of_mem _ hpC)
    rw [← EReal.coe_toReal hgap_ne_top (compositeWolfeGap_ne_bot (hbot x) hx_top),
      EReal.coe_le_coe_iff, frankWolfeGap_le_iff ⟨x, hx⟩ hbdd]
    intro p hpC
    have hle := le_toReal_compositeWolfeGap (df := df) (hbot x) hx_top (hbot p)
      (by rw [hg_on p hpC]; exact EReal.zero_ne_top) hgap_ne_top
    simpa [hg_on x hx, hg_on p hpC] using hle

/-- **Oracle attainment identity (`EReal` form).** If `g` never takes `⊥`, `g x ≠ ⊤`, `g pBar ≠ ⊤`,
and `pBar` minimizes `p ↦ (df x p : EReal) + g p` over `E`, then
`compositeWolfeGap df g x = df x (x - pBar) + (g x).toReal - (g pBar).toReal`. -/
theorem compositeWolfeGap_eq_coe_of_forall_add_le {df : E → E →ₗ[ℝ] ℝ} {g : E → EReal}
    {x pBar : E} (hbot : ∀ p, g p ≠ ⊥) (hx_top : g x ≠ ⊤) (hpBar_top : g pBar ≠ ⊤)
    (horacle : ∀ p : E, ((df x pBar : ℝ) : EReal) + g pBar ≤ ((df x p : ℝ) : EReal) + g p) :
    compositeWolfeGap df g x =
      ((df x (x - pBar) + (g x).toReal - (g pBar).toReal : ℝ) : EReal) := by
  have hor := (forall_coe_add_le_iff_forall_ne_top_le hbot hpBar_top).1 horacle
  refine le_antisymm ?_ (le_compositeWolfeGap (hbot x) hx_top (hbot pBar) hpBar_top)
  rw [compositeWolfeGap_le_coe_iff hbot hx_top]
  intro p hp_top
  have hp := hor p hp_top
  simp only [map_sub] at *; linarith

/-- Whenever a linear-composite oracle minimizer `pBar ∈ {z | g z ≠ ⊤}` exists at
`x ∈ {z | g z ≠ ⊤}` with `∀ p, g p ≠ ⊥`, `compositeWolfeGap df g x ≠ ⊤`. -/
theorem compositeWolfeGap_ne_top_of_forall_add_le {df : E → E →ₗ[ℝ] ℝ} {g : E → EReal}
    {x pBar : E} (hbot : ∀ p, g p ≠ ⊥) (hx_top : g x ≠ ⊤) (hpBar_top : g pBar ≠ ⊤)
    (horacle : ∀ p : E, ((df x pBar : ℝ) : EReal) + g pBar ≤ ((df x p : ℝ) : EReal) + g p) :
    compositeWolfeGap df g x ≠ ⊤ := by
  rw [compositeWolfeGap_eq_coe_of_forall_add_le hbot hx_top hpBar_top horacle]
  exact EReal.coe_ne_top _

/-- **Oracle attainment identity (real form).** Under the hypotheses of
`compositeWolfeGap_eq_coe_of_forall_add_le`,
`(compositeWolfeGap df g x).toReal = df x (x - pBar) + (g x).toReal - (g pBar).toReal`. -/
theorem toReal_compositeWolfeGap_eq_of_forall_add_le {df : E → E →ₗ[ℝ] ℝ} {g : E → EReal}
    {x pBar : E} (hbot : ∀ p, g p ≠ ⊥) (hx_top : g x ≠ ⊤) (hpBar_top : g pBar ≠ ⊤)
    (horacle : ∀ p : E, ((df x pBar : ℝ) : EReal) + g pBar ≤ ((df x p : ℝ) : EReal) + g p) :
    (compositeWolfeGap df g x).toReal = df x (x - pBar) + (g x).toReal - (g pBar).toReal := by
  rw [compositeWolfeGap_eq_coe_of_forall_add_le hbot hx_top hpBar_top horacle, EReal.toReal_coe]

/-- If `x` itself minimizes `p ↦ (df x p : EReal) + g p` (`pBar = x`), then
`(compositeWolfeGap df g x).toReal = 0`. -/
theorem toReal_compositeWolfeGap_eq_zero_of_forall_add_le_self {df : E → E →ₗ[ℝ] ℝ} {g : E → EReal}
    {x : E} (hbot : ∀ p, g p ≠ ⊥) (hx_top : g x ≠ ⊤)
    (horacle : ∀ p : E, ((df x x : ℝ) : EReal) + g x ≤ ((df x p : ℝ) : EReal) + g p) :
    (compositeWolfeGap df g x).toReal = 0 := by
  rw [toReal_compositeWolfeGap_eq_of_forall_add_le hbot hx_top hx_top horacle]; simp

/-- **First-order `EReal` duality-gap certificate.** If `g` never takes `⊥`, `g x ≠ ⊤`, and `df x`
supports `f` at `x` on `{z | g z ≠ ⊤}`, then
`erealCompositeObj f g x ≤ erealCompositeObj f g p + compositeWolfeGap df g x` for every `p : E`. -/
theorem erealCompositeObj_le_add_compositeWolfeGap {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ}
    {g : E → EReal} {x : E} (hbot : ∀ z, g z ≠ ⊥) (hx_top : g x ≠ ⊤)
    (hsupp : ∀ p : E, g p ≠ ⊤ → f x + df x (p - x) ≤ f p) (p : E) :
    erealCompositeObj f g x ≤ erealCompositeObj f g p + compositeWolfeGap df g x := by
  have hgap_bot := compositeWolfeGap_ne_bot (df := df) (hbot x) hx_top
  rcases eq_or_ne (g p) ⊤ with hp_top | hp_top
  · rw [erealCompositeObj_eq_top_iff.2 hp_top, EReal.top_add_of_ne_bot hgap_bot]; exact le_top
  · rcases eq_or_ne (compositeWolfeGap df g x) ⊤ with hgap_top | hgap_top
    · rw [hgap_top, EReal.add_top_of_ne_bot (erealCompositeObj_ne_bot hbot p)]; exact le_top
    · rw [erealCompositeObj_eq_coe_compositeObj (hbot x) hx_top,
        erealCompositeObj_eq_coe_compositeObj (hbot p) hp_top,
        ← EReal.coe_toReal hgap_top hgap_bot, ← EReal.coe_add, EReal.coe_le_coe_iff,
        compositeObj_def, compositeObj_def]
      have h1 := hsupp p hp_top
      have h2 := le_toReal_compositeWolfeGap (hbot x) hx_top (hbot p) hp_top hgap_top
      have hneg : df x (x - p) = -df x (p - x) := by rw [← map_neg, neg_sub]
      linarith

/-- **First-order real duality-gap certificate.** When `g` never takes `⊥`, `g x ≠ ⊤`, `g p ≠ ⊤`,
`compositeWolfeGap df g x ≠ ⊤`, and `f x + df x (p - x) ≤ f p`,
`compositeObj f g x - compositeObj f g p ≤ (compositeWolfeGap df g x).toReal`. -/
theorem compositeObj_sub_le_toReal_compositeWolfeGap {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ}
    {g : E → EReal} {x p : E} (hbot : ∀ z, g z ≠ ⊥) (hx_top : g x ≠ ⊤) (hp_top : g p ≠ ⊤)
    (hgap_top : compositeWolfeGap df g x ≠ ⊤) (hsupp : f x + df x (p - x) ≤ f p) :
    compositeObj f g x - compositeObj f g p ≤ (compositeWolfeGap df g x).toReal := by
  rw [compositeObj_def, compositeObj_def]
  have hle := le_toReal_compositeWolfeGap (hbot x) hx_top (hbot p) hp_top hgap_top
  have hneg : df x (x - p) = -df x (p - x) := by rw [← map_neg, neg_sub]
  linarith

/-- **Zero composite Wolfe gap variational inequality equivalence.** When `g` never takes `⊥` and
`g x ≠ ⊤`, `compositeWolfeGap df g x = 0` holds iff
`0 ≤ df x (p - x) + (g p).toReal - (g x).toReal` for all `p` with `g p ≠ ⊤`. -/
theorem compositeWolfeGap_eq_zero_iff {df : E → E →ₗ[ℝ] ℝ} {g : E → EReal} {x : E}
    (hbot : ∀ p, g p ≠ ⊥) (hx_top : g x ≠ ⊤) :
    compositeWolfeGap df g x = 0 ↔
      ∀ p : E, g p ≠ ⊤ → 0 ≤ df x (p - x) + (g p).toReal - (g x).toReal := by
  refine ⟨fun h0 p hp_top ↦ ?_, fun hall ↦ ?_⟩
  · have hle := (compositeWolfeGap_le_coe_iff (c := 0) hbot hx_top).1 h0.le p hp_top
    have hneg : df x (x - p) = -df x (p - x) := by rw [← map_neg, neg_sub]
    linarith
  · refine le_antisymm ((compositeWolfeGap_le_coe_iff (c := 0) hbot hx_top).2 fun p hp_top ↦ ?_)
      (compositeWolfeGap_nonneg (hbot x) hx_top)
    have hneg : df x (x - p) = -df x (p - x) := by rw [← map_neg, neg_sub]
    linarith [hall p hp_top]

/-- Subdifferential form of `compositeWolfeGap_eq_zero_iff`: when `g` never takes `⊥` and
`g x ≠ ⊤`, `compositeWolfeGap df g x = 0 ↔ -df x ∈ subdifferential LinearMap.id.flip g x`. -/
theorem compositeWolfeGap_eq_zero_iff_neg_mem_subdifferential {df : E → E →ₗ[ℝ] ℝ}
    {g : E → EReal} {x : E} (hbot : ∀ p, g p ≠ ⊥) (hx_top : g x ≠ ⊤) :
    compositeWolfeGap df g x = 0 ↔
      -df x ∈ subdifferential (LinearMap.id : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] E →ₗ[ℝ] ℝ).flip g x := by
  rw [compositeWolfeGap_eq_zero_iff hbot hx_top,
    mem_subdifferential_iff_forall_toReal_add_le
      (LinearMap.id : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] E →ₗ[ℝ] ℝ).flip hbot hx_top]
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_
  simp only [LinearMap.flip_apply, LinearMap.id_coe, id_eq, LinearMap.neg_apply]
  constructor <;> intro h <;> linarith

/-- Vanishing `compositeWolfeGap df g x = 0` certifies that `x` minimizes `compositeObj f g` on
`{p | g p ≠ ⊤}` whenever `df x` supports `f` at `x` on `{p | g p ≠ ⊤}`. -/
theorem isMinOn_compositeObj_of_compositeWolfeGap_eq_zero {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ}
    {g : E → EReal} {x : E} (hbot : ∀ p, g p ≠ ⊥) (hx_top : g x ≠ ⊤)
    (hsupp : ∀ p : E, g p ≠ ⊤ → f x + df x (p - x) ≤ f p)
    (hgap : compositeWolfeGap df g x = 0) :
    IsMinOn (compositeObj f g) {p : E | g p ≠ ⊤} x := by
  refine isMinOn_iff.2 fun p hp_top ↦ ?_
  have hle := compositeObj_sub_le_toReal_compositeWolfeGap hbot hx_top hp_top
    (by rw [hgap]; exact EReal.zero_ne_top) (hsupp p hp_top)
  rw [hgap, EReal.toReal_zero] at hle; linarith

/-- Vanishing `compositeWolfeGap df g x = 0` certifies global `EReal` optimality of `x` for
`erealCompositeObj f g`. -/
theorem forall_erealCompositeObj_le_of_compositeWolfeGap_eq_zero {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ}
    {g : E → EReal} {x : E} (hbot : ∀ p, g p ≠ ⊥) (hx_top : g x ≠ ⊤)
    (hsupp : ∀ p : E, g p ≠ ⊤ → f x + df x (p - x) ≤ f p)
    (hgap : compositeWolfeGap df g x = 0) (p : E) :
    erealCompositeObj f g x ≤ erealCompositeObj f g p := by
  simpa [hgap] using erealCompositeObj_le_add_compositeWolfeGap hbot hx_top hsupp p

end CompositeWolfeGapVectorSpace

section CompositeWolfeGapInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Inner-product Fenchel conjugate identity for `compositeWolfeGap` (`innerₗ` form).** For any
gradient map `grad : H → H` and `g : H → EReal`, `compositeWolfeGap (fun z ↦ innerₗ H (grad z)) g x`
equals `⟪grad x, x⟫ + g x + fenchelConjugate (innerₗ H) g (-grad x)`. -/
theorem compositeWolfeGap_innerₗ_eq_add_fenchelConjugate (grad : H → H) (g : H → EReal) (x : H) :
    compositeWolfeGap (fun z ↦ innerₗ H (grad z)) g x =
      ((⟪grad x, x⟫ : ℝ) : EReal) + g x + fenchelConjugate (innerₗ H) g (-grad x) := by
  have hflip : (innerₗ H).flip = innerₗ H := by ext u v; simp [innerₗ_apply_apply]
  have heq := compositeWolfeGap_flip_eq_add_fenchelConjugate (innerₗ H) grad g x
  rwa [hflip, innerₗ_apply_apply, real_inner_comm] at heq

/-- **Inner-product Fenchel conjugate identity for `compositeWolfeGap` (`innerSL` form).** -/
theorem compositeWolfeGap_innerSL_eq_add_fenchelConjugate (grad : H → H) (g : H → EReal) (x : H) :
    compositeWolfeGap (fun z ↦ (innerSL ℝ (grad z)).toLinearMap) g x =
      ((⟪grad x, x⟫ : ℝ) : EReal) + g x + fenchelConjugate (innerₗ H) g (-grad x) := by
  have hlin : (fun z ↦ (innerSL ℝ (grad z)).toLinearMap) = fun z ↦ innerₗ H (grad z) := by
    ext z v; simp
  rw [hlin, compositeWolfeGap_innerₗ_eq_add_fenchelConjugate]

/-- Real-valued Fenchel conjugate identity for `compositeWolfeGap` on a real inner product space
whenever `g x` and `fenchelConjugate (innerₗ H) g (-grad x)` are finite. -/
theorem toReal_compositeWolfeGap_innerₗ_eq {grad : H → H} {g : H → EReal} {x : H}
    (hx_bot : g x ≠ ⊥) (hx_top : g x ≠ ⊤)
    (hconj_top : fenchelConjugate (innerₗ H) g (-grad x) ≠ ⊤) :
    (compositeWolfeGap (fun z ↦ innerₗ H (grad z)) g x).toReal =
      ⟪grad x, x⟫ + (g x).toReal + (fenchelConjugate (innerₗ H) g (-grad x)).toReal := by
  have hconj_bot := fenchelConjugate_ne_bot (innerₗ H) hx_top (-grad x)
  conv_lhs => rw [compositeWolfeGap_innerₗ_eq_add_fenchelConjugate,
    ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hconj_top hconj_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.toReal_coe]

/-- Inner-product subdifferential characterization of vanishing composite Wolfe gap:
`compositeWolfeGap (fun z ↦ innerₗ H (grad z)) g x = 0` holds iff
`-grad x ∈ subdifferential (innerₗ H) g x`. -/
theorem compositeWolfeGap_innerₗ_eq_zero_iff_neg_mem_subdifferential {grad : H → H} {g : H → EReal}
    {x : H} (hbot : ∀ p, g p ≠ ⊥) (hx_top : g x ≠ ⊤) :
    compositeWolfeGap (fun z ↦ innerₗ H (grad z)) g x = 0 ↔
      -grad x ∈ subdifferential (innerₗ H) g x := by
  rw [compositeWolfeGap_eq_zero_iff hbot hx_top,
    mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hbot hx_top]
  refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_
  have hin : (innerₗ H (p - x)) (-grad x) = -⟪grad x, p - x⟫ := by
    rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
  rw [innerₗ_apply_apply, hin]
  constructor <;> intro h <;> linarith

end CompositeWolfeGapInnerProduct

section CompositeWolfeGapDifferentiable

/-- **Necessary condition for composite optimality:** if `g` never takes `⊥` and has convex real
epigraph, `g x ≠ ⊤`, `f` has Fréchet derivative `df_x` within `{p | g p ≠ ⊤}` at `x` (without
requiring convexity of `f`), and `x` minimizes `compositeObj f g` on `{p | g p ≠ ⊤}`, then
`compositeWolfeGap df g x = 0` for any `df` with `df x = df_x.toLinearMap`. -/
theorem compositeWolfeGap_eq_zero_of_isMinOn_compositeObj
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ} {df_x : E →L[ℝ] ℝ} {g : E → EReal} {x : E}
    (hbot : ∀ p, g p ≠ ⊥) (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2}) (hx_top : g x ≠ ⊤)
    (hdf_eq : df x = df_x.toLinearMap) (hdf : HasFDerivWithinAt f df_x {p : E | g p ≠ ⊤} x)
    (hmin : IsMinOn (compositeObj f g) {p : E | g p ≠ ⊤} x) :
    compositeWolfeGap df g x = 0 := by
  rw [compositeWolfeGap_eq_zero_iff hbot hx_top]
  intro p hp_top
  have hdom : Convex ℝ {z : E | g z ≠ ⊤} := convex_setOf_ne_top hg
  have hg_conv : ConvexOn ℝ {z : E | g z ≠ ⊤} (fun z ↦ (g z).toReal) := convexOn_toReal hg hbot
  have hd : Tendsto (fun t : ℝ ↦ t • (p - x)) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hseg : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (p - x) ∈ {z : E | g z ≠ ⊤} := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact hdom.add_smul_sub_mem hx_top hp_top ⟨ht.1.le, ht.2.le⟩
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (p - x)) - f x)) (𝓝[>] 0)
      (𝓝 (df_x (p - x))) := by
    refine hdf.lim hd hseg (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (inv_smul_smul₀ ht.ne' (p - x)).symm
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (g x).toReal - (g p).toReal ≤ t⁻¹ * (f (x + t • (p - x)) - f x) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hpt : x + t • (p - x) = (1 - t) • x + t • p := by module
    have hw_dom : x + t • (p - x) ∈ {z : E | g z ≠ ⊤} :=
      hdom.add_smul_sub_mem hx_top hp_top ⟨ht.1.le, ht.2.le⟩
    have hg_le := hg_conv.2 hx_top hp_top (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, ← hpt] at hg_le
    have hmin_w := isMinOn_iff.1 hmin _ hw_dom
    simp only [compositeObj_def] at hmin_w
    rw [le_inv_mul_iff₀ ht.1]; nlinarith
  have hlim := ge_of_tendsto hslope hev
  rw [hdf_eq]; change 0 ≤ df_x (p - x) + (g p).toReal - (g x).toReal; linarith

/-- **Differentiable convex composite optimality equivalence via `compositeWolfeGap`.** When `g`
never takes `⊥` and has convex real epigraph, `f` is convex on `{p | g p ≠ ⊤}` with Fréchet
derivative `df x` within `{p | g p ≠ ⊤}` at `x ∈ {p | g p ≠ ⊤}`,
`compositeWolfeGap (df ·) g x = 0 ↔ IsMinOn (compositeObj f g) {p | g p ≠ ⊤} x`. -/
theorem compositeWolfeGap_eq_zero_iff_isMinOn_compositeObj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {df : E → E →L[ℝ] ℝ} {g : E → EReal} {x : E}
    (hbot : ∀ p, g p ≠ ⊥) (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2})
    (hf : ConvexOn ℝ {p : E | g p ≠ ⊤} f) (hx_top : g x ≠ ⊤)
    (hdf : HasFDerivWithinAt f (df x) {p : E | g p ≠ ⊤} x) :
    compositeWolfeGap (fun z ↦ (df z).toLinearMap) g x = 0 ↔
      IsMinOn (compositeObj f g) {p : E | g p ≠ ⊤} x := by
  have hsupp : ∀ p : E, g p ≠ ⊤ → f x + (df x).toLinearMap (p - x) ≤ f p := fun p hp_top ↦ by
    have hle := (strongConvexOn_zero.2 hf).add_add_le_of_hasFDerivWithinAt hx_top hp_top hdf
    simpa using hle
  exact ⟨isMinOn_compositeObj_of_compositeWolfeGap_eq_zero hbot hx_top hsupp,
    compositeWolfeGap_eq_zero_of_isMinOn_compositeObj hbot hg hx_top rfl hdf⟩

/-- Inner-product specialization of `compositeWolfeGap_eq_zero_iff_isMinOn_compositeObj`. -/
theorem compositeWolfeGap_innerSL_eq_zero_iff_isMinOn_compositeObj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {grad : H → H} {g : H → EReal} {x : H}
    (hbot : ∀ p, g p ≠ ⊥) (hg : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hf : ConvexOn ℝ {p : H | g p ≠ ⊤} f) (hx_top : g x ≠ ⊤)
    (hgrad : HasFDerivAt f (innerSL ℝ (grad x)) x) :
    compositeWolfeGap (fun z ↦ (innerSL ℝ (grad z)).toLinearMap) g x = 0 ↔
      IsMinOn (compositeObj f g) {p : H | g p ≠ ⊤} x :=
  compositeWolfeGap_eq_zero_iff_isMinOn_compositeObj (df := fun z ↦ innerSL ℝ (grad z))
    hbot hg hf hx_top hgrad.hasFDerivWithinAt

end CompositeWolfeGapDifferentiable

/-! ### Beck's composite conditional-gradient descent inequality and adaptive/line-search steps -/

section BeckCompositeDescent

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Effective-domain closure along `x + t • (pBar - x)` for `t ∈ [0, 1]`. -/
theorem apply_add_smul_sub_ne_top {g : E → EReal} (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2})
    {x pBar : E} (hx_top : g x ≠ ⊤) (hpBar_top : g pBar ≠ ⊤) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g (x + t • (pBar - x)) ≠ ⊤ :=
  (convex_setOf_ne_top hg).add_smul_sub_mem hx_top hpBar_top ht

/-- Effective-domain closure for convex combinations `τ • x + (1 - τ) • pBar` (`τ ∈ [0, 1]`). -/
theorem apply_smul_add_one_sub_smul_ne_top {g : E → EReal}
    (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2}) {x pBar : E} (hx_top : g x ≠ ⊤)
    (hpBar_top : g pBar ≠ ⊤) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    g (τ • x + (1 - τ) • pBar) ≠ ⊤ :=
  convex_setOf_ne_top hg hx_top hpBar_top hτ.1 (sub_nonneg.2 hτ.2) (add_sub_cancel τ 1)

/-- General one-step composite descent inequality along `x + t • (pBar - x)` (`t ∈ [0, 1]`) for
any feasible target `pBar ∈ {z | g z ≠ ⊤}` (without assuming exact oracle optimality). -/
theorem compositeObj_add_smul_sub_le_of_quad_upper_bound {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ}
    {g : E → EReal} {L_f t : ℝ} {x pBar : E} (hbot : ∀ p, g p ≠ ⊥)
    (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2}) (hx_top : g x ≠ ⊤) (hpBar_top : g pBar ≠ ⊤)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hquad : f (x + t • (pBar - x)) ≤
      f x + t * df x (pBar - x) + t ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2) :
    compositeObj f g (x + t • (pBar - x)) ≤
      compositeObj f g x - t * (df x (x - pBar) + (g x).toReal - (g pBar).toReal) +
        t ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2 := by
  have hpt : x + t • (pBar - x) = (1 - t) • x + t • pBar := by module
  have hg_le := (convexOn_toReal hg hbot).2 hx_top hpBar_top
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, ← hpt] at hg_le
  have hneg : df x (pBar - x) = -df x (x - pBar) := by rw [← map_neg, neg_sub]
  have hlin : t * df x (pBar - x) + ((1 - t) * (g x).toReal + t * (g pBar).toReal) =
      (g x).toReal - t * (df x (x - pBar) + (g x).toReal - (g pBar).toReal) := by
    rw [hneg]; ring
  rw [compositeObj_def, compositeObj_def]; linarith

/-- **Beck's fundamental composite conditional-gradient descent inequality.** If `g` never takes
`⊥` and has convex real epigraph, `g x ≠ ⊤`, `g pBar ≠ ⊤`, `pBar` minimizes
`p ↦ (df x p : EReal) + g p` over `E`, `t ∈ [0, 1]`, and `f` satisfies the directional quadratic
upper bound along `x + t • (pBar - x)`, then `compositeObj f g (x + t • (pBar - x)) ≤
compositeObj f g x - t * (compositeWolfeGap df g x).toReal + t ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2`. -/
theorem compositeObj_add_smul_sub_le_of_forall_add_le {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ}
    {g : E → EReal} {L_f t : ℝ} {x pBar : E} (hbot : ∀ p, g p ≠ ⊥)
    (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2}) (hx_top : g x ≠ ⊤) (hpBar_top : g pBar ≠ ⊤)
    (horacle : ∀ p : E, ((df x pBar : ℝ) : EReal) + g pBar ≤ ((df x p : ℝ) : EReal) + g p)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hquad : f (x + t • (pBar - x)) ≤
      f x + t * df x (pBar - x) + t ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2) :
    compositeObj f g (x + t • (pBar - x)) ≤
      compositeObj f g x - t * (compositeWolfeGap df g x).toReal +
        t ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2 := by
  rw [toReal_compositeWolfeGap_eq_of_forall_add_le hbot hx_top hpBar_top horacle]
  exact compositeObj_add_smul_sub_le_of_quad_upper_bound hbot hg hx_top hpBar_top ht hquad

/-- Convex-combination form `τ • x + (1 - τ) • pBar` (`τ ∈ [0, 1]`) of Beck's composite
conditional-gradient descent inequality. -/
theorem compositeObj_smul_add_one_sub_smul_le_of_forall_add_le {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ}
    {g : E → EReal} {L_f τ : ℝ} {x pBar : E} (hbot : ∀ p, g p ≠ ⊥)
    (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2}) (hx_top : g x ≠ ⊤) (hpBar_top : g pBar ≠ ⊤)
    (horacle : ∀ p : E, ((df x pBar : ℝ) : EReal) + g pBar ≤ ((df x p : ℝ) : EReal) + g p)
    (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hquad : f (τ • x + (1 - τ) • pBar) ≤
      f x + (1 - τ) * df x (pBar - x) + (1 - τ) ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2) :
    compositeObj f g (τ • x + (1 - τ) • pBar) ≤
      compositeObj f g x - (1 - τ) * (compositeWolfeGap df g x).toReal +
        (1 - τ) ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2 := by
  have hpt : τ • x + (1 - τ) • pBar = x + (1 - τ) • (pBar - x) := by module
  have ht : 1 - τ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hτ.2, sub_le_self 1 hτ.1⟩
  rw [hpt] at hquad ⊢
  exact compositeObj_add_smul_sub_le_of_forall_add_le hbot hg hx_top hpBar_top horacle ht hquad

end Seminormed

section InnerProductSmooth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Beck's composite conditional-gradient descent inequality under domain-restricted
`L_f`-smoothness `IsLipschitzGradOn` on `{z | g z ≠ ⊤}`.** -/
theorem compositeObj_add_smul_sub_le_of_isLipschitzGradOn {f : H → ℝ} {grad : H → H}
    {g : H → EReal} {L_f t : ℝ} {x pBar : H} (hbot : ∀ p, g p ≠ ⊥)
    (hg : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hsmooth : IsLipschitzGradOn L_f f grad {z : H | g z ≠ ⊤})
    (hx_top : g x ≠ ⊤) (hpBar_top : g pBar ≠ ⊤)
    (horacle : ∀ p : H, ((⟪grad x, pBar⟫ : ℝ) : EReal) + g pBar ≤
      ((⟪grad x, p⟫ : ℝ) : EReal) + g p)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    compositeObj f g (x + t • (pBar - x)) ≤
      compositeObj f g x -
        t * (compositeWolfeGap (fun z ↦ innerₗ H (grad z)) g x).toReal +
        t ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2 := by
  have hdom : Convex ℝ {z : H | g z ≠ ⊤} := convex_setOf_ne_top hg
  have hw_top : g (x + t • (pBar - x)) ≠ ⊤ := apply_add_smul_sub_ne_top hg hx_top hpBar_top ht
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq hdom hx_top hw_top
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1] at hdesc
  have hquad : f (x + t • (pBar - x)) ≤
      f x + t * innerₗ H (grad x) (pBar - x) + t ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2 := by
    rw [innerₗ_apply_apply]
    linarith [show L_f / 2 * (t * ‖pBar - x‖) ^ 2 = t ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2 by ring]
  exact compositeObj_add_smul_sub_le_of_forall_add_le hbot hg hx_top hpBar_top horacle ht hquad

/-- Convex-combination `τ • x + (1 - τ) • pBar` form under `IsLipschitzGradOn` on
`{z | g z ≠ ⊤}`. -/
theorem compositeObj_smul_add_one_sub_smul_le_of_isLipschitzGradOn {f : H → ℝ} {grad : H → H}
    {g : H → EReal} {L_f τ : ℝ} {x pBar : H} (hbot : ∀ p, g p ≠ ⊥)
    (hg : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hsmooth : IsLipschitzGradOn L_f f grad {z : H | g z ≠ ⊤})
    (hx_top : g x ≠ ⊤) (hpBar_top : g pBar ≠ ⊤)
    (horacle : ∀ p : H, ((⟪grad x, pBar⟫ : ℝ) : EReal) + g pBar ≤
      ((⟪grad x, p⟫ : ℝ) : EReal) + g p)
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    compositeObj f g (τ • x + (1 - τ) • pBar) ≤
      compositeObj f g x -
        (1 - τ) * (compositeWolfeGap (fun z ↦ innerₗ H (grad z)) g x).toReal +
        (1 - τ) ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2 := by
  have hpt : τ • x + (1 - τ) • pBar = x + (1 - τ) • (pBar - x) := by module
  have ht : 1 - τ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hτ.2, sub_le_self 1 hτ.1⟩
  rw [hpt]
  exact compositeObj_add_smul_sub_le_of_isLipschitzGradOn hbot hg hsmooth hx_top hpBar_top
    horacle ht

/-- Global `HasLipschitzGrad L_f f grad` specialization of Beck's composite conditional-gradient
descent inequality. -/
theorem compositeObj_add_smul_sub_le_of_hasLipschitzGrad {f : H → ℝ} {grad : H → H}
    {g : H → EReal} {L_f t : ℝ} {x pBar : H} (hbot : ∀ p, g p ≠ ⊥)
    (hg : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2}) (hsmooth : HasLipschitzGrad L_f f grad)
    (hx_top : g x ≠ ⊤) (hpBar_top : g pBar ≠ ⊤)
    (horacle : ∀ p : H, ((⟪grad x, pBar⟫ : ℝ) : EReal) + g pBar ≤
      ((⟪grad x, p⟫ : ℝ) : EReal) + g p)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    compositeObj f g (x + t • (pBar - x)) ≤
      compositeObj f g x -
        t * (compositeWolfeGap (fun z ↦ innerₗ H (grad z)) g x).toReal +
        t ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2 :=
  compositeObj_add_smul_sub_le_of_isLipschitzGradOn hbot hg
    ((isLipschitzGradOn_univ_iff_hasLipschitzGrad.2 hsmooth).subset (subset_univ _))
    hx_top hpBar_top horacle ht

end InnerProductSmooth

/-! ### Adaptive short-step weight and exact line-search dominance -/

section AdaptiveStepWeight

/-- Adaptive conditional-gradient convex-combination weight
`α = max 0 (1 - S / (L_f * distSq))`, corresponding to the short-step size
`1 - α = min 1 (S / (L_f * distSq))` in `z_+ = α • x + (1 - α) • pBar`. -/
def adaptiveCgWeight (L_f S distSq : ℝ) : ℝ := max 0 (1 - S / (L_f * distSq))

/-- Defining formula for `Optimization.adaptiveCgWeight`. -/
theorem adaptiveCgWeight_def (L_f S distSq : ℝ) :
    adaptiveCgWeight L_f S distSq = max 0 (1 - S / (L_f * distSq)) := rfl

/-- At zero Wolfe gap `S = 0`, `adaptiveCgWeight L_f 0 distSq = 1`. -/
@[simp, grind =] theorem adaptiveCgWeight_zero_gap (L_f distSq : ℝ) :
    adaptiveCgWeight L_f 0 distSq = 1 := by norm_num [adaptiveCgWeight_def]

/-- At zero squared displacement `distSq = 0`, `adaptiveCgWeight L_f S 0 = 1`. -/
@[simp, grind =] theorem adaptiveCgWeight_zero_distSq (L_f S : ℝ) :
    adaptiveCgWeight L_f S 0 = 1 := by norm_num [adaptiveCgWeight_def]

/-- At zero smoothness constant `L_f = 0`, `adaptiveCgWeight 0 S distSq = 1`. -/
@[simp, grind =] theorem adaptiveCgWeight_zero_smooth (S distSq : ℝ) :
    adaptiveCgWeight 0 S distSq = 1 := by norm_num [adaptiveCgWeight_def]

/-- Exact complementary step-size identity `1 - adaptiveCgWeight L_f S distSq =
min 1 (S / (L_f * distSq))` for all `L_f, S, distSq : ℝ`. -/
theorem one_sub_adaptiveCgWeight (L_f S distSq : ℝ) :
    1 - adaptiveCgWeight L_f S distSq = min 1 (S / (L_f * distSq)) := by
  rw [adaptiveCgWeight_def]
  rcases le_total 0 (1 - S / (L_f * distSq)) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]; ring
  · rw [max_eq_left h, sub_zero, min_eq_left (by linarith)]

/-- Every adaptive conditional-gradient weight is nonnegative. -/
theorem adaptiveCgWeight_nonneg (L_f S distSq : ℝ) : 0 ≤ adaptiveCgWeight L_f S distSq :=
  le_max_left 0 _

/-- When `0 ≤ S`, `0 ≤ L_f`, and `0 ≤ distSq`, `adaptiveCgWeight L_f S distSq ≤ 1`. -/
theorem adaptiveCgWeight_le_one {L_f S distSq : ℝ} (hS : 0 ≤ S) (hL : 0 ≤ L_f)
    (hdist : 0 ≤ distSq) : adaptiveCgWeight L_f S distSq ≤ 1 := by
  rw [adaptiveCgWeight_def]
  exact max_le zero_le_one (sub_le_self 1 (div_nonneg hS (mul_nonneg hL hdist)))

/-- When `0 ≤ S`, `0 ≤ L_f`, and `0 ≤ distSq`, `adaptiveCgWeight L_f S distSq ∈ [0, 1]`. -/
theorem adaptiveCgWeight_mem_Icc {L_f S distSq : ℝ} (hS : 0 ≤ S) (hL : 0 ≤ L_f)
    (hdist : 0 ≤ distSq) : adaptiveCgWeight L_f S distSq ∈ Icc (0 : ℝ) 1 :=
  ⟨adaptiveCgWeight_nonneg L_f S distSq, adaptiveCgWeight_le_one hS hL hdist⟩

/-- When `0 ≤ S`, `0 ≤ L_f`, and `0 ≤ distSq`, `1 - adaptiveCgWeight L_f S distSq ∈ [0, 1]`. -/
theorem one_sub_adaptiveCgWeight_mem_Icc {L_f S distSq : ℝ} (hS : 0 ≤ S) (hL : 0 ≤ L_f)
    (hdist : 0 ≤ distSq) : 1 - adaptiveCgWeight L_f S distSq ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (adaptiveCgWeight_le_one hS hL hdist),
    sub_le_self 1 (adaptiveCgWeight_nonneg L_f S distSq)⟩

/-- **Exact quadratic minimization on `[0, 1]` by `adaptiveCgWeight`.** For `0 < L_f` and
`(d = 0 → S = 0)`, setting `α = adaptiveCgWeight L_f S (d ^ 2)` minimizes the quadratic upper
bound `τ ↦ -(1 - τ) * S + (1 - τ) ^ 2 * L_f / 2 * d ^ 2` over all `τ ∈ [0, 1]`. -/
theorem adaptiveCgWeight_quad_le {L_f S d τ : ℝ} (hL : 0 < L_f)
    (hdS : d = 0 → S = 0) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    -(1 - adaptiveCgWeight L_f S (d ^ 2)) * S +
        (1 - adaptiveCgWeight L_f S (d ^ 2)) ^ 2 * L_f / 2 * d ^ 2 ≤
      -(1 - τ) * S + (1 - τ) ^ 2 * L_f / 2 * d ^ 2 := by
  by_cases hd : d = 0
  · rw [hd, hdS hd]; norm_num
  · set A : ℝ := L_f * d ^ 2
    have hA : 0 < A := mul_pos hL (sq_pos_of_ne_zero hd)
    set u : ℝ := S / A
    have hS_eq : S = A * u := by simp only [u]; field_simp [hA.ne']
    set tStar : ℝ := 1 - adaptiveCgWeight L_f S (d ^ 2)
    have htStar : tStar = min 1 u := one_sub_adaptiveCgWeight L_f S (d ^ 2)
    have ht_le : 1 - τ ≤ 1 := sub_le_self 1 hτ.1
    have hdiff : (-(1 - τ) * S + (1 - τ) ^ 2 * L_f / 2 * d ^ 2) -
        (-tStar * S + tStar ^ 2 * L_f / 2 * d ^ 2) =
        A / 2 * (((1 - τ) - u) ^ 2 - (tStar - u) ^ 2) := by
      rw [hS_eq]; simp only [A]; ring
    have hnn : 0 ≤ (1 - τ - u) ^ 2 - (tStar - u) ^ 2 := by
      rcases le_or_gt u 1 with hu | hu
      · have h0 : tStar = u := by rw [htStar, min_eq_right hu]
        rw [h0, sub_self, zero_pow two_ne_zero, sub_zero]
        exact sq_nonneg _
      · have h1 : tStar = 1 := by rw [htStar, min_eq_left hu.le]
        rw [h1]; nlinarith
    linarith [mul_nonneg (div_nonneg hA.le zero_le_two) hnn]

/-- Closed-form short-step quadratic value `-S ^ 2 / (2 * L_f * d ^ 2)` when `S ≤ L_f * d ^ 2`
(`0 < L_f`, `d ≠ 0`). -/
theorem adaptiveCgWeight_quad_eq_of_le {L_f S d : ℝ} (hL : 0 < L_f) (hd : d ≠ 0)
    (hle : S ≤ L_f * d ^ 2) :
    -(1 - adaptiveCgWeight L_f S (d ^ 2)) * S +
        (1 - adaptiveCgWeight L_f S (d ^ 2)) ^ 2 * L_f / 2 * d ^ 2 =
      -S ^ 2 / (2 * L_f * d ^ 2) := by
  have hA : 0 < L_f * d ^ 2 := mul_pos hL (sq_pos_of_ne_zero hd)
  have ht : 1 - adaptiveCgWeight L_f S (d ^ 2) = S / (L_f * d ^ 2) := by
    rw [one_sub_adaptiveCgWeight, min_eq_right ((div_le_one hA).2 hle)]
  rw [ht]; field_simp [hL.ne', hd]; ring

/-- Closed-form clamped full-step quadratic value `-S + L_f / 2 * d ^ 2` when `L_f * d ^ 2 ≤ S`
(`0 < L_f`, `d ≠ 0`). -/
theorem adaptiveCgWeight_quad_eq_of_ge {L_f S d : ℝ} (hL : 0 < L_f) (hd : d ≠ 0)
    (hge : L_f * d ^ 2 ≤ S) :
    -(1 - adaptiveCgWeight L_f S (d ^ 2)) * S +
        (1 - adaptiveCgWeight L_f S (d ^ 2)) ^ 2 * L_f / 2 * d ^ 2 =
      -S + L_f / 2 * d ^ 2 := by
  have hA : 0 < L_f * d ^ 2 := mul_pos hL (sq_pos_of_ne_zero hd)
  have ht : 1 - adaptiveCgWeight L_f S (d ^ 2) = 1 := by
    rw [one_sub_adaptiveCgWeight, min_eq_left ((one_le_div hA).2 hge)]
  rw [ht]; ring

/-- **Universal `[0, 1]` dominance of the adaptive conditional-gradient step.** On a real normed
space `E` with `0 < L_f`, let
`α = adaptiveCgWeight L_f (compositeWolfeGap df g x).toReal (‖pBar - x‖ ^ 2)` and
`z_+ = α • x + (1 - α) • pBar`. Then for every `τ ∈ [0, 1]`,
`compositeObj f g z_+ ≤ compositeObj f g x - (1 - τ) * (compositeWolfeGap df g x).toReal +
  (1 - τ) ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2`. -/
theorem compositeObj_adaptiveCgWeight_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ} {g : E → EReal} {L_f τ : ℝ} {x pBar : E}
    (hL : 0 < L_f) (hbot : ∀ p, g p ≠ ⊥) (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2})
    (hx_top : g x ≠ ⊤) (hpBar_top : g pBar ≠ ⊤)
    (horacle : ∀ p : E, ((df x pBar : ℝ) : EReal) + g pBar ≤ ((df x p : ℝ) : EReal) + g p)
    (hquad : ∀ s ∈ Icc (0 : ℝ) 1, f (s • x + (1 - s) • pBar) ≤
      f x + (1 - s) * df x (pBar - x) + (1 - s) ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2)
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let α := adaptiveCgWeight L_f (compositeWolfeGap df g x).toReal (‖pBar - x‖ ^ 2)
    compositeObj f g (α • x + (1 - α) • pBar) ≤
      compositeObj f g x - (1 - τ) * (compositeWolfeGap df g x).toReal +
        (1 - τ) ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2 := by
  intro α
  set S : ℝ := (compositeWolfeGap df g x).toReal
  have hS_nn : 0 ≤ S := compositeWolfeGap_toReal_nonneg (hbot x) hx_top
  have hα_mem : α ∈ Icc (0 : ℝ) 1 := adaptiveCgWeight_mem_Icc hS_nn hL.le (sq_nonneg _)
  have hstep := compositeObj_smul_add_one_sub_smul_le_of_forall_add_le hbot hg hx_top hpBar_top
    horacle hα_mem (hquad α hα_mem)
  have hdS : ‖pBar - x‖ = 0 → S = 0 := fun hd0 ↦ by
    obtain rfl : pBar = x := sub_eq_zero.1 (norm_eq_zero.1 hd0)
    exact toReal_compositeWolfeGap_eq_zero_of_forall_add_le_self hbot hx_top horacle
  linarith [adaptiveCgWeight_quad_le hL hdS hτ]

/-- **Universal `[0, 1]` dominance of exact line-search conditional-gradient steps.** If
`β ∈ [0, 1]` minimizes `s ↦ compositeObj f g (s • x + (1 - s) • pBar)` over `s ∈ [0, 1]`, then for
every `τ ∈ [0, 1]`,
`compositeObj f g (β • x + (1 - β) • pBar) ≤
  compositeObj f g x - (1 - τ) * (compositeWolfeGap df g x).toReal +
    (1 - τ) ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2`. -/
theorem compositeObj_lineSearch_le_of_forall_add_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ} {g : E → EReal} {L_f β τ : ℝ} {x pBar : E}
    (hbot : ∀ p, g p ≠ ⊥) (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2})
    (hx_top : g x ≠ ⊤) (hpBar_top : g pBar ≠ ⊤)
    (horacle : ∀ p : E, ((df x pBar : ℝ) : EReal) + g pBar ≤ ((df x p : ℝ) : EReal) + g p)
    (hquad : ∀ s ∈ Icc (0 : ℝ) 1, f (s • x + (1 - s) • pBar) ≤
      f x + (1 - s) * df x (pBar - x) + (1 - s) ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2)
    (hβ_line : ∀ s ∈ Icc (0 : ℝ) 1,
      compositeObj f g (β • x + (1 - β) • pBar) ≤ compositeObj f g (s • x + (1 - s) • pBar))
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    compositeObj f g (β • x + (1 - β) • pBar) ≤
      compositeObj f g x - (1 - τ) * (compositeWolfeGap df g x).toReal +
        (1 - τ) ^ 2 * L_f / 2 * ‖pBar - x‖ ^ 2 :=
  (hβ_line τ hτ).trans <| compositeObj_smul_add_one_sub_smul_le_of_forall_add_le hbot hg
    hx_top hpBar_top horacle hτ (hquad τ hτ)

end AdaptiveStepWeight

end BeckCompositeDescent

/-! ### Lipschitz perturbation stability of strongly convex and composite-proximal minimizers -/

section StronglyConvexPerturbation

section QuadGrowth

variable {E : Type*} [NormedAddCommGroup E]

/-- **Quantitative quadratic-growth perturbation bound (multiplicative form).** If `0 ≤ L`,
`μ / 2 * ‖x₂ - x₁‖ ^ 2 ≤ F₁ x₂ - F₁ x₁`, `μ / 2 * ‖x₁ - x₂‖ ^ 2 ≤ F₂ x₁ - F₂ x₂`, and
`|(F₁ x₁ - F₂ x₁) - (F₁ x₂ - F₂ x₂)| ≤ L * ‖x₁ - x₂‖`, then `μ * ‖x₁ - x₂‖ ≤ L`. -/
theorem mul_norm_sub_le_of_quad_growth_perturbation {F₁ F₂ : E → ℝ} {x₁ x₂ : E} {μ L : ℝ}
    (hL : 0 ≤ L) (hg₁ : μ / 2 * ‖x₂ - x₁‖ ^ 2 ≤ F₁ x₂ - F₁ x₁)
    (hg₂ : μ / 2 * ‖x₁ - x₂‖ ^ 2 ≤ F₂ x₁ - F₂ x₂)
    (hlip : |(F₁ x₁ - F₂ x₁) - (F₁ x₂ - F₂ x₂)| ≤ L * ‖x₁ - x₂‖) :
    μ * ‖x₁ - x₂‖ ≤ L := by
  by_cases hxy : x₁ = x₂
  · simpa [hxy] using hL
  · have hpos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    rw [norm_sub_rev x₂ x₁] at hg₁
    have habs : (F₁ x₂ - F₁ x₁) + (F₂ x₁ - F₂ x₂) ≤ |(F₁ x₁ - F₂ x₁) - (F₁ x₂ - F₂ x₂)| := by
      linarith [neg_le_abs ((F₁ x₁ - F₂ x₁) - (F₁ x₂ - F₂ x₂))]
    exact le_of_mul_le_mul_right (by nlinarith : (μ * ‖x₁ - x₂‖) * ‖x₁ - x₂‖ ≤ L * ‖x₁ - x₂‖) hpos

/-- **Quantitative quadratic-growth perturbation bound (division form).** For `0 < μ` and `0 ≤ L`,
quadratic growth at `(x₁, x₂)` and `|(F₁ x₁ - F₂ x₁) - (F₁ x₂ - F₂ x₂)| ≤ L * ‖x₁ - x₂‖` imply
`‖x₁ - x₂‖ ≤ L / μ`. -/
theorem norm_sub_le_div_of_quad_growth_perturbation {F₁ F₂ : E → ℝ} {x₁ x₂ : E} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 ≤ L) (hg₁ : μ / 2 * ‖x₂ - x₁‖ ^ 2 ≤ F₁ x₂ - F₁ x₁)
    (hg₂ : μ / 2 * ‖x₁ - x₂‖ ^ 2 ≤ F₂ x₁ - F₂ x₂)
    (hlip : |(F₁ x₁ - F₂ x₁) - (F₁ x₂ - F₂ x₂)| ≤ L * ‖x₁ - x₂‖) :
    ‖x₁ - x₂‖ ≤ L / μ :=
  (le_div_iff₀' hμ).2 (mul_norm_sub_le_of_quad_growth_perturbation hL hg₁ hg₂ hlip)

end QuadGrowth

section NormedSpaceStrongConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Constrained `StrongConvexOn` minimizer perturbation bound.** If `F₁, F₂ : E → ℝ` are
`μ`-strongly convex (`0 < μ`) on `C` with minimizers `x₁, x₂ ∈ C` and `F₁ - F₂` satisfies
`|(F₁ x₁ - F₂ x₁) - (F₁ x₂ - F₂ x₂)| ≤ L * ‖x₁ - x₂‖` (`0 ≤ L`), then `‖x₁ - x₂‖ ≤ L / μ`. -/
theorem norm_sub_le_div_of_strongConvexOn_isMinOn {C : Set E} {F₁ F₂ : E → ℝ} {x₁ x₂ : E}
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L) (hF₁ : StrongConvexOn C μ F₁)
    (hF₂ : StrongConvexOn C μ F₂) (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (hmin₁ : IsMinOn F₁ C x₁) (hmin₂ : IsMinOn F₂ C x₂)
    (hlip : |(F₁ x₁ - F₂ x₁) - (F₁ x₂ - F₂ x₂)| ≤ L * ‖x₁ - x₂‖) :
    ‖x₁ - x₂‖ ≤ L / μ :=
  norm_sub_le_div_of_quad_growth_perturbation hμ hL
    (by simpa only [norm_sub_rev] using hF₁.mul_norm_sub_sq_le_sub_of_isMinOn hx₁ hmin₁ hx₂)
    (by simpa only [norm_sub_rev] using hF₂.mul_norm_sub_sq_le_sub_of_isMinOn hx₂ hmin₂ hx₁) hlip

/-- `LipschitzOnWith` specialization of `norm_sub_le_div_of_strongConvexOn_isMinOn`. -/
theorem norm_sub_le_div_of_strongConvexOn_lipschitzOnWith {C : Set E} {F₁ F₂ : E → ℝ} {x₁ x₂ : E}
    {μ : ℝ} {K : ℝ≥0} (hμ : 0 < μ) (hF₁ : StrongConvexOn C μ F₁)
    (hF₂ : StrongConvexOn C μ F₂) (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (hmin₁ : IsMinOn F₁ C x₁) (hmin₂ : IsMinOn F₂ C x₂)
    (hlip : LipschitzOnWith K (F₁ - F₂) C) : ‖x₁ - x₂‖ ≤ (K : ℝ) / μ := by
  refine norm_sub_le_div_of_strongConvexOn_isMinOn hμ K.coe_nonneg hF₁ hF₂ hx₁ hx₂ hmin₁ hmin₂ ?_
  simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul x₁ hx₁ x₂ hx₂

/-- **Unconstrained `StrongConvexOn` minimizer perturbation bound:** if `F₁, F₂ : E → ℝ` are
`μ`-strongly convex on `Set.univ` (`0 < μ`), `x₁, x₂` minimize `F₁, F₂` on `Set.univ`, and `F₁ - F₂`
is `L`-Lipschitz (`0 ≤ L`), then `‖x₁ - x₂‖ ≤ L / μ`. -/
theorem norm_sub_le_div_of_strongConvexOn_univ {F₁ F₂ : E → ℝ} {x₁ x₂ : E} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 ≤ L) (hF₁ : StrongConvexOn univ μ F₁) (hF₂ : StrongConvexOn univ μ F₂)
    (hmin₁ : IsMinOn F₁ univ x₁) (hmin₂ : IsMinOn F₂ univ x₂)
    (hlip : ∀ x y : E, |(F₁ x - F₂ x) - (F₁ y - F₂ y)| ≤ L * ‖x - y‖) :
    ‖x₁ - x₂‖ ≤ L / μ :=
  norm_sub_le_div_of_strongConvexOn_isMinOn hμ hL hF₁ hF₂ (mem_univ x₁) (mem_univ x₂)
    hmin₁ hmin₂ (hlip x₁ x₂)

/-- `LipschitzWith` specialization of `norm_sub_le_div_of_strongConvexOn_univ`. -/
theorem norm_sub_le_div_of_strongConvexOn_lipschitzWith {F₁ F₂ : E → ℝ} {x₁ x₂ : E} {μ : ℝ}
    {K : ℝ≥0} (hμ : 0 < μ) (hF₁ : StrongConvexOn univ μ F₁) (hF₂ : StrongConvexOn univ μ F₂)
    (hmin₁ : IsMinOn F₁ univ x₁) (hmin₂ : IsMinOn F₂ univ x₂)
    (hlip : LipschitzWith K (F₁ - F₂)) : ‖x₁ - x₂‖ ≤ (K : ℝ) / μ :=
  norm_sub_le_div_of_strongConvexOn_lipschitzOnWith hμ hF₁ hF₂ (mem_univ x₁) (mem_univ x₂)
    hmin₁ hmin₂ hlip.lipschitzOnWith

end NormedSpaceStrongConvex

section InnerProductProxPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On any convex subset `C` of a real inner product space `H`, `u ↦ ‖u - x₀‖ ^ 2 / (2 * lam)` is
`(1 / lam)`-strongly convex for every `0 < lam`. -/
theorem strongConvexOn_norm_sub_sq_div {C : Set H} (hC : Convex ℝ C) (x₀ : H) {lam : ℝ}
    (hlam : 0 < lam) : StrongConvexOn C (1 / lam) (fun u ↦ ‖u - x₀‖ ^ 2 / (2 * lam)) := by
  rw [strongConvexOn_iff_convex]
  have hlin : (fun u : H ↦ ‖u - x₀‖ ^ 2 / (2 * lam) - (1 / lam) / 2 * ‖u‖ ^ 2) =
      fun u : H ↦ -(lam⁻¹ * ⟪u, x₀⟫) + ‖x₀‖ ^ 2 / (2 * lam) := by
    ext u; rw [norm_sub_sq_real]; have hne : lam ≠ 0 := hlam.ne'; field_simp; ring
  rw [hlin]
  refine ⟨hC, fun u _ v _ a b _ _ hab ↦ ?_⟩
  dsimp only
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, smul_eq_mul, smul_eq_mul]
  linear_combination (-(‖x₀‖ ^ 2 / (2 * lam))) * hab

/-- On `{u | h u ≠ ⊤}`, `u ↦ Γ u + (h u).toReal + ‖u - x₀‖ ^ 2 / (2 * lam)` is
`(1 / lam)`-strongly convex whenever `Γ` is convex on `{u | h u ≠ ⊤}`, `h` never takes `⊥` and has
convex real epigraph, and `0 < lam`. -/
theorem strongConvexOn_proxComposite_on_dom {Γ : H → ℝ} {h : H → EReal} {x₀ : H} {lam : ℝ}
    (hbot : ∀ u, h u ≠ ⊥) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hΓ : ConvexOn ℝ {u : H | h u ≠ ⊤} Γ) (hlam : 0 < lam) :
    StrongConvexOn {u : H | h u ≠ ⊤} (1 / lam)
      (fun u ↦ Γ u + (h u).toReal + ‖u - x₀‖ ^ 2 / (2 * lam)) := by
  have hdom : Convex ℝ {u : H | h u ≠ ⊤} := convex_setOf_ne_top hconv
  have hsum_conv : ConvexOn ℝ {u : H | h u ≠ ⊤} (fun u ↦ Γ u + (h u).toReal) :=
    hΓ.add (convexOn_toReal hconv hbot)
  have hunif := hsum_conv.uniformConvexOn_zero.add (strongConvexOn_norm_sub_sq_div hdom x₀ hlam)
  rwa [zero_add] at hunif

/-- **Extended-real composite-proximal perturbation bound (`‖x₁ - x₂‖ ≤ lam * L`).** Suppose `h`
never takes `⊥` and has convex real epigraph, `Γ₁, Γ₂ : H → ℝ` are convex on `{u | h u ≠ ⊤}`,
`0 < lam`, `0 ≤ L`, `x₁, x₂ ∈ {u | h u ≠ ⊤}` minimize
`u ↦ ((Γ_i u + ‖u - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) + h u` over `H`, and
`|(Γ₁ x₁ - Γ₂ x₁) - (Γ₁ x₂ - Γ₂ x₂)| ≤ L * ‖x₁ - x₂‖`. Then `‖x₁ - x₂‖ ≤ lam * L`. -/
theorem norm_sub_le_mul_of_prox_ereal_perturbation {Γ₁ Γ₂ : H → ℝ} {h : H → EReal}
    {x₀ x₁ x₂ : H} {lam L : ℝ} (hlam : 0 < lam) (hL : 0 ≤ L)
    (hbot : ∀ u, h u ≠ ⊥) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hΓ₁ : ConvexOn ℝ {u : H | h u ≠ ⊤} Γ₁) (hΓ₂ : ConvexOn ℝ {u : H | h u ≠ ⊤} Γ₂)
    (hx₁ : h x₁ ≠ ⊤) (hx₂ : h x₂ ≠ ⊤)
    (hmin₁ : ∀ u : H, ((Γ₁ x₁ + ‖x₁ - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) + h x₁ ≤
      ((Γ₁ u + ‖u - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) + h u)
    (hmin₂ : ∀ u : H, ((Γ₂ x₂ + ‖x₂ - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) + h x₂ ≤
      ((Γ₂ u + ‖u - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) + h u)
    (hlip : |(Γ₁ x₁ - Γ₂ x₁) - (Γ₁ x₂ - Γ₂ x₂)| ≤ L * ‖x₁ - x₂‖) :
    ‖x₁ - x₂‖ ≤ lam * L := by
  let F₁ : H → ℝ := fun u ↦ Γ₁ u + (h u).toReal + ‖u - x₀‖ ^ 2 / (2 * lam)
  let F₂ : H → ℝ := fun u ↦ Γ₂ u + (h u).toReal + ‖u - x₀‖ ^ 2 / (2 * lam)
  have hF₁_sc := strongConvexOn_proxComposite_on_dom (x₀ := x₀) hbot hconv hΓ₁ hlam
  have hF₂_sc := strongConvexOn_proxComposite_on_dom (x₀ := x₀) hbot hconv hΓ₂ hlam
  have hF₁_min : IsMinOn F₁ {u : H | h u ≠ ⊤} x₁ := isMinOn_iff.2 fun u hu ↦ by
    have h1 := (forall_coe_add_le_iff_forall_ne_top_le
      (ℓ := fun z ↦ Γ₁ z + ‖z - x₀‖ ^ 2 / (2 * lam)) hbot hx₁).1 hmin₁ u hu
    dsimp only [F₁]; linarith
  have hF₂_min : IsMinOn F₂ {u : H | h u ≠ ⊤} x₂ := isMinOn_iff.2 fun u hu ↦ by
    have h2 := (forall_coe_add_le_iff_forall_ne_top_le
      (ℓ := fun z ↦ Γ₂ z + ‖z - x₀‖ ^ 2 / (2 * lam)) hbot hx₂).1 hmin₂ u hu
    dsimp only [F₂]; linarith
  have hdiff : (F₁ x₁ - F₂ x₁) - (F₁ x₂ - F₂ x₂) = (Γ₁ x₁ - Γ₂ x₁) - (Γ₁ x₂ - Γ₂ x₂) := by
    dsimp only [F₁, F₂]; ring
  have hbound := norm_sub_le_div_of_strongConvexOn_isMinOn (one_div_pos.2 hlam) hL
    hF₁_sc hF₂_sc hx₁ hx₂ hF₁_min hF₂_min (by rwa [hdiff])
  have hdiv : L / (1 / lam) = lam * L := by field_simp [hlam.ne']
  rwa [hdiv] at hbound

/-- **Two-model `M`-Lipschitz composite-proximal stability (`‖x₁ - x₂‖ ≤ 2 * lam * M`).** When
both `Γ₁` and `Γ₂` are `M`-Lipschitz (`0 ≤ M`) on `{u | h u ≠ ⊤}`, the proximal minimizers `x₁, x₂`
satisfy `‖x₁ - x₂‖ ≤ 2 * lam * M`. -/
theorem norm_sub_le_two_mul_of_prox_ereal_lipschitz {Γ₁ Γ₂ : H → ℝ} {h : H → EReal}
    {x₀ x₁ x₂ : H} {lam M : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hbot : ∀ u, h u ≠ ⊥) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hΓ₁ : ConvexOn ℝ {u : H | h u ≠ ⊤} Γ₁) (hΓ₂ : ConvexOn ℝ {u : H | h u ≠ ⊤} Γ₂)
    (hx₁ : h x₁ ≠ ⊤) (hx₂ : h x₂ ≠ ⊤)
    (hmin₁ : ∀ u : H, ((Γ₁ x₁ + ‖x₁ - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) + h x₁ ≤
      ((Γ₁ u + ‖u - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) + h u)
    (hmin₂ : ∀ u : H, ((Γ₂ x₂ + ‖x₂ - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) + h x₂ ≤
      ((Γ₂ u + ‖u - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) + h u)
    (hlip₁ : ∀ u v : H, h u ≠ ⊤ → h v ≠ ⊤ → |Γ₁ u - Γ₁ v| ≤ M * ‖u - v‖)
    (hlip₂ : ∀ u v : H, h u ≠ ⊤ → h v ≠ ⊤ → |Γ₂ u - Γ₂ v| ≤ M * ‖u - v‖) :
    ‖x₁ - x₂‖ ≤ 2 * lam * M := by
  have hdiff_lip : |(Γ₁ x₁ - Γ₂ x₁) - (Γ₁ x₂ - Γ₂ x₂)| ≤ (2 * M) * ‖x₁ - x₂‖ := by
    rw [show (Γ₁ x₁ - Γ₂ x₁) - (Γ₁ x₂ - Γ₂ x₂) = (Γ₁ x₁ - Γ₁ x₂) - (Γ₂ x₁ - Γ₂ x₂) by ring]
    exact (abs_sub _ _).trans (by linarith [hlip₁ x₁ x₂ hx₁ hx₂, hlip₂ x₁ x₂ hx₁ hx₂])
  linarith [norm_sub_le_mul_of_prox_ereal_perturbation hlam (by positivity) hbot hconv hΓ₁ hΓ₂
    hx₁ hx₂ hmin₁ hmin₂ hdiff_lip]

end InnerProductProxPerturbation

end StronglyConvexPerturbation

/-! ### `[Nontrivial]` non-vacuity and `L / μ` sharpness witnesses -/

section Witnesses

/-- `[Nontrivial E]` witness exhibiting zero, finite strictly positive, and `⊤` values of
`compositeWolfeGap` for proper convex regularizers on any nontrivial real normed space `E`. -/
theorem exists_compositeWolfeGap_zero_pos_and_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (df : E → E →ₗ[ℝ] ℝ) (g : E → EReal) (x₀ x₁ : E),
      (∀ p, g p ≠ ⊥) ∧ Convex ℝ {q : E × ℝ | g q.1 ≤ q.2} ∧
        g x₀ ≠ ⊤ ∧ g x₁ ≠ ⊤ ∧
        compositeWolfeGap df g x₀ = 0 ∧
        compositeWolfeGap df g x₁ = 1 ∧
        compositeWolfeGap df 0 x₀ = ⊤ := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, _, hℓ_v⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.2 hv)
  have hℓ_pos : 0 < ℓ v := by rw [hℓ_v]; exact norm_pos_iff.2 hv
  set u : E := (ℓ v)⁻¹ • v
  have hℓ_u : ℓ u = 1 := by simp [u, inv_mul_cancel₀ hℓ_pos.ne']
  let C : Set E := segment ℝ 0 u
  let g : E → EReal := fun p ↦ if p ∈ C then (0 : EReal) else ⊤
  let df : E → E →ₗ[ℝ] ℝ := fun _ ↦ ℓ.toLinearMap
  have h0C : (0 : E) ∈ C := left_mem_segment ℝ 0 u
  have huC : u ∈ C := right_mem_segment ℝ 0 u
  have hbot : ∀ p, g p ≠ ⊥ := fun p ↦ by simp only [g]; split_ifs <;> simp
  have hg_conv : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2} := by
    change Convex ℝ {q : E × ℝ | (if q.1 ∈ C then ((0 : ℝ) : EReal) else ⊤) ≤ q.2}
    exact convexOn_iff_convex_epigraph_ite.1 (convexOn_const 0 (convex_segment 0 u))
  have hℓ_C : ∀ p ∈ C, 0 ≤ ℓ p ∧ ℓ p ≤ 1 := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    simp only [map_add, map_smul, map_zero, smul_eq_mul, mul_zero, zero_add, hℓ_u, mul_one]
    exact ⟨hb, by linarith⟩
  have hor : ∀ z p : E, ((df z 0 : ℝ) : EReal) + g 0 ≤ ((df z p : ℝ) : EReal) + g p := fun z p ↦ by
    by_cases hp : p ∈ C
    · simp only [df, g, h0C, hp, ↓reduceIte, map_zero, EReal.coe_zero, add_zero,
        ContinuousLinearMap.coe_coe, EReal.coe_nonneg]
      exact (hℓ_C p hp).1
    · simp [g, hp]
  have hg0 : g 0 ≠ ⊤ := by simp [g, h0C]
  have hgu : g u ≠ ⊤ := by simp [g, huC]
  refine ⟨df, g, 0, u, hbot, hg_conv, hg0, hgu, ?_, ?_, ?_⟩
  · rw [compositeWolfeGap_eq_coe_of_forall_add_le hbot hg0 hg0 (hor 0)]; simp [g, h0C]
  · rw [compositeWolfeGap_eq_coe_of_forall_add_le hbot hgu hg0 (hor u)]
    simp [df, g, h0C, huC, hℓ_u]
  · refine (EReal.eq_top_iff_forall_lt _).2 fun r ↦ ?_
    have hlt : (r : EReal) < ((r + 1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
    refine hlt.trans_le ?_
    have hle := le_compositeWolfeGap (df := df) (g := 0) (x := 0) (p := (-(r + 1)) • u)
      EReal.zero_ne_bot EReal.zero_ne_top EReal.zero_ne_bot EReal.zero_ne_top
    simpa [df, hℓ_u] using hle

/-- Active non-vacuity witness showing `adaptiveCgWeight` attains interior `(0, 1)` values as well
as both boundary endpoints `0` and `1`. -/
theorem exists_adaptiveCgWeight_interior_and_boundary :
    adaptiveCgWeight 2 1 1 = 1 / 2 ∧
      adaptiveCgWeight 2 4 1 = 0 ∧
      adaptiveCgWeight 2 0 1 = 1 := by
  refine ⟨?_, ?_, adaptiveCgWeight_zero_gap 2 1⟩ <;> { rw [adaptiveCgWeight_def]; norm_num }

/-- **Exact attainment sharpness witness for `‖x₁ - x₂‖ ≤ L / μ` on any nontrivial real inner
product space `H`.** For every `0 < μ` and `0 ≤ L`, there exist `μ`-strongly convex functions
`F₁, F₂ : H → ℝ` on `Set.univ` with global minimizers `x₁, x₂ : H` such that `F₁ - F₂` is
`L`-Lipschitz on `H` and `‖x₁ - x₂‖ = L / μ`. -/
theorem exists_strongConvexOn_isMinOn_norm_sub_eq_div
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L) :
    ∃ (F₁ F₂ : H → ℝ) (x₁ x₂ : H),
      StrongConvexOn univ μ F₁ ∧ StrongConvexOn univ μ F₂ ∧
        IsMinOn F₁ univ x₁ ∧ IsMinOn F₂ univ x₂ ∧
        (∀ x y : H, |(F₁ x - F₂ x) - (F₁ y - F₂ y)| ≤ L * ‖x - y‖) ∧
        ‖x₁ - x₂‖ = L / μ := by
  obtain ⟨e, he_norm⟩ : ∃ e : H, ‖e‖ = 1 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    refine ⟨‖v‖⁻¹ • v, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hvn), inv_mul_cancel₀ hvn.ne']
  let x₁ : H := 0
  let x₂ : H := (L / μ) • e
  let F₁ : H → ℝ := fun x ↦ μ / 2 * ‖x - x₁‖ ^ 2
  let F₂ : H → ℝ := fun x ↦ μ / 2 * ‖x - x₂‖ ^ 2
  have hsc : ∀ c : H, StrongConvexOn univ μ (fun x ↦ μ / 2 * ‖x - c‖ ^ 2) := fun c ↦ by
    have h1 := strongConvexOn_norm_sub_sq_div convex_univ c (inv_pos.2 hμ)
    have hfun : (fun u : H ↦ ‖u - c‖ ^ 2 / (2 * μ⁻¹)) = fun u : H ↦ μ / 2 * ‖u - c‖ ^ 2 := by
      ext u; field_simp [hμ.ne']
    rwa [one_div, inv_inv, hfun] at h1
  have hmin : ∀ c : H, IsMinOn (fun x ↦ μ / 2 * ‖x - c‖ ^ 2) univ c := fun c ↦
    isMinOn_iff.2 fun x _ ↦ by
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
  refine ⟨F₁, F₂, x₁, x₂, hsc x₁, hsc x₂, hmin x₁, hmin x₂, fun x y ↦ ?_, ?_⟩
  · have hx₂_norm : ‖(L / μ) • e‖ = L / μ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hL hμ.le), he_norm, mul_one]
    have hsub_pt : ∀ z : H, F₁ z - F₂ z = L * ⟪z, e⟫ - L ^ 2 / (2 * μ) := fun z ↦ by
      dsimp only [F₁, F₂, x₁, x₂]
      rw [sub_zero, norm_sub_sq_real z ((L / μ) • e), real_inner_smul_right, hx₂_norm]
      have hμ_ne : μ ≠ 0 := hμ.ne'
      field_simp; ring
    have hdiff : (F₁ x - F₂ x) - (F₁ y - F₂ y) = L * ⟪x - y, e⟫ := by
      rw [hsub_pt x, hsub_pt y, inner_sub_left]; ring
    rw [hdiff, abs_mul, abs_of_nonneg hL]
    have hcs := abs_real_inner_le_norm (x - y) e
    rw [he_norm, mul_one] at hcs
    exact mul_le_mul_of_nonneg_left hcs hL
  · dsimp only [x₁, x₂]
    rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hL hμ.le), he_norm, mul_one]

/-- **Sharpness of the constant `L / μ`:** on any nontrivial real inner product space `H`, for
every `0 < μ`, `0 ≤ L`, and `C < L / μ`, no universal bound `‖x₁ - x₂‖ ≤ C` holds across all
`μ`-strongly convex pairs with `L`-Lipschitz difference. -/
theorem not_forall_strongConvexOn_isMinOn_norm_sub_le_of_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    {μ L C : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L) (hC : C < L / μ) :
    ¬ (∀ (F₁ F₂ : H → ℝ) (x₁ x₂ : H),
      StrongConvexOn univ μ F₁ → StrongConvexOn univ μ F₂ →
        IsMinOn F₁ univ x₁ → IsMinOn F₂ univ x₂ →
        (∀ x y : H, |(F₁ x - F₂ x) - (F₁ y - F₂ y)| ≤ L * ‖x - y‖) →
        ‖x₁ - x₂‖ ≤ C) := by
  intro hall
  obtain ⟨F₁, F₂, x₁, x₂, hF₁, hF₂, hm₁, hm₂, hlip, heq⟩ :=
    exists_strongConvexOn_isMinOn_norm_sub_eq_div (H := H) hμ hL
  linarith [hall F₁ F₂ x₁ x₂ hF₁ hF₂ hm₁ hm₂ hlip]

end Witnesses

end Optimization

end
