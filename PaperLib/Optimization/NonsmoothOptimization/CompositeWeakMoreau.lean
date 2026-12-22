/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Composite Weakly Convex Functions, Subdifferential Coincidence, and Moreau Envelopes

Variational and proximal analysis of additive composite objectives `F(x) = f(x) + r(x)` on real
Hilbert spaces `H`, where `f : H → ℝ` is `ρ`-weakly convex (`NonsmoothOptimization.IsWeaklyConvex`)
and `r : H → EReal` is closed, convex, and proper (`NonsmoothOptimization.IsClosedConvexProper`):
- Regularity, quadratic shift epigraph convexity, and `(-ρ)`-geodesic convexity of `compositeObj`.
- Coincidence of `innerFrechetSubdiff`, `innerLimitingSubdiff`, and `strongSubdifferential (-ρ)`,
  global quadratic support, `ρ`-hypomonotonicity, Clarke-plus-convex and `C^1` sum rules.
- Composite Moreau envelope and proximal calculus for `0 < 1 - ρ * γ`: singleton resolvent,
  shifted convex reductions, `(1 - ρ * γ)⁻¹`-Lipschitz `proximalMap`, global differentiability and
  `max (γ⁻¹) (|ρ| / (1 - ρ * γ))`-Lipschitz gradient of `moreauEnvelope`, three-point descent,
  stationarity residual bounds, fixed-point equivalence, and near-stationarity certificates.
- Quadratic-plus-linear proximal-gradient splitting, constrained `charIndicator` specialization,
  and `[Nontrivial]` witnesses including sharpness at `ρ * γ = 1` and `ρ * γ > 1`.

## Main declarations

* `NonsmoothOptimization.compositeObj`, `NonsmoothOptimization.IsClosedConvexProper`,
  `NonsmoothOptimization.isClosedConvexProper_compositeObj_add_quad`,
  `NonsmoothOptimization.geodesicallyConvex_compositeObj`.
* `NonsmoothOptimization.innerFrechetSubdiff_compositeObj_eq_strongSubdifferential`,
  `NonsmoothOptimization.innerLimitingSubdiff_compositeObj_eq_strongSubdifferential`,
  `NonsmoothOptimization.innerLimitingSubdiff_compositeObj_eq_innerFrechetSubdiff`,
  `NonsmoothOptimization.mem_innerLimitingSubdiff_compositeObj_iff_quadratic_support`,
  `NonsmoothOptimization.compositeObj_subgradient_hypomonotone`,
  `NonsmoothOptimization.add_mem_innerFrechetSubdiff_compositeObj_of_mem_clarkeGradSet`,
  `NonsmoothOptimization.innerFrechetSubdiff_compositeObj_eq_add_of_hasFDerivAt`,
  `NonsmoothOptimization.innerLimitingSubdiff_compositeObj_eq_add_of_contDiffAt`.
* `NonsmoothOptimization.existsUnique_mem_moreauYosidaResolvent_compositeObj`,
  `NonsmoothOptimization.moreauEnvelope_compositeObj_eq_shifted`,
  `NonsmoothOptimization.proximalMap_compositeObj_eq_shifted`,
  `NonsmoothOptimization.lipschitzWith_proximalMap_compositeObj`,
  `NonsmoothOptimization.hasGradientAt_moreauEnvelope_compositeObj`,
  `NonsmoothOptimization.lipschitzWith_gradient_moreauEnvelope_compositeObj`,
  `NonsmoothOptimization.moreauEnvelope_compositeObj_add_le`,
  `NonsmoothOptimization.smul_sub_proximalMap_mem_innerLimitingSubdiff_compositeObj`,
  `NonsmoothOptimization.mul_infDist_innerLimitingSubdiff_proximalMap_compositeObj_le`,
  `NonsmoothOptimization.norm_sub_proximalMap_compositeObj_le`,
  `NonsmoothOptimization.proximalMap_compositeObj_eq_self_iff_zero_mem_innerLimitingSubdiff`,
  `NonsmoothOptimization.exists_near_subgradient_compositeObj_of_norm_gradient_moreauEnvelope_le`.
* `NonsmoothOptimization.proximalMap_compositeObj_eq_proximalMap_sub_smul_grad`,
  `NonsmoothOptimization.moreauEnvelope_compositeObj_eq_moreauEnvelope_sub_smul_grad`,
  `NonsmoothOptimization.isClosedConvexProper_charIndicator`,
  `NonsmoothOptimization.zero_mem_innerFrechetSubdiff_compositeObj_charIndicator_iff`,
  `NonsmoothOptimization.exists_nontrivial_isClosedConvexProper`,
  `NonsmoothOptimization.exists_nontrivial_not_isClosedConvexProper`,
  `NonsmoothOptimization.exists_nontrivial_compositeObj_moreau_witness`,
  `NonsmoothOptimization.not_subsingleton_and_not_differentiable_compositeObj_at_threshold`,
  `NonsmoothOptimization.moreauYosida_compositeObj_eq_bot_of_gt_threshold`.

## References

* Spyridon Pougkakiotis, Dionysios S. Kalogerias, *A Zeroth-order Proximal Stochastic Gradient
  Method for Weakly Convex Stochastic Optimization*, arXiv:2205.01633 (2022) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace NonsmoothOptimization

/-! ### Composite Objectives, Closed Convex Proper Regularizers, and Shifted Convexity -/

section CompositeDefs
variable {E : Type*}

/-- Additive extended-real composite objective `F(x) = (f x : EReal) + r x` combining a real-valued
component `f : E → ℝ` with an extended-real regularizer `r : E → EReal`. -/
@[expose] def compositeObj (f : E → ℝ) (r : E → EReal) (x : E) : EReal := (f x : EReal) + r x
/-- Definitional unfolding of `NonsmoothOptimization.compositeObj`. -/
theorem compositeObj_def (f : E → ℝ) (r : E → EReal) (x : E) :
    compositeObj f r x = (f x : EReal) + r x := rfl
@[simp, grind =] theorem compositeObj_apply (f : E → ℝ) (r : E → EReal) (x : E) :
    compositeObj f r x = (f x : EReal) + r x := rfl
/-- `compositeObj f r x = ⊥` if and only if `r x = ⊥`. -/
theorem compositeObj_eq_bot_iff {f : E → ℝ} {r : E → EReal} {x : E} :
    compositeObj f r x = ⊥ ↔ r x = ⊥ := by
  rw [compositeObj_apply, EReal.add_eq_bot_iff]; simp [EReal.coe_ne_bot]
/-- `compositeObj f r x = ⊤` if and only if `r x = ⊤`. -/
theorem compositeObj_eq_top_iff {f : E → ℝ} {r : E → EReal} {x : E} :
    compositeObj f r x = ⊤ ↔ r x = ⊤ := by
  rw [compositeObj_apply]; refine ⟨fun h ↦ ?_, fun hx ↦ by rw [hx, EReal.coe_add_top]⟩
  rcases eq_or_ne (r x) ⊤ with hx | hx; · exact hx
  rcases eq_or_ne (r x) ⊥ with hb | hb
  · rw [hb, EReal.add_bot] at h; exact absurd h (by simp)
  · rw [← EReal.coe_toReal hx hb, ← EReal.coe_add] at h; exact absurd h (EReal.coe_ne_top _)
/-- Whenever `r` avoids `⊥` everywhere, so does `compositeObj f r`. -/
theorem compositeObj_ne_bot {f : E → ℝ} {r : E → EReal} (hbot : ∀ x, r x ≠ ⊥) (x : E) :
    compositeObj f r x ≠ ⊥ := fun h ↦ hbot x (compositeObj_eq_bot_iff.1 h)
/-- Real-value extraction `(compositeObj f r x).toReal = f x + (r x).toReal` when `r x` is
finite. -/
theorem toReal_compositeObj {f : E → ℝ} {r : E → EReal} {x : E} (hb : r x ≠ ⊥) (ht : r x ≠ ⊤) :
    (compositeObj f r x).toReal = f x + (r x).toReal := by
  conv_lhs => rw [compositeObj_apply, ← EReal.coe_toReal ht hb, ← EReal.coe_add, EReal.toReal_coe]
/-- Coercion recovery `((f x + (r x).toReal : ℝ) : EReal) = compositeObj f r x` when `r x` is
finite. -/
theorem coe_add_toReal_eq_compositeObj {f : E → ℝ} {r : E → EReal} {x : E}
    (hb : r x ≠ ⊥) (ht : r x ≠ ⊤) :
    ((f x + (r x).toReal : ℝ) : EReal) = compositeObj f r x := by
  rw [compositeObj_apply, EReal.coe_add, EReal.coe_toReal ht hb]
/-- Properness of `r` transfers directly to `compositeObj f r` for any `f : E → ℝ`. -/
theorem isProper_compositeObj {f : E → ℝ} {r : E → EReal} (hr : TauCeti.IsProper r) :
    TauCeti.IsProper (compositeObj f r) :=
  let ⟨x₀, hx₀⟩ := hr.exists_ne_top
  TauCeti.isProper_iff.2 ⟨compositeObj_ne_bot hr.ne_bot, x₀,
    fun h ↦ hx₀ (compositeObj_eq_top_iff.1 h)⟩
/-- Pointwise evaluation of `compositeObj f (charIndicator C)` inside and outside `C`. -/
theorem compositeObj_charIndicator_eq (f : E → ℝ) (C : Set E) (x : E) :
    (x ∈ C → compositeObj f (VariationalAnalysis.charIndicator C) x = (f x : EReal)) ∧
      (x ∉ C → compositeObj f (VariationalAnalysis.charIndicator C) x = ⊤) :=
  ⟨fun hx ↦ by simp [compositeObj_apply, hx], fun hx ↦ by simp [compositeObj_apply, hx]⟩
end CompositeDefs

section ClosedConvexProper
variable {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]

/-- An extended-real functional `r : E → EReal` is *closed, convex, and proper* if it is proper
(`TauCeti.IsProper r`), lower semicontinuous, and has convex real epigraph
`{p : E × ℝ | r p.1 ≤ p.2}`. -/
@[expose] def IsClosedConvexProper (r : E → EReal) : Prop :=
  TauCeti.IsProper r ∧ LowerSemicontinuous r ∧ Convex ℝ {p : E × ℝ | r p.1 ≤ (p.2 : EReal)}
/-- Definitional unfolding of `NonsmoothOptimization.IsClosedConvexProper`. -/
theorem isClosedConvexProper_def (r : E → EReal) :
    IsClosedConvexProper r = (TauCeti.IsProper r ∧ LowerSemicontinuous r ∧
      Convex ℝ {p : E × ℝ | r p.1 ≤ (p.2 : EReal)}) := rfl
/-- Equivalence characterization of `NonsmoothOptimization.IsClosedConvexProper`. -/
theorem isClosedConvexProper_iff {r : E → EReal} :
    IsClosedConvexProper r ↔ TauCeti.IsProper r ∧ LowerSemicontinuous r ∧
      Convex ℝ {p : E × ℝ | r p.1 ≤ (p.2 : EReal)} := Iff.rfl
/-- Properness extracted from `IsClosedConvexProper`. -/
theorem IsClosedConvexProper.isProper {r : E → EReal} (hr : IsClosedConvexProper r) :
    TauCeti.IsProper r := hr.1
/-- Lower semicontinuity extracted from `IsClosedConvexProper`. -/
theorem IsClosedConvexProper.lowerSemicontinuous {r : E → EReal} (hr : IsClosedConvexProper r) :
    LowerSemicontinuous r := hr.2.1
/-- Epigraph convexity extracted from `IsClosedConvexProper`. -/
theorem IsClosedConvexProper.convex_epigraph {r : E → EReal} (hr : IsClosedConvexProper r) :
    Convex ℝ {p : E × ℝ | r p.1 ≤ (p.2 : EReal)} := hr.2.2
/-- A closed convex proper functional never takes the value `⊥`. -/
theorem IsClosedConvexProper.ne_bot {r : E → EReal} (hr : IsClosedConvexProper r) (x : E) :
    r x ≠ ⊥ := hr.1.ne_bot x
/-- A closed convex proper functional is finite (`≠ ⊤`) at some point. -/
theorem IsClosedConvexProper.exists_ne_top {r : E → EReal} (hr : IsClosedConvexProper r) :
    ∃ x₀ : E, r x₀ ≠ ⊤ := hr.1.exists_ne_top
/-- Characterization: `IsClosedConvexProper (charIndicator C)` holds iff `C` is nonempty, closed,
and convex. -/
theorem isClosedConvexProper_charIndicator_iff {C : Set E} :
    IsClosedConvexProper (VariationalAnalysis.charIndicator C) ↔
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C := by
  rw [isClosedConvexProper_iff, TauCeti.isProper_iff,
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff,
    VariationalAnalysis.convex_epigraph_charIndicator_iff]
  exact ⟨fun ⟨⟨_, x₀, hx₀⟩, hcl, hconv⟩ ↦
      ⟨⟨x₀, by by_contra hnot; exact hx₀ (by simp [hnot])⟩, hcl, hconv⟩,
    fun ⟨⟨x₀, hx₀⟩, hcl, hconv⟩ ↦
      ⟨⟨VariationalAnalysis.charIndicator_ne_bot C, x₀, by simp [hx₀]⟩, hcl, hconv⟩⟩
/-- For any nonempty closed convex set `C`, `VariationalAnalysis.charIndicator C` satisfies
`IsClosedConvexProper`. -/
theorem isClosedConvexProper_charIndicator {C : Set E}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) :
    IsClosedConvexProper (VariationalAnalysis.charIndicator C) :=
  isClosedConvexProper_charIndicator_iff.2 ⟨hne, hcl, hconv⟩
end ClosedConvexProper

section CompositeTopological
variable {E : Type*} [TopologicalSpace E]

private lemma lowerSemicontinuous_coe_ereal {f : E → ℝ} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x ↦ (f x : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
  induction y using EReal.rec with
  | bot => convert isOpen_univ using 1; ext x; simp [EReal.bot_lt_coe]
  | top => convert isOpen_empty using 1; ext x; simp
  | coe a => convert hf.isOpen_preimage a using 1; ext x; simp [EReal.coe_lt_coe_iff]

/-- If `f : E → ℝ` and `r : E → EReal` are lower semicontinuous, then `compositeObj f r` is lower
semicontinuous. -/
theorem lowerSemicontinuous_compositeObj {f : E → ℝ} {r : E → EReal}
    (hf : LowerSemicontinuous f) (hr : LowerSemicontinuous r) :
    LowerSemicontinuous (compositeObj f r) :=
  (lowerSemicontinuous_coe_ereal hf).add' hr fun x ↦
    EReal.continuousAt_add (.inl (EReal.coe_ne_top (f x))) (.inl (EReal.coe_ne_bot (f x)))
end CompositeTopological

section CompositeRegularity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma ereal_add_coe_le_coe_iff (z : EReal) (u v : ℝ) :
    z + (u : EReal) ≤ (v : EReal) ↔ z ≤ ((v - u : ℝ) : EReal) := by
  induction z using EReal.rec with
  | bot => simp
  | top =>
    rw [EReal.top_add_coe]
    exact ⟨fun h ↦ absurd (top_le_iff.1 h) (EReal.coe_ne_top _),
      fun h ↦ absurd (top_le_iff.1 h) (EReal.coe_ne_top _)⟩
  | coe s =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ereal_add_sub_coe_cancel (a : EReal) (c : ℝ) :
    a + (c : EReal) - (c : EReal) = a := by
  rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel,
    EReal.coe_zero, add_zero]

private lemma ereal_sub_add_coe_cancel (a : EReal) (c : ℝ) :
    a - (c : EReal) + (c : EReal) = a := by
  simpa [sub_eq_add_neg] using ereal_add_sub_coe_cancel a (-c)

private lemma ereal_sub_coe_le_iff (a b : EReal) (c : ℝ) :
    a - (c : EReal) ≤ b - (c : EReal) ↔ a ≤ b :=
  ⟨fun h ↦ by simpa [ereal_sub_add_coe_cancel] using add_le_add_left h (c : EReal),
   fun h ↦ EReal.sub_le_sub h le_rfl⟩

private lemma ereal_add_coe_le_iff (a b : EReal) (c : ℝ) :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
  simpa [sub_eq_add_neg] using ereal_sub_coe_le_iff a b (-c)

omit [InnerProductSpace ℝ H] in
private lemma compositeObj_add_quad_eq (ρ : ℝ) (f : H → ℝ) (r : H → EReal) (z : H) :
    compositeObj f r z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal) =
      r z + ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
  rw [compositeObj_apply, add_comm (f z : EReal) (r z), add_assoc, ← EReal.coe_add]

/-- **Shifted epigraph convexity of `compositeObj`**: if `f : H → ℝ` is `ρ`-weakly convex and
`r : H → EReal` has convex real epigraph, then `z ↦ compositeObj f r z + (ρ / 2) * ‖z‖ ^ 2` has
convex real epigraph. -/
theorem convex_epigraph_compositeObj_add_quad {ρ : ℝ} {f : H → ℝ} {r : H → EReal}
    (hf : IsWeaklyConvex ρ f) (hr : Convex ℝ {p : H × ℝ | r p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : H × ℝ |
      compositeObj f r p.1 + ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  rw [compositeObj_add_quad_eq, ereal_add_coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hcomb := hr (x := (p₁.1, p₁.2 - (f p₁.1 + ρ / 2 * ‖p₁.1‖ ^ 2)))
    (y := (p₂.1, p₂.2 - (f p₂.1 + ρ / 2 * ‖p₂.1‖ ^ 2))) hp₁ hp₂ ha hb hab
  have hfg := (isWeaklyConvex_iff.1 hf).2 (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hcomb hfg
  exact hcomb.trans (EReal.coe_le_coe_iff.2 (by linarith))

/-- **Geodesic `(-ρ)`-convexity of `compositeObj`**: if `f : H → ℝ` is `ρ`-weakly convex and
`r : H → EReal` avoids `⊥` with convex real epigraph, then `compositeObj f r` is
`(-ρ)`-geodesically convex on `H`. -/
theorem geodesicallyConvex_compositeObj {ρ : ℝ} {f : H → ℝ} {r : H → EReal}
    (hf : IsWeaklyConvex ρ f) (hbot : ∀ x, r x ≠ ⊥)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ (p.2 : EReal)}) :
    TauCeti.GeodesicallyConvex (-ρ) (compositeObj f r) := by
  rw [TauCeti.geodesicallyConvex_iff_convex_epigraph_sub (compositeObj_ne_bot hbot)]
  convert convex_epigraph_compositeObj_add_quad hf hconv using 1; ext p
  have hneg : -((-ρ / 2 * ‖p.1‖ ^ 2 : ℝ)) = ρ / 2 * ‖p.1‖ ^ 2 := by ring
  simp only [mem_ofPred_eq, sub_eq_add_neg, ← EReal.coe_neg, hneg]

/-- **Closed convex properness of the quadratically shifted composite objective**: if `f : H → ℝ`
is `ρ`-weakly convex and lower semicontinuous and `r : H → EReal` satisfies `IsClosedConvexProper`,
then `z ↦ compositeObj f r z + (ρ / 2) * ‖z‖ ^ 2` satisfies `IsClosedConvexProper`. -/
theorem isClosedConvexProper_compositeObj_add_quad {ρ : ℝ} {f : H → ℝ} {r : H → EReal}
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r) :
    IsClosedConvexProper (fun z ↦ compositeObj f r z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) := by
  have heq : (fun z ↦ compositeObj f r z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) =
      compositeObj (fun z ↦ f z + (ρ / 2) * ‖z‖ ^ 2) r := by
    ext z; rw [compositeObj_add_quad_eq, compositeObj_apply, add_comm]
  refine ⟨heq ▸ isProper_compositeObj hr.isProper, ?_,
    convex_epigraph_compositeObj_add_quad hf hr.convex_epigraph⟩
  rw [heq]; exact lowerSemicontinuous_compositeObj
    (hf_lsc.add ((continuous_const.mul (continuous_norm.pow 2)).lowerSemicontinuous))
    hr.lowerSemicontinuous
end CompositeRegularity

/-! ### Fréchet, Limiting, and Strong Subdifferential Coincidence for Weakly Convex Composites -/

section SubdiffEquivalence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasFDerivAt_half_norm_sq_innerSL (ρ : ℝ) (x : H) :
    HasFDerivAt (fun z : H ↦ (ρ / 2) * ‖z‖ ^ 2) (innerSL ℝ (ρ • x)) x := by
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (ρ / 2)).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring

private lemma toReal_add_le_of_mem_frechetSubdiff_convex {ψ : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    {y : H} {ζ : H →L[ℝ] ℝ} (hζ : ζ ∈ VariationalAnalysis.frechetSubdiff ψ y)
    {z : H} (hz : ψ z ≠ ⊤) : (ψ y).toReal + ζ (z - y) ≤ (ψ z).toReal := by
  rcases VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos.1 hζ with ⟨_, hy_top, hloc⟩
  by_contra! hgt
  have hzy_ne : z - y ≠ 0 := fun h0 ↦ by
    have hzy : z = y := sub_eq_zero.1 h0
    subst hzy; rw [sub_self, map_zero, add_zero] at hgt; exact lt_irrefl _ hgt
  have hnorm_pos : 0 < ‖z - y‖ := norm_pos_iff.2 hzy_ne
  set gap : ℝ := (ψ y).toReal + ζ (z - y) - (ψ z).toReal
  have hgap : 0 < gap := sub_pos.2 hgt
  obtain ⟨δ, hδ, hball⟩ := hloc (gap / (2 * ‖z - y‖)) (div_pos hgap (by positivity))
  set t : ℝ := min (1 / 2) (δ / (2 * ‖z - y‖))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))
  set w : H := (1 - t) • y + t • z
  have hwy : w - y = t • (z - y) := by simp only [w]; module
  have hw_norm : ‖w - y‖ < δ := by
    rw [hwy, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖z - y‖ ≤ (δ / (2 * ‖z - y‖)) * ‖z - y‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
      _ = δ / 2 := by field_simp [hnorm_pos.ne']
      _ < δ := half_lt_self hδ
  have hepi : ψ w ≤ (((1 - t) * (ψ y).toReal + t * (ψ z).toReal : ℝ) : EReal) :=
    hconv (x := (y, (ψ y).toReal)) (y := (z, (ψ z).toReal))
      (by simp [EReal.le_coe_toReal hy_top]) (by simp [EReal.le_coe_toReal hz]) h1t ht_pos.le
      (by ring)
  have hchain := EReal.coe_le_coe_iff.1 ((hball w hw_norm).trans hepi)
  rw [hwy, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le,
    show (gap / (2 * ‖z - y‖)) * (t * ‖z - y‖) = t * (gap / 2) by field_simp [hnorm_pos.ne']]
    at hchain
  have hmul : t * gap ≤ t * (gap / 2) := by simp only [gap] at hchain ⊢; linarith
  linarith [le_of_mul_le_mul_left hmul ht_pos]

private lemma compositeObj_quad_support_of_mem_frechetSubdiff {ρ : ℝ} {f : H → ℝ} {r : H → EReal}
    (hf : IsWeaklyConvex ρ f) (hbot : ∀ z, r z ≠ ⊥)
    (hconv : Convex ℝ {p : H × ℝ | r p.1 ≤ (p.2 : EReal)})
    {y : H} {ξ : H →L[ℝ] ℝ} (hξ : ξ ∈ VariationalAnalysis.frechetSubdiff (compositeObj f r) y)
    {z : H} (hz : compositeObj f r z ≠ ⊤) :
    (compositeObj f r y).toReal + ξ (z - y) - (ρ / 2) * ‖z - y‖ ^ 2 ≤
      (compositeObj f r z).toReal := by
  set ψ : H → EReal := fun w ↦ compositeObj f r w + ((ρ / 2 * ‖w‖ ^ 2 : ℝ) : EReal)
  have hζ : ξ + innerSL ℝ (ρ • y) ∈ VariationalAnalysis.frechetSubdiff ψ y := by
    rw [VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      (hasFDerivAt_half_norm_sq_innerSL ρ y), add_sub_cancel_right]; exact hξ
  have hy_top : compositeObj f r y ≠ ⊤ := (VariationalAnalysis.mem_frechetSubdiff_iff.1 hξ).2.1
  have hglob := toReal_add_le_of_mem_frechetSubdiff_convex
    (convex_epigraph_compositeObj_add_quad hf hconv) hζ
    (EReal.add_ne_top hz (EReal.coe_ne_top _))
  have hψy_val : (ψ y).toReal = (compositeObj f r y).toReal + (ρ / 2) * ‖y‖ ^ 2 := by
    conv_lhs => simp only [ψ]; rw [← EReal.coe_toReal hy_top (compositeObj_ne_bot hbot y),
      ← EReal.coe_add, EReal.toReal_coe]
  have hψz_val : (ψ z).toReal = (compositeObj f r z).toReal + (ρ / 2) * ‖z‖ ^ 2 := by
    conv_lhs => simp only [ψ]; rw [← EReal.coe_toReal hz (compositeObj_ne_bot hbot z),
      ← EReal.coe_add, EReal.toReal_coe]
  rw [hψy_val, hψz_val, add_apply, innerSL_apply_apply, real_inner_smul_left] at hglob
  have hnorm_id : ‖z‖ ^ 2 - ‖y‖ ^ 2 - 2 * ⟪y, z - y⟫ = ‖z - y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm y z]; ring
  linarith [show (ρ / 2) * ‖z‖ ^ 2 - (ρ / 2) * ‖y‖ ^ 2 - ρ * ⟪y, z - y⟫ =
    (ρ / 2) * ‖z - y‖ ^ 2 by rw [← hnorm_id]; ring]

private lemma strongSubdifferential_subset_innerFrechetSubdiff (lam : ℝ) (Φ : H → EReal) (x : H) :
    TauCeti.strongSubdifferential lam Φ x ⊆ VariationalAnalysis.innerFrechetSubdiff Φ x := by
  intro v hv
  rcases TauCeti.mem_strongSubdifferential_iff.1 hv with ⟨hb, ht, hle⟩
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨hb, ht, fun ε hε ↦ ⟨2 * ε / (|lam| + 1), div_pos (by positivity) (by positivity),
    fun y hy ↦ (?_ : _ ≤ _).trans (hle y)⟩⟩
  conv_rhs => rw [← EReal.coe_toReal ht hb]
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hlt : (|lam| + 1) * ‖y - x‖ ≤ 2 * ε :=
    (le_div_iff₀' (by positivity : (0 : ℝ) < |lam| + 1)).1 hy.le
  have hmul1 : (|lam| / 2) * ‖y - x‖ ≤ ε := by nlinarith [norm_nonneg (y - x), abs_nonneg lam]
  have hquad : -(lam / 2 * ‖y - x‖ ^ 2) ≤ ε * ‖y - x‖ :=
    calc -(lam / 2 * ‖y - x‖ ^ 2)
        ≤ (|lam| / 2) * ‖y - x‖ ^ 2 := by nlinarith [neg_le_abs lam, sq_nonneg ‖y - x‖]
      _ = ((|lam| / 2) * ‖y - x‖) * ‖y - x‖ := by ring
      _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hmul1 (norm_nonneg _)
  linarith

/-- **Quadratic shift characterization of `strongSubdifferential (-ρ)` for `compositeObj`**. -/
theorem mem_strongSubdifferential_compositeObj_iff_mem_subdifferential_add_quad
    {ρ : ℝ} {f : H → ℝ} {r : H → EReal} {x v : H} :
    v ∈ TauCeti.strongSubdifferential (-ρ) (compositeObj f r) x ↔
      v + ρ • x ∈ TauCeti.subdifferential (innerₗ H)
        (fun z ↦ compositeObj f r z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x := by
  rw [TauCeti.mem_strongSubdifferential_iff_mem_subdifferential_sub, neg_smul, sub_neg_eq_add]
  have hfun : (fun z ↦ compositeObj f r z - ((-ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) =
      fun z ↦ compositeObj f r z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal) := by
    ext z; rw [sub_eq_add_neg, ← EReal.coe_neg]; congr 2; ring
  rw [hfun]

/-- **Coincidence of `innerLimitingSubdiff` and `strongSubdifferential (-ρ)`** for `ρ`-weakly
convex `f : H → ℝ` and `IsClosedConvexProper r`. -/
theorem innerLimitingSubdiff_compositeObj_eq_strongSubdifferential
    {ρ : ℝ} {f : H → ℝ} {r : H → EReal}
    (hf : IsWeaklyConvex ρ f) (hr : IsClosedConvexProper r) (x : H) :
    VariationalAnalysis.innerLimitingSubdiff (compositeObj f r) x =
      TauCeti.strongSubdifferential (-ρ) (compositeObj f r) x := by
  refine Subset.antisymm ?_
    ((strongSubdifferential_subset_innerFrechetSubdiff (-ρ) (compositeObj f r) x).trans
      (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ x))
  intro g hg
  rcases VariationalAnalysis.mem_limitingSubdiff_iff.1
    (VariationalAnalysis.mem_innerLimitingSubdiff_iff.1 hg) with ⟨hb, ht, u, η, hmem, hu, hval, hη⟩
  rw [TauCeti.mem_strongSubdifferential_iff]
  refine ⟨hb, ht, fun z ↦ ?_⟩
  rcases eq_or_ne (compositeObj f r z) ⊤ with hzt | hzt; · rw [hzt]; exact le_top
  rw [← EReal.coe_toReal ht hb, ← EReal.coe_toReal hzt (compositeObj_ne_bot hr.ne_bot z),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hstep : ∀ n, (compositeObj f r (u n)).toReal + η n (z - u n) - (ρ / 2) * ‖z - u n‖ ^ 2 ≤
      (compositeObj f r z).toReal := fun n ↦
    compositeObj_quad_support_of_mem_frechetSubdiff hf hr.ne_bot hr.convex_epigraph (hmem n) hzt
  have happ : Tendsto (fun n ↦ η n (z - u n)) atTop (𝓝 ((innerSL ℝ g) (z - x))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (innerSL ℝ g, z - x)).comp
      (hη.prodMk_nhds (tendsto_const_nhds.sub hu))
  have hquad : Tendsto (fun n ↦ (ρ / 2) * ‖z - u n‖ ^ 2) atTop (𝓝 ((ρ / 2) * ‖z - x‖ ^ 2)) :=
    (((continuous_const.sub continuous_id).norm.pow 2).const_mul
      (ρ / 2)).continuousAt.tendsto.comp hu
  have hlim := le_of_tendsto ((hval.add happ).sub hquad) (Eventually.of_forall hstep)
  rw [innerSL_apply_apply] at hlim; linarith

/-- **Coincidence of `innerFrechetSubdiff` and `strongSubdifferential (-ρ)`** for `ρ`-weakly
convex `f : H → ℝ` and `IsClosedConvexProper r`. -/
theorem innerFrechetSubdiff_compositeObj_eq_strongSubdifferential
    {ρ : ℝ} {f : H → ℝ} {r : H → EReal}
    (hf : IsWeaklyConvex ρ f) (hr : IsClosedConvexProper r) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x =
      TauCeti.strongSubdifferential (-ρ) (compositeObj f r) x :=
  Subset.antisymm
    ((VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ x).trans
      (innerLimitingSubdiff_compositeObj_eq_strongSubdifferential hf hr x).subset)
    (strongSubdifferential_subset_innerFrechetSubdiff (-ρ) (compositeObj f r) x)

/-- **Lower subdifferential regularity of weakly convex composites**: limiting and Fréchet
subdifferentials of `compositeObj f r` coincide at every `x : H`. -/
theorem innerLimitingSubdiff_compositeObj_eq_innerFrechetSubdiff
    {ρ : ℝ} {f : H → ℝ} {r : H → EReal}
    (hf : IsWeaklyConvex ρ f) (hr : IsClosedConvexProper r) (x : H) :
    VariationalAnalysis.innerLimitingSubdiff (compositeObj f r) x =
      VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x := by
  rw [innerLimitingSubdiff_compositeObj_eq_strongSubdifferential hf hr x,
    innerFrechetSubdiff_compositeObj_eq_strongSubdifferential hf hr x]

/-- Convexity of `innerLimitingSubdiff (compositeObj f r) x`. -/
theorem convex_innerLimitingSubdiff_compositeObj {ρ : ℝ} {f : H → ℝ} {r : H → EReal}
    (hf : IsWeaklyConvex ρ f) (hr : IsClosedConvexProper r) (x : H) :
    Convex ℝ (VariationalAnalysis.innerLimitingSubdiff (compositeObj f r) x) := by
  rw [innerLimitingSubdiff_compositeObj_eq_innerFrechetSubdiff hf hr x]
  exact VariationalAnalysis.convex_innerFrechetSubdiff _ x

/-- For `IsClosedConvexProper r`,
`innerFrechetSubdiff r x = TauCeti.subdifferential (innerₗ H) r x`. -/
theorem innerFrechetSubdiff_eq_subdifferential_of_isClosedConvexProper {r : H → EReal}
    (hr : IsClosedConvexProper r) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff r x = TauCeti.subdifferential (innerₗ H) r x := by
  have h0_wc : IsWeaklyConvex 0 (fun _ : H ↦ (0 : ℝ)) := by
    simpa [isWeaklyConvex_iff] using
      convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set H))
  have h0 := innerFrechetSubdiff_compositeObj_eq_strongSubdifferential h0_wc hr x
  rw [show compositeObj (fun _ : H ↦ (0 : ℝ)) r = r from by ext z; simp] at h0
  ext v; rw [h0, neg_zero, TauCeti.mem_strongSubdifferential_iff_mem_subdifferential_sub]; simp

/-- For `IsClosedConvexProper r`,
`innerLimitingSubdiff r x = TauCeti.subdifferential (innerₗ H) r x`. -/
theorem innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper {r : H → EReal}
    (hr : IsClosedConvexProper r) (x : H) :
    VariationalAnalysis.innerLimitingSubdiff r x = TauCeti.subdifferential (innerₗ H) r x := by
  rw [← innerFrechetSubdiff_eq_subdifferential_of_isClosedConvexProper hr x]
  have h0_wc : IsWeaklyConvex 0 (fun _ : H ↦ (0 : ℝ)) := by
    simpa [isWeaklyConvex_iff] using
      convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set H))
  simpa [show compositeObj (fun _ : H ↦ (0 : ℝ)) r = r from by ext z; simp] using
    innerLimitingSubdiff_compositeObj_eq_innerFrechetSubdiff h0_wc hr x

/-- **Global quadratic support characterization of `innerFrechetSubdiff (compositeObj f r)`**. -/
theorem mem_innerFrechetSubdiff_compositeObj_iff_quadratic_support
    {ρ : ℝ} {f : H → ℝ} {r : H → EReal}
    (hf : IsWeaklyConvex ρ f) (hr : IsClosedConvexProper r) {x v : H} :
    v ∈ VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x ↔
      r x ≠ ⊤ ∧ ∀ y : H,
        compositeObj f r x + ((⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤
          compositeObj f r y := by
  rw [innerFrechetSubdiff_compositeObj_eq_strongSubdifferential hf hr x,
    TauCeti.mem_strongSubdifferential_iff]
  simp only [compositeObj_ne_bot hr.ne_bot x, not_false_eq_true, true_and, ne_eq,
    compositeObj_eq_top_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
  rw [show (-ρ) / 2 * ‖y - x‖ ^ 2 = -((ρ / 2) * ‖y - x‖ ^ 2) by ring, ← sub_eq_add_neg]

/-- **Global quadratic support characterization of `innerLimitingSubdiff (compositeObj f r)`**. -/
theorem mem_innerLimitingSubdiff_compositeObj_iff_quadratic_support
    {ρ : ℝ} {f : H → ℝ} {r : H → EReal}
    (hf : IsWeaklyConvex ρ f) (hr : IsClosedConvexProper r) {x v : H} :
    v ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f r) x ↔
      r x ≠ ⊤ ∧ ∀ y : H,
        compositeObj f r x + ((⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤
          compositeObj f r y := by
  rw [innerLimitingSubdiff_compositeObj_eq_innerFrechetSubdiff hf hr x,
    mem_innerFrechetSubdiff_compositeObj_iff_quadratic_support hf hr]

/-- Real-valued global quadratic support inequality on `r y ≠ ⊤` for any
`v ∈ innerLimitingSubdiff (compositeObj f r) x`. -/
theorem toReal_compositeObj_add_le_of_mem_innerLimitingSubdiff
    {ρ : ℝ} {f : H → ℝ} {r : H → EReal}
    (hf : IsWeaklyConvex ρ f) (hr : IsClosedConvexProper r) {x y v : H}
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f r) x) (hy : r y ≠ ⊤) :
    f x + (r x).toReal + ⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 ≤ f y + (r y).toReal := by
  obtain ⟨hx_top, hle⟩ := (mem_innerLimitingSubdiff_compositeObj_iff_quadratic_support hf hr).1 hv
  have hy_ineq := hle y
  rw [← coe_add_toReal_eq_compositeObj (hr.ne_bot x) hx_top,
    ← coe_add_toReal_eq_compositeObj (hr.ne_bot y) hy, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hy_ineq
  linarith

/-- **`ρ`-hypomonotonicity of `innerLimitingSubdiff (compositeObj f r)`**. -/
theorem compositeObj_subgradient_hypomonotone {ρ : ℝ} {f : H → ℝ} {r : H → EReal}
    (hf : IsWeaklyConvex ρ f) (hr : IsClosedConvexProper r) {x y v w : H}
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f r) x)
    (hw : w ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f r) y) :
    -ρ * ‖x - y‖ ^ 2 ≤ ⟪v - w, x - y⟫ := by
  have hx_top := ((mem_innerLimitingSubdiff_compositeObj_iff_quadratic_support hf hr).1 hv).1
  have hy_top := ((mem_innerLimitingSubdiff_compositeObj_iff_quadratic_support hf hr).1 hw).1
  have h1 := toReal_compositeObj_add_le_of_mem_innerLimitingSubdiff hf hr hv hy_top
  have h2 := toReal_compositeObj_add_le_of_mem_innerLimitingSubdiff hf hr hw hx_top
  rw [norm_sub_rev y x] at h1
  linarith [show ⟪v, y - x⟫ + ⟪w, x - y⟫ = -⟪v - w, x - y⟫ by
    rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring]

/-- Membership form of smooth Fréchet perturbation under `HasFDerivAt f (innerSL ℝ g) x`. -/
theorem mem_innerFrechetSubdiff_compositeObj_iff_of_hasFDerivAt {f : H → ℝ} {r : H → EReal}
    {x g v : H} (hf : HasFDerivAt f (innerSL ℝ g) x) :
    v ∈ VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x ↔
      v - g ∈ VariationalAnalysis.innerFrechetSubdiff r x := by
  have hcomm : compositeObj f r = fun y ↦ r y + (f y : EReal) := by
    ext y; rw [compositeObj_apply, add_comm]
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_innerFrechetSubdiff_iff, hcomm,
    VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hf, ← map_sub]

/-- **Exact smooth Fréchet subdifferential sum rule**: if `HasFDerivAt f (innerSL ℝ g) x`, then
`innerFrechetSubdiff (compositeObj f r) x = (fun w ↦ g + w) '' innerFrechetSubdiff r x`. -/
theorem innerFrechetSubdiff_compositeObj_eq_add_of_hasFDerivAt {f : H → ℝ} {r : H → EReal}
    {x g : H} (hf : HasFDerivAt f (innerSL ℝ g) x) :
    VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x =
      (fun w ↦ g + w) '' VariationalAnalysis.innerFrechetSubdiff r x := by
  ext v; rw [mem_innerFrechetSubdiff_compositeObj_iff_of_hasFDerivAt hf]
  exact ⟨fun hv ↦ ⟨v - g, hv, add_sub_cancel _ _⟩,
    fun ⟨w, hw, hwv⟩ ↦ hwv ▸ by simpa only [add_sub_cancel_left] using hw⟩

/-- **Constrained variational-inequality stationarity characterization** for nonempty closed convex
`C` and `HasFDerivAt f (innerSL ℝ g) x`. -/
theorem zero_mem_innerFrechetSubdiff_compositeObj_charIndicator_iff
    {f : H → ℝ} {C : Set H} {x g : H}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C)
    (hf : HasFDerivAt f (innerSL ℝ g) x) :
    (0 : H) ∈ VariationalAnalysis.innerFrechetSubdiff
        (compositeObj f (VariationalAnalysis.charIndicator C)) x ↔
      x ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪g, y - x⟫ := by
  rw [mem_innerFrechetSubdiff_compositeObj_iff_of_hasFDerivAt hf, zero_sub,
    innerFrechetSubdiff_eq_subdifferential_of_isClosedConvexProper
      (isClosedConvexProper_charIndicator hne hcl hconv) x, TauCeti.mem_subdifferential_iff]
  by_cases hx : x ∈ C
  · simp only [hx, VariationalAnalysis.charIndicator_of_mem, ne_eq, EReal.zero_ne_bot,
      not_false_eq_true, EReal.zero_ne_top, zero_add, innerₗ_apply_apply, inner_neg_right, true_and]
    refine ⟨fun h y hy ↦ ?_, fun h y ↦ ?_⟩
    · have hy' := h y
      rw [VariationalAnalysis.charIndicator_of_mem hy, ← EReal.coe_zero, EReal.coe_le_coe_iff,
        real_inner_comm] at hy'; linarith
    · by_cases hy : y ∈ C
      · rw [VariationalAnalysis.charIndicator_of_mem hy, ← EReal.coe_zero, EReal.coe_le_coe_iff,
          real_inner_comm]; linarith [h y hy]
      · rw [VariationalAnalysis.charIndicator_of_notMem hy]; exact le_top
  · simp [hx]

section CompleteSubdiffRules
variable [CompleteSpace H]

/-- **Clarke-plus-convex subdifferential sum inclusion**. -/
theorem add_mem_innerFrechetSubdiff_compositeObj_of_mem_clarkeGradSet
    {ρ : ℝ} {f : H → ℝ} {r : H → EReal} {x vf vr : H}
    (hf : IsWeaklyConvex ρ f) (hcont : Continuous f) (hbot : ∀ z, r z ≠ ⊥)
    (hvf : vf ∈ clarkeGradSet f x) (hvr : vr ∈ TauCeti.subdifferential (innerₗ H) r x) :
    vf + vr ∈ VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x := by
  refine strongSubdifferential_subset_innerFrechetSubdiff (-ρ) (compositeObj f r) x ?_
  have hrx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hvr
  rw [TauCeti.mem_strongSubdifferential_iff]
  refine ⟨compositeObj_ne_bot hbot x, fun h ↦ hrx_top (compositeObj_eq_top_iff.1 h), fun y ↦ ?_⟩
  rcases eq_or_ne (r y) ⊤ with hry | hry
  · rw [show compositeObj f r y = ⊤ by simp [compositeObj_apply, hry]]; exact le_top
  have hsub_f := hf.subgradient_le hcont hvf y
  have hsub_r := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hvr hry
  rw [innerₗ_apply_apply, real_inner_comm] at hsub_r
  rw [← coe_add_toReal_eq_compositeObj (hbot x) hrx_top,
    ← coe_add_toReal_eq_compositeObj (hbot y) hry, ← EReal.coe_add, EReal.coe_le_coe_iff,
    inner_add_left]; linarith

/-- **Exact `C^1` limiting subdifferential sum rule** on a Hilbert space `H`. -/
theorem innerLimitingSubdiff_compositeObj_eq_add_of_contDiffAt {f : H → ℝ} {r : H → EReal} {x : H}
    (hf : ContDiffAt ℝ 1 f x) :
    VariationalAnalysis.innerLimitingSubdiff (compositeObj f r) x =
      (fun w ↦ ∇ f x + w) '' VariationalAnalysis.innerLimitingSubdiff r x := by
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hcont : ContinuousAt (fderiv ℝ f) x := hf.continuousAt_fderiv (by simp)
  have hfderiv : fderiv ℝ f x = innerSL ℝ (∇ f x) :=
    (hf.differentiableAt (by simp)).hasGradientAt.hasFDerivAt.fderiv
  have hcomm : compositeObj f r = fun y ↦ r y + (f y : EReal) := by
    ext y; rw [compositeObj_apply, add_comm]
  ext v
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, hcomm,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_continuousAt_fderiv hdiff hcont,
    hfderiv, ← map_sub, ← VariationalAnalysis.mem_innerLimitingSubdiff_iff]
  exact ⟨fun hv ↦ ⟨v - ∇ f x, hv, add_sub_cancel _ _⟩,
    fun ⟨w, hw, hwv⟩ ↦ hwv ▸ by simpa only [add_sub_cancel_left] using hw⟩

/-- **Exact `C^1` + convex regularizer limiting subdifferential sum rule** on a Hilbert space. -/
theorem innerLimitingSubdiff_compositeObj_eq_add_subdifferential_of_contDiffAt
    {f : H → ℝ} {r : H → EReal} {x : H} (hf : ContDiffAt ℝ 1 f x) (hr : IsClosedConvexProper r) :
    VariationalAnalysis.innerLimitingSubdiff (compositeObj f r) x =
      (fun w ↦ ∇ f x + w) '' TauCeti.subdifferential (innerₗ H) r x := by
  rw [innerLimitingSubdiff_compositeObj_eq_add_of_contDiffAt hf,
    innerLimitingSubdiff_eq_subdifferential_of_isClosedConvexProper hr x]
end CompleteSubdiffRules
end SubdiffEquivalence

/-! ### Composite Weakly Convex Moreau Envelope and Proximal Calculus -/

section CompositeMoreauEnvelope
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ρ : ℝ} {f : H → ℝ} {r : H → EReal} {γ : ℝ≥0}

private abbrev shiftedStep (ρ : ℝ) (γ : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))
private lemma shiftedStep_pos (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) : 0 < shiftedStep ρ γ :=
  Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hγ) hργ)
private lemma coe_shiftedStep (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) :
    (shiftedStep ρ γ : ℝ) = (γ : ℝ) / (1 - ρ * (γ : ℝ)) :=
  Real.coe_toNNReal _ (div_pos (NNReal.coe_pos.2 hγ) hργ).le

omit [CompleteSpace H] in
private lemma penalized_compositeObj_eq_shifted (hbot : ∀ z, r z ≠ ⊥) (hγ : 0 < γ)
    (hργ : 0 < 1 - ρ * (γ : ℝ)) (x z : H) :
    compositeObj f r z + (edist x z ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞) =
      (compositeObj f r z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal) +
        (edist ((1 - ρ * (γ : ℝ))⁻¹ • x) z ^ 2 /
          (2 * ((shiftedStep ρ γ : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞)) -
        ((ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hσ := shiftedStep_pos hγ hργ; have hσ_coe := coe_shiftedStep hγ hργ
  set α : ℝ := 1 - ρ * (γ : ℝ)
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ, dist_eq_norm, dist_eq_norm]
  rcases eq_or_ne (r z) ⊤ with hrz | hrz
  · rw [compositeObj_apply, hrz, EReal.coe_add_top, EReal.top_add_coe, EReal.top_add_coe,
      EReal.top_add_coe, EReal.top_sub_coe]
  · rw [← coe_add_toReal_eq_compositeObj (hbot z) hrz, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    have hsum_eq : -(ρ / 2) + (2 * (γ : ℝ))⁻¹ = α / (2 * γ) := by simp only [α]; field_simp; ring
    have hcs := TauCeti.mul_norm_sq_add_mul_norm_sub_sq (a := -(ρ / 2)) (b := (2 * (γ : ℝ))⁻¹)
      (hsum_eq ▸ div_ne_zero hργ.ne' (by positivity)) x z
    rw [show (2 * (γ : ℝ))⁻¹ / (-(ρ / 2) + (2 * (γ : ℝ))⁻¹) = α⁻¹ by
          simp only [α]; field_simp; ring,
        show -(ρ / 2) * (2 * (γ : ℝ))⁻¹ / (-(ρ / 2) + (2 * (γ : ℝ))⁻¹) = -(ρ / (2 * α)) by
          rw [hsum_eq]; field_simp,
        show -(ρ / 2) + (2 * (γ : ℝ))⁻¹ = (2 * (shiftedStep ρ γ : ℝ))⁻¹ by
          rw [hσ_coe]; field_simp; ring,
        norm_sub_rev z (α⁻¹ • x)] at hcs
    linarith [show (2 * (shiftedStep ρ γ : ℝ))⁻¹ * ‖α⁻¹ • x - z‖ ^ 2 =
        ‖α⁻¹ • x - z‖ ^ 2 / (2 * (shiftedStep ρ γ : ℝ)) by ring,
      show (2 * (γ : ℝ))⁻¹ * ‖x - z‖ ^ 2 = ‖x - z‖ ^ 2 / (2 * (γ : ℝ)) by ring]

omit [CompleteSpace H] in
private lemma moreauYosida_compositeObj_eq_shifted (hbot : ∀ z, r z ≠ ⊥) (hγ : 0 < γ)
    (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.moreauYosida (compositeObj f r) γ x =
      TauCeti.moreauYosida (fun z ↦ compositeObj f r z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
        (shiftedStep ρ γ) ((1 - ρ * (γ : ℝ))⁻¹ • x) -
        ((ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  set ψ : H → EReal := fun z ↦ compositeObj f r z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  set x' : H := (1 - ρ * (γ : ℝ))⁻¹ • x; set c : ℝ := ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2
  rw [TauCeti.moreauYosida_eq_iInf, TauCeti.moreauYosida_eq_iInf]
  refine le_antisymm ?_ (le_iInf fun z ↦ by
    rw [penalized_compositeObj_eq_shifted hbot hγ hργ x z]
    exact EReal.sub_le_sub
      (iInf_le (fun w : H ↦ ψ w + (edist x' w ^ 2 / (2 * (shiftedStep ρ γ : ℝ≥0∞)) : ℝ≥0∞)) z)
      le_rfl)
  rw [← ereal_add_coe_le_iff _ _ c, ereal_sub_add_coe_cancel]
  exact le_iInf fun z ↦ by
    have hle := iInf_le
      (fun w : H ↦ compositeObj f r w + (edist x w ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞)) z
    rw [penalized_compositeObj_eq_shifted hbot hγ hργ x z] at hle
    exact (add_le_add_left hle (c : EReal)).trans_eq (ereal_sub_add_coe_cancel _ c)

omit [CompleteSpace H] in
private lemma moreauYosidaResolvent_compositeObj_eq_shifted (hbot : ∀ z, r z ≠ ⊥) (hγ : 0 < γ)
    (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.moreauYosidaResolvent (compositeObj f r) γ x =
      TauCeti.moreauYosidaResolvent
        (fun z ↦ compositeObj f r z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
        (shiftedStep ρ γ) ((1 - ρ * (γ : ℝ))⁻¹ • x) := by
  ext p
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
    isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [penalized_compositeObj_eq_shifted hbot hγ hργ x p,
    penalized_compositeObj_eq_shifted hbot hγ hργ x z, ereal_sub_coe_le_iff]

/-- **Unique resolvent attainment for weakly convex composites** when `0 < γ` and `0 < 1 - ρ * γ`.
-/
theorem existsUnique_mem_moreauYosidaResolvent_compositeObj
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    ∃! p : H, p ∈ TauCeti.moreauYosidaResolvent (compositeObj f r) γ x := by
  rw [moreauYosidaResolvent_compositeObj_eq_shifted hr.ne_bot hγ hργ x]
  have hψ := isClosedConvexProper_compositeObj_add_quad hf hf_lsc hr
  exact TauCeti.existsUnique_mem_moreauYosidaResolvent hψ.isProper hψ.convex_epigraph
    hψ.lowerSemicontinuous (shiftedStep_pos hγ hργ) _

/-- **Shifted proximal operator identity** reducing `proximalMap (compositeObj f r) γ` to the
convex proximal map of `z ↦ compositeObj f r z + (ρ / 2) * ‖z‖ ^ 2`. -/
theorem proximalMap_compositeObj_eq_shifted
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.proximalMap (compositeObj f r) γ x =
      TauCeti.proximalMap (fun z ↦ compositeObj f r z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))) ((1 - ρ * (γ : ℝ))⁻¹ • x) := by
  have hψ := isClosedConvexProper_compositeObj_add_quad hf hf_lsc hr
  have hmem := TauCeti.proximalMap_mem_of_nonempty
    (existsUnique_mem_moreauYosidaResolvent_compositeObj hf hf_lsc hr hγ hργ x).exists
  rwa [moreauYosidaResolvent_compositeObj_eq_shifted hr.ne_bot hγ hργ x,
    TauCeti.moreauYosidaResolvent_eq_singleton_proximalMap hψ.isProper hψ.convex_epigraph
      hψ.lowerSemicontinuous (shiftedStep_pos hγ hργ), mem_singleton_iff] at hmem

/-- **Singleton resolvent formula**:
`moreauYosidaResolvent (compositeObj f r) γ x = {proximalMap (compositeObj f r) γ x}`. -/
theorem moreauYosidaResolvent_compositeObj_eq_singleton_proximalMap
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.moreauYosidaResolvent (compositeObj f r) γ x =
      {TauCeti.proximalMap (compositeObj f r) γ x} := by
  have hψ := isClosedConvexProper_compositeObj_add_quad hf hf_lsc hr
  rw [moreauYosidaResolvent_compositeObj_eq_shifted hr.ne_bot hγ hργ x,
    proximalMap_compositeObj_eq_shifted hf hf_lsc hr hγ hργ x,
    TauCeti.moreauYosidaResolvent_eq_singleton_proximalMap hψ.isProper hψ.convex_epigraph
      hψ.lowerSemicontinuous (shiftedStep_pos hγ hργ)]

/-- **Shifted Moreau envelope identity** reducing `moreauEnvelope (compositeObj f r) γ` to the
convex Moreau envelope of `z ↦ compositeObj f r z + (ρ / 2) * ‖z‖ ^ 2`. -/
theorem moreauEnvelope_compositeObj_eq_shifted
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.moreauEnvelope (compositeObj f r) γ x =
      TauCeti.moreauEnvelope (fun z ↦ compositeObj f r z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))) ((1 - ρ * (γ : ℝ))⁻¹ • x) -
        (ρ / (2 * (1 - ρ * (γ : ℝ)))) * ‖x‖ ^ 2 := by
  have hψ := isClosedConvexProper_compositeObj_add_quad hf hf_lsc hr
  rw [TauCeti.moreauEnvelope_def, moreauYosida_compositeObj_eq_shifted hr.ne_bot hγ hργ x,
    ← TauCeti.coe_moreauEnvelope_eq_moreauYosida hψ.isProper hψ.convex_epigraph
      hψ.lowerSemicontinuous (shiftedStep_pos hγ hργ), ← EReal.coe_sub, EReal.toReal_coe]

/-- Coercion recovery `((moreauEnvelope (compositeObj f r) γ x : ℝ) : EReal) =
moreauYosida (compositeObj f r) γ x`. -/
theorem coe_moreauEnvelope_compositeObj_eq_moreauYosida
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    ((TauCeti.moreauEnvelope (compositeObj f r) γ x : ℝ) : EReal) =
      TauCeti.moreauYosida (compositeObj f r) γ x := by
  have hψ := isClosedConvexProper_compositeObj_add_quad hf hf_lsc hr
  rw [moreauEnvelope_compositeObj_eq_shifted hf hf_lsc hr hγ hργ x,
    moreauYosida_compositeObj_eq_shifted hr.ne_bot hγ hργ x, EReal.coe_sub,
    TauCeti.coe_moreauEnvelope_eq_moreauYosida hψ.isProper hψ.convex_epigraph
      hψ.lowerSemicontinuous (shiftedStep_pos hγ hργ)]

/-- **Effective-domain membership of the composite proximal point**:
`r (proximalMap (compositeObj f r) γ x) ≠ ⊤`. -/
theorem apply_proximalMap_compositeObj_ne_top
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    r (TauCeti.proximalMap (compositeObj f r) γ x) ≠ ⊤ := by
  have hψ := isClosedConvexProper_compositeObj_add_quad hf hf_lsc hr
  have hne := TauCeti.apply_proximalMap_ne_top hψ.isProper hψ.convex_epigraph
    hψ.lowerSemicontinuous (shiftedStep_pos hγ hργ) ((1 - ρ * (γ : ℝ))⁻¹ • x)
  rw [← proximalMap_compositeObj_eq_shifted hf hf_lsc hr hγ hργ x] at hne
  exact fun htop ↦ hne (by rw [compositeObj_apply, htop, EReal.coe_add_top, EReal.top_add_coe])

/-- Attainment formula for `moreauEnvelope (compositeObj f r) γ x` at
`p = proximalMap (compositeObj f r) γ x`. -/
theorem moreauEnvelope_compositeObj_eq_add_div
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.moreauEnvelope (compositeObj f r) γ x =
      f (TauCeti.proximalMap (compositeObj f r) γ x) +
        (r (TauCeti.proximalMap (compositeObj f r) γ x)).toReal +
        ‖x - TauCeti.proximalMap (compositeObj f r) γ x‖ ^ 2 / (2 * (γ : ℝ)) := by
  set p := TauCeti.proximalMap (compositeObj f r) γ x
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent (compositeObj f r) γ x := by
    rw [moreauYosidaResolvent_compositeObj_eq_singleton_proximalMap hf hf_lsc hr hγ hργ x]
    exact mem_singleton _
  have hp_eq := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hp_mem).2
  have hp_top := apply_proximalMap_compositeObj_ne_top hf hf_lsc hr hγ hργ x
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm,
    ← coe_add_toReal_eq_compositeObj (hr.ne_bot p) hp_top, ← EReal.coe_add,
    ← coe_moreauEnvelope_compositeObj_eq_moreauYosida hf hf_lsc hr hγ hργ x,
    EReal.coe_eq_coe_iff] at hp_eq
  exact hp_eq.symm

/-- **Lipschitz continuity of the composite weakly convex proximal operator**:
`proximalMap (compositeObj f r) γ` is `(1 - ρ * γ)⁻¹`-Lipschitz on `H`. -/
theorem lipschitzWith_proximalMap_compositeObj
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) :
    LipschitzWith (Real.toNNReal (1 - ρ * (γ : ℝ))⁻¹)
      (TauCeti.proximalMap (compositeObj f r) γ) := by
  have hψ := isClosedConvexProper_compositeObj_add_quad hf hf_lsc hr
  have hlip_ψ := TauCeti.lipschitzWith_proximalMap hψ.isProper hψ.convex_epigraph
    hψ.lowerSemicontinuous (shiftedStep_pos hγ hργ)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (inv_pos.2 hργ).le,
    proximalMap_compositeObj_eq_shifted hf hf_lsc hr hγ hργ x,
    proximalMap_compositeObj_eq_shifted hf hf_lsc hr hγ hργ y]
  have hxy := hlip_ψ.dist_le_mul ((1 - ρ * (γ : ℝ))⁻¹ • x) ((1 - ρ * (γ : ℝ))⁻¹ • y)
  rwa [NNReal.coe_one, one_mul, dist_smul₀, Real.norm_of_nonneg (inv_pos.2 hργ).le] at hxy

/-- **Fréchet gradient of the composite weakly convex Moreau envelope**. -/
theorem hasGradientAt_moreauEnvelope_compositeObj
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    HasGradientAt (TauCeti.moreauEnvelope (compositeObj f r) γ)
      ((γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (compositeObj f r) γ x)) x := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hψ := isClosedConvexProper_compositeObj_add_quad hf hf_lsc hr
  have heq : TauCeti.moreauEnvelope (compositeObj f r) γ =
      fun y ↦ TauCeti.moreauEnvelope
        (fun z ↦ compositeObj f r z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
        (shiftedStep ρ γ) ((1 - ρ * (γ : ℝ))⁻¹ • y) -
        (ρ / (2 * (1 - ρ * (γ : ℝ)))) * ‖y‖ ^ 2 :=
    funext (moreauEnvelope_compositeObj_eq_shifted hf hf_lsc hr hγ hργ)
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have h1 := ((TauCeti.hasGradientAt_moreauEnvelope hψ.isProper hψ.convex_epigraph
    hψ.lowerSemicontinuous (shiftedStep_pos hγ hργ) ((1 - ρ * (γ : ℝ))⁻¹ • x)).hasFDerivAt).comp x
    (ContinuousLinearMap.lsmul ℝ ℝ (1 - ρ * (γ : ℝ))⁻¹).hasFDerivAt
  have h2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (ρ / (2 * (1 - ρ * (γ : ℝ))))
  refine (h1.sub h2).congr_fderiv ?_
  rw [← proximalMap_compositeObj_eq_shifted hf hf_lsc hr hγ hργ x]
  set p := TauCeti.proximalMap (compositeObj f r) γ x; ext d
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lsmul_apply,
    smul_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_smul_right, real_inner_smul_left, inner_sub_left, coe_shiftedStep hγ hργ]
  have hα_ne : 1 - ρ * (γ : ℝ) ≠ 0 := hργ.ne'; have hγ_ne : (γ : ℝ) ≠ 0 := hγ'.ne'
  field_simp; ring

/-- **Global Fréchet differentiability of `moreauEnvelope (compositeObj f r) γ`**. -/
theorem differentiable_moreauEnvelope_compositeObj
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) :
    Differentiable ℝ (TauCeti.moreauEnvelope (compositeObj f r) γ) :=
  fun x ↦ (hasGradientAt_moreauEnvelope_compositeObj hf hf_lsc hr hγ hργ x).differentiableAt

/-- Explicit gradient formula `∇ (moreauEnvelope (compositeObj f r) γ) x =
(γ : ℝ)⁻¹ • (x - proximalMap (compositeObj f r) γ x)`. -/
theorem gradient_moreauEnvelope_compositeObj
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    ∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x =
      (γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (compositeObj f r) γ x) :=
  (hasGradientAt_moreauEnvelope_compositeObj hf hf_lsc hr hγ hργ x).gradient

/-- **Lipschitz continuity of the composite Moreau envelope gradient**:
`∇ (moreauEnvelope (compositeObj f r) γ)` is `max (γ⁻¹) (|ρ| / (1 - ρ * γ))`-Lipschitz on `H`. -/
theorem lipschitzWith_gradient_moreauEnvelope_compositeObj
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) :
    LipschitzWith (Real.toNNReal (max (γ : ℝ)⁻¹ (|ρ| / (1 - ρ * (γ : ℝ)))))
      (∇ (TauCeti.moreauEnvelope (compositeObj f r) γ)) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hψ := isClosedConvexProper_compositeObj_add_quad hf hf_lsc hr
  set α : ℝ := 1 - ρ * (γ : ℝ); set L : ℝ := max (γ : ℝ)⁻¹ (|ρ| / α)
  have hL_nn : 0 ≤ L := le_trans (by positivity) (le_max_left _ _)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hL_nn, dist_eq_norm, dist_eq_norm,
    gradient_moreauEnvelope_compositeObj hf hf_lsc hr hγ hργ x,
    gradient_moreauEnvelope_compositeObj hf hf_lsc hr hγ hργ y,
    proximalMap_compositeObj_eq_shifted hf hf_lsc hr hγ hργ x,
    proximalMap_compositeObj_eq_shifted hf hf_lsc hr hγ hργ y]
  set p := TauCeti.proximalMap (fun z ↦ compositeObj f r z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
    (shiftedStep ρ γ) (α⁻¹ • x)
  set q := TauCeti.proximalMap (fun z ↦ compositeObj f r z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
    (shiftedStep ρ γ) (α⁻¹ • y)
  set d : H := x - y; set u : H := p - q
  have hα_ne : α ≠ 0 := hργ.ne'; have hγ_ne : (γ : ℝ) ≠ 0 := hγ'.ne'
  have hfirm' : ‖u‖ ^ 2 ≤ α⁻¹ * ⟪u, d⟫ := by
    have hfirm := TauCeti.norm_proximalMap_sub_sq_le_inner hψ.isProper hψ.convex_epigraph
      hψ.lowerSemicontinuous (shiftedStep_pos hγ hργ) (α⁻¹ • x) (α⁻¹ • y)
    rwa [show α⁻¹ • x - α⁻¹ • y = α⁻¹ • d by simp only [d, smul_sub],
      real_inner_smul_right] at hfirm
  rw [show (γ : ℝ)⁻¹ • (x - p) - (γ : ℝ)⁻¹ • (y - q) = (γ : ℝ)⁻¹ • (d - u) by
      simp only [d, u]; module, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ'.le)]
  have h1 : α * ‖u‖ ^ 2 ≤ ⟪u, d⟫ := by
    simpa [← mul_assoc, mul_inv_cancel₀ hα_ne] using mul_le_mul_of_nonneg_left hfirm' hργ.le
  have hbound : ‖d - u‖ ^ 2 ≤ ‖d‖ ^ 2 + (1 - 2 * α) * ‖u‖ ^ 2 := by
    linarith [norm_sub_sq_real d u, real_inner_comm d u]
  have hsq : ((γ : ℝ)⁻¹ * ‖d - u‖) ^ 2 ≤ (L * ‖d‖) ^ 2 := by
    rw [mul_pow, mul_pow]
    by_cases h12 : 1 - 2 * α ≤ 0
    · exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖u‖] : ‖d - u‖ ^ 2 ≤ ‖d‖ ^ 2)
        (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2) (sq_nonneg _))
    · push Not at h12
      have hu_le : ‖u‖ ≤ α⁻¹ * ‖d‖ := by
        by_cases hu0 : ‖u‖ = 0; · rw [hu0]; positivity
        have hcs := hfirm'.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm u d)
          (inv_nonneg.2 hργ.le))
        exact le_of_mul_le_mul_left (by linarith [sq ‖u‖,
          show α⁻¹ * (‖u‖ * ‖d‖) = ‖u‖ * (α⁻¹ * ‖d‖) by ring])
          (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0))
      have hu_sq : ‖u‖ ^ 2 ≤ α⁻¹ ^ 2 * ‖d‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg u) hu_le 2
      have hcoef : (γ : ℝ)⁻¹ ^ 2 * (1 + (1 - 2 * α) * α⁻¹ ^ 2) = (ρ / α) ^ 2 := by
        rw [show 1 + (1 - 2 * α) * α⁻¹ ^ 2 = ((1 - α) / α) ^ 2 by field_simp; ring,
          show 1 - α = ρ * (γ : ℝ) by simp only [α]; ring]; field_simp
      have hL2_sq : (ρ / α) ^ 2 ≤ L ^ 2 := by
        simpa only [div_pow, sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ |ρ| / α)
          (le_max_right _ _) 2
      calc (γ : ℝ)⁻¹ ^ 2 * ‖d - u‖ ^ 2
          ≤ (γ : ℝ)⁻¹ ^ 2 * ((1 + (1 - 2 * α) * α⁻¹ ^ 2) * ‖d‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
        _ = (ρ / α) ^ 2 * ‖d‖ ^ 2 := by rw [← mul_assoc, hcoef]
        _ ≤ L ^ 2 * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_right hL2_sq (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' (by linarith) (mul_nonneg hL_nn (norm_nonneg d))).2

/-- **Strong quadratic three-point minimality of the composite Moreau envelope**. -/
theorem moreauEnvelope_compositeObj_add_le
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) {y : H} (hy : r y ≠ ⊤) :
    TauCeti.moreauEnvelope (compositeObj f r) γ x +
        ((1 - ρ * (γ : ℝ)) / (2 * (γ : ℝ))) *
          ‖y - TauCeti.proximalMap (compositeObj f r) γ x‖ ^ 2 ≤
      f y + (r y).toReal + ‖x - y‖ ^ 2 / (2 * (γ : ℝ)) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hψ := isClosedConvexProper_compositeObj_add_quad hf hf_lsc hr
  have hψy_top : compositeObj f r y + ((ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal) ≠ ⊤ :=
    EReal.add_ne_top (fun h ↦ hy (compositeObj_eq_top_iff.1 h)) (EReal.coe_ne_top _)
  have hmin := TauCeti.moreauEnvelope_add_div_le_toReal_add_div hψ.isProper hψ.convex_epigraph
    hψ.lowerSemicontinuous (shiftedStep_pos hγ hργ) ((1 - ρ * (γ : ℝ))⁻¹ • x) hψy_top
  rw [← proximalMap_compositeObj_eq_shifted hf hf_lsc hr hγ hργ x] at hmin
  have hpen := penalized_compositeObj_eq_shifted (f := f) hr.ne_bot hγ hργ x y
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (shiftedStep_pos hγ hργ), dist_eq_norm,
    dist_eq_norm, ← coe_add_toReal_eq_compositeObj (hr.ne_bot y) hy, ← EReal.coe_add,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hpen
  have hψy_real : (compositeObj f r y + ((ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)).toReal =
      f y + (r y).toReal + ρ / 2 * ‖y‖ ^ 2 := by
    rw [← coe_add_toReal_eq_compositeObj (hr.ne_bot y) hy, ← EReal.coe_add, EReal.toReal_coe]
  rw [hψy_real] at hmin
  have hdiv_eq : ‖y - TauCeti.proximalMap (compositeObj f r) γ x‖ ^ 2 /
      (2 * (shiftedStep ρ γ : ℝ)) = ((1 - ρ * (γ : ℝ)) / (2 * (γ : ℝ))) *
        ‖y - TauCeti.proximalMap (compositeObj f r) γ x‖ ^ 2 := by
    rw [coe_shiftedStep hγ hργ]; field_simp
  rw [moreauEnvelope_compositeObj_eq_shifted hf hf_lsc hr hγ hργ x]; linarith

/-- One-step sufficient-decrease corollary at `x ∈ dom(r)`. -/
theorem moreauEnvelope_compositeObj_add_le_self
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) {x : H} (hx : r x ≠ ⊤) :
    TauCeti.moreauEnvelope (compositeObj f r) γ x +
        ((1 - ρ * (γ : ℝ)) / (2 * (γ : ℝ))) *
          ‖x - TauCeti.proximalMap (compositeObj f r) γ x‖ ^ 2 ≤
      f x + (r x).toReal := by
  simpa only [sub_self, norm_zero, sq, mul_zero, zero_div, add_zero] using
    moreauEnvelope_compositeObj_add_le hf hf_lsc hr hγ hργ x hx

/-- **Proximal subdifferential optimality (`innerFrechetSubdiff`)**. -/
theorem smul_sub_proximalMap_mem_innerFrechetSubdiff_compositeObj
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    ((γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (compositeObj f r) γ x)) ∈
      VariationalAnalysis.innerFrechetSubdiff (compositeObj f r)
        (TauCeti.proximalMap (compositeObj f r) γ x) := by
  rw [innerFrechetSubdiff_compositeObj_eq_strongSubdifferential hf hr]
  have hp_mem : TauCeti.proximalMap (compositeObj f r) γ x ∈
      TauCeti.moreauYosidaResolvent (compositeObj f r) γ x := by
    rw [moreauYosidaResolvent_compositeObj_eq_singleton_proximalMap hf hf_lsc hr hγ hργ x]
    exact mem_singleton _
  exact TauCeti.smul_sub_mem_strongSubdifferential_of_mem_moreauYosidaResolvent
    (isProper_compositeObj hr.isProper)
    (geodesicallyConvex_compositeObj hf hr.ne_bot hr.convex_epigraph) hγ
    (by linarith : 0 < 1 + (-ρ) * (γ : ℝ)) hp_mem

/-- **Proximal subdifferential optimality (`innerLimitingSubdiff`)**. -/
theorem smul_sub_proximalMap_mem_innerLimitingSubdiff_compositeObj
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    ((γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (compositeObj f r) γ x)) ∈
      VariationalAnalysis.innerLimitingSubdiff (compositeObj f r)
        (TauCeti.proximalMap (compositeObj f r) γ x) :=
  VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _
    (smul_sub_proximalMap_mem_innerFrechetSubdiff_compositeObj hf hf_lsc hr hγ hργ x)

/-- **Proximal stationarity lower bound**:
`γ * Metric.infDist 0 (innerLimitingSubdiff (compositeObj f r) (prox x)) ≤ ‖x - prox x‖`. -/
theorem mul_infDist_innerLimitingSubdiff_proximalMap_compositeObj_le
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    (γ : ℝ) * Metric.infDist 0
        (VariationalAnalysis.innerLimitingSubdiff (compositeObj f r)
          (TauCeti.proximalMap (compositeObj f r) γ x)) ≤
      ‖x - TauCeti.proximalMap (compositeObj f r) γ x‖ := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hdist := Metric.infDist_le_dist_of_mem (x := (0 : H))
    (smul_sub_proximalMap_mem_innerLimitingSubdiff_compositeObj hf hf_lsc hr hγ hργ x)
  rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ'.le)] at hdist
  simpa [← mul_assoc, mul_inv_cancel₀ hγ'.ne'] using mul_le_mul_of_nonneg_left hdist hγ'.le

/-- **Proximal step upper bound** when `innerLimitingSubdiff (compositeObj f r) x` is nonempty. -/
theorem norm_sub_proximalMap_compositeObj_le
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) {x : H}
    (hne : (VariationalAnalysis.innerLimitingSubdiff (compositeObj f r) x).Nonempty) :
    ‖x - TauCeti.proximalMap (compositeObj f r) γ x‖ ≤
      ((γ : ℝ) / (1 - ρ * (γ : ℝ))) *
        Metric.infDist 0 (VariationalAnalysis.innerLimitingSubdiff (compositeObj f r) x) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set p := TauCeti.proximalMap (compositeObj f r) γ x
  have hv := smul_sub_proximalMap_mem_innerLimitingSubdiff_compositeObj hf hf_lsc hr hγ hργ x
  rw [Metric.infDist_eq_iInf]
  let : Nonempty (VariationalAnalysis.innerLimitingSubdiff (compositeObj f r) x) := hne.to_subtype
  rw [Real.mul_iInf_of_nonneg (div_pos hγ' hργ).le]
  refine le_ciInf fun ⟨g, hg⟩ ↦ ?_
  rw [dist_zero_left]
  have hhypo := compositeObj_subgradient_hypomonotone hf hr hg hv
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hhypo
  have hquad : ((1 - ρ * (γ : ℝ)) / (γ : ℝ)) * ‖x - p‖ ^ 2 ≤ ‖g‖ * ‖x - p‖ := by
    linarith [real_inner_le_norm g (x - p),
      show (γ : ℝ)⁻¹ * ‖x - p‖ ^ 2 - ρ * ‖x - p‖ ^ 2 =
        ((1 - ρ * (γ : ℝ)) / (γ : ℝ)) * ‖x - p‖ ^ 2 by field_simp]
  by_cases hxp : ‖x - p‖ = 0; · rw [hxp]; positivity
  have hdiv : ((1 - ρ * (γ : ℝ)) / (γ : ℝ)) * ‖x - p‖ ≤ ‖g‖ :=
    le_of_mul_le_mul_right (by linarith [show ((1 - ρ * (γ : ℝ)) / (γ : ℝ)) * ‖x - p‖ *
      ‖x - p‖ = ((1 - ρ * (γ : ℝ)) / (γ : ℝ)) * ‖x - p‖ ^ 2 by ring])
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxp))
  have hmul := mul_le_mul_of_nonneg_left hdiv (div_pos hγ' hργ).le
  rwa [← mul_assoc, div_mul_div_cancel₀ hργ.ne', div_self hγ'.ne', one_mul] at hmul

/-- **Fixed-point limiting stationarity characterization**:
`proximalMap (compositeObj f r) γ x = x ↔ 0 ∈ innerLimitingSubdiff (compositeObj f r) x`. -/
theorem proximalMap_compositeObj_eq_self_iff_zero_mem_innerLimitingSubdiff
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.proximalMap (compositeObj f r) γ x = x ↔
      (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f r) x :=
  ⟨fun heq ↦ by
    have hv := smul_sub_proximalMap_mem_innerLimitingSubdiff_compositeObj hf hf_lsc hr hγ hργ x
    rwa [heq, sub_self, smul_zero] at hv,
   fun h0 ↦ by
    have hle := norm_sub_proximalMap_compositeObj_le hf hf_lsc hr hγ hργ ⟨0, h0⟩
    rw [Metric.infDist_zero_of_mem h0, mul_zero] at hle
    exact (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))).symm⟩

/-- **Fixed-point Fréchet stationarity characterization**:
`proximalMap (compositeObj f r) γ x = x ↔ 0 ∈ innerFrechetSubdiff (compositeObj f r) x`. -/
theorem proximalMap_compositeObj_eq_self_iff_zero_mem_innerFrechetSubdiff
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.proximalMap (compositeObj f r) γ x = x ↔
      (0 : H) ∈ VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x := by
  rw [proximalMap_compositeObj_eq_self_iff_zero_mem_innerLimitingSubdiff hf hf_lsc hr hγ hργ x,
    innerLimitingSubdiff_compositeObj_eq_innerFrechetSubdiff hf hr x]

/-- **Near-point approximate stationarity from the composite Moreau envelope gradient**. -/
theorem exists_near_subgradient_compositeObj_of_norm_gradient_moreauEnvelope_le
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) {x : H} {ε : ℝ}
    (hgrad : ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ ≤ ε) :
    ∃ y : H, ‖y - x‖ ≤ (γ : ℝ) * ε ∧
      compositeObj f r y ≤ ((TauCeti.moreauEnvelope (compositeObj f r) γ x : ℝ) : EReal) ∧
      ∃ v ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f r) y, ‖v‖ ≤ ε := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set y := TauCeti.proximalMap (compositeObj f r) γ x
  rw [gradient_moreauEnvelope_compositeObj hf hf_lsc hr hγ hργ x] at hgrad
  refine ⟨y, ?_, ?_, (γ : ℝ)⁻¹ • (x - y),
    smul_sub_proximalMap_mem_innerLimitingSubdiff_compositeObj hf hf_lsc hr hγ hργ x, hgrad⟩
  · rw [norm_sub_rev]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ'.le)] at hgrad
    simpa [← mul_assoc, mul_inv_cancel₀ hγ'.ne'] using mul_le_mul_of_nonneg_left hgrad hγ'.le
  · have hy_top := apply_proximalMap_compositeObj_ne_top hf hf_lsc hr hγ hργ x
    rw [← coe_add_toReal_eq_compositeObj (hr.ne_bot y) hy_top,
      moreauEnvelope_compositeObj_eq_add_div hf hf_lsc hr hγ hργ x, EReal.coe_le_coe_iff]
    exact le_add_of_nonneg_right (by positivity)

/-- Feasibility of `proximalMap (compositeObj f (charIndicator C)) γ x ∈ C` for nonempty closed
convex `C`. -/
theorem proximalMap_compositeObj_charIndicator_mem {C : Set H}
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f)
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.proximalMap (compositeObj f (VariationalAnalysis.charIndicator C)) γ x ∈ C := by
  have hne_top := apply_proximalMap_compositeObj_ne_top hf hf_lsc
    (isClosedConvexProper_charIndicator hne hcl hconv) hγ hργ x
  by_contra hnot; exact hne_top (VariationalAnalysis.charIndicator_of_notMem hnot)
end CompositeMoreauEnvelope

/-! ### Proximal-Point to Proximal-Gradient Splitting -/

section ProxSplitting
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma penalized_quad_model_eq {r : H → EReal} {γ : ℝ≥0} {c L : ℝ} {x₀ g : H}
    (hbot : ∀ z, r z ≠ ⊥) (hγ : 0 < γ) (hLγ : 0 < 1 + L * (γ : ℝ)) (z : H) :
    compositeObj (fun w ↦ c + ⟪g, w - x₀⟫ + (L / 2) * ‖w - x₀‖ ^ 2) r z +
        (edist x₀ z ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞) =
      (r z + (edist (x₀ - ((γ : ℝ) / (1 + L * (γ : ℝ))) • g) z ^ 2 /
        (2 * ((Real.toNNReal ((γ : ℝ) / (1 + L * (γ : ℝ))) : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞)) +
        ((c - ((γ : ℝ) / (2 * (1 + L * (γ : ℝ)))) * ‖g‖ ^ 2 : ℝ) : EReal) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set β : ℝ := 1 + L * (γ : ℝ); set τ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / β)
  have hτ : 0 < τ := Real.toNNReal_pos.2 (div_pos hγ' hLγ)
  have hτ_coe : (τ : ℝ) = (γ : ℝ) / β := Real.coe_toNNReal _ (div_pos hγ' hLγ).le
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, dist_eq_norm]
  rcases eq_or_ne (r z) ⊤ with hrz | hrz
  · rw [compositeObj_apply, hrz, EReal.coe_add_top, EReal.top_add_coe, EReal.top_add_coe,
      EReal.top_add_coe]
  · conv_lhs => rw [← coe_add_toReal_eq_compositeObj (hbot z) hrz, ← EReal.coe_add]
    conv_rhs => rw [← EReal.coe_toReal hrz (hbot z), ← EReal.coe_add, ← EReal.coe_add]
    rw [EReal.coe_eq_coe_iff]
    have hsub_eq : x₀ - ((γ : ℝ) / β) • g - z = -((z - x₀) + (τ : ℝ) • g) := by
      rw [hτ_coe]; module
    have hexp : ‖x₀ - ((γ : ℝ) / β) • g - z‖ ^ 2 / (2 * (τ : ℝ)) =
        ‖z - x₀‖ ^ 2 / (2 * (τ : ℝ)) + ⟪g, z - x₀⟫ + ((τ : ℝ) / 2) * ‖g‖ ^ 2 := by
      rw [hsub_eq, norm_neg, norm_add_sq_real, real_inner_smul_right, real_inner_comm (z - x₀) g,
        norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg τ), mul_pow]
      have hτ_ne : (τ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hτ).ne'
      field_simp
    have hquad : (L / 2) * ‖z - x₀‖ ^ 2 + ‖x₀ - z‖ ^ 2 / (2 * (γ : ℝ)) =
        ‖z - x₀‖ ^ 2 / (2 * (τ : ℝ)) := by
      rw [norm_sub_rev x₀ z, hτ_coe]
      have hγ_ne : (γ : ℝ) ≠ 0 := hγ'.ne'; have hβ_ne : β ≠ 0 := hLγ.ne'
      simp only [β]; field_simp; ring
    have hconst : ((τ : ℝ) / 2) * ‖g‖ ^ 2 = ((γ : ℝ) / (2 * β)) * ‖g‖ ^ 2 := by
      rw [hτ_coe]; field_simp
    linarith

/-- **Exact proximal-gradient reduction for quadratic-plus-linear composite models**: for
`q(z) = c + ⟪g, z - x₀⟫ + (L / 2) * ‖z - x₀‖ ^ 2`, `IsClosedConvexProper r`, `0 < γ`, and
`0 < 1 + L * γ`, the composite proximal step at `x₀` equals
`proximalMap r (γ / (1 + L * γ)) (x₀ - (γ / (1 + L * γ)) • g)`. -/
theorem proximalMap_compositeObj_eq_proximalMap_sub_smul_grad
    {r : H → EReal} {γ : ℝ≥0} {c L : ℝ} {x₀ g : H}
    (hr : IsClosedConvexProper r) (hγ : 0 < γ) (hLγ : 0 < 1 + L * (γ : ℝ)) :
    TauCeti.proximalMap
        (compositeObj (fun z ↦ c + ⟪g, z - x₀⟫ + (L / 2) * ‖z - x₀‖ ^ 2) r) γ x₀ =
      TauCeti.proximalMap r (Real.toNNReal ((γ : ℝ) / (1 + L * (γ : ℝ))))
        (x₀ - ((γ : ℝ) / (1 + L * (γ : ℝ))) • g) := by
  set τ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / (1 + L * (γ : ℝ)))
  have hτ : 0 < τ := Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hγ) hLγ)
  have hres : TauCeti.moreauYosidaResolvent
      (compositeObj (fun z ↦ c + ⟪g, z - x₀⟫ + (L / 2) * ‖z - x₀‖ ^ 2) r) γ x₀ =
      TauCeti.moreauYosidaResolvent r τ (x₀ - ((γ : ℝ) / (1 + L * (γ : ℝ))) • g) := by
    ext p
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
      TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun z ↦ ?_
    rw [penalized_quad_model_eq hr.ne_bot hγ hLγ p, penalized_quad_model_eq hr.ne_bot hγ hLγ z,
      ereal_add_coe_le_iff]
  have hsing := TauCeti.moreauYosidaResolvent_eq_singleton_proximalMap hr.isProper
    hr.convex_epigraph hr.lowerSemicontinuous hτ (x₀ - ((γ : ℝ) / (1 + L * (γ : ℝ))) • g)
  have hne : (TauCeti.moreauYosidaResolvent
      (compositeObj (fun z ↦ c + ⟪g, z - x₀⟫ + (L / 2) * ‖z - x₀‖ ^ 2) r) γ x₀).Nonempty := by
    rw [hres, hsing]; exact singleton_nonempty _
  have hmem := TauCeti.proximalMap_mem_of_nonempty hne
  rwa [hres, hsing, mem_singleton_iff] at hmem

/-- **Linearized forward-backward specialization (`L = 0`)**: for `q(z) = c + ⟪g, z - x₀⟫` and
`IsClosedConvexProper r`, `proximalMap (compositeObj q r) γ x₀ = proximalMap r γ (x₀ - γ • g)`. -/
theorem proximalMap_compositeObj_linear_eq_proximalMap_sub_smul
    {r : H → EReal} {γ : ℝ≥0} {c : ℝ} {x₀ g : H}
    (hr : IsClosedConvexProper r) (hγ : 0 < γ) :
    TauCeti.proximalMap (compositeObj (fun z ↦ c + ⟪g, z - x₀⟫) r) γ x₀ =
      TauCeti.proximalMap r γ (x₀ - (γ : ℝ) • g) := by
  simpa only [zero_div, zero_mul, add_zero, div_one, Real.toNNReal_coe] using
    proximalMap_compositeObj_eq_proximalMap_sub_smul_grad (c := c) (L := 0) (x₀ := x₀) (g := g)
      hr hγ (by norm_num)

/-- **Exact Moreau-envelope formula for quadratic-plus-linear composite models**. -/
theorem moreauEnvelope_compositeObj_eq_moreauEnvelope_sub_smul_grad
    {r : H → EReal} {γ : ℝ≥0} {c L : ℝ} {x₀ g : H}
    (hr : IsClosedConvexProper r) (hγ : 0 < γ) (hLγ : 0 < 1 + L * (γ : ℝ)) :
    TauCeti.moreauEnvelope
        (compositeObj (fun z ↦ c + ⟪g, z - x₀⟫ + (L / 2) * ‖z - x₀‖ ^ 2) r) γ x₀ =
      TauCeti.moreauEnvelope r (Real.toNNReal ((γ : ℝ) / (1 + L * (γ : ℝ))))
        (x₀ - ((γ : ℝ) / (1 + L * (γ : ℝ))) • g) +
        c - ((γ : ℝ) / (2 * (1 + L * (γ : ℝ)))) * ‖g‖ ^ 2 := by
  set τ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / (1 + L * (γ : ℝ)))
  have hτ : 0 < τ := Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hγ) hLγ)
  set y₀ : H := x₀ - ((γ : ℝ) / (1 + L * (γ : ℝ))) • g
  set k : ℝ := c - ((γ : ℝ) / (2 * (1 + L * (γ : ℝ)))) * ‖g‖ ^ 2
  have hmy : TauCeti.moreauYosida
      (compositeObj (fun z ↦ c + ⟪g, z - x₀⟫ + (L / 2) * ‖z - x₀‖ ^ 2) r) γ x₀ =
      TauCeti.moreauYosida r τ y₀ + (k : EReal) := by
    rw [TauCeti.moreauYosida_eq_iInf, TauCeti.moreauYosida_eq_iInf]
    refine le_antisymm ?_ (le_iInf fun z ↦ by
      rw [penalized_quad_model_eq hr.ne_bot hγ hLγ z]
      exact add_le_add_left
        (iInf_le (fun w : H ↦ r w + (edist y₀ w ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞)) z) _)
    rw [← ereal_sub_coe_le_iff _ _ k, ereal_add_sub_coe_cancel]
    refine le_iInf fun z ↦ ?_
    have hle := iInf_le (fun w : H ↦
      compositeObj (fun z ↦ c + ⟪g, z - x₀⟫ + (L / 2) * ‖z - x₀‖ ^ 2) r w +
        (edist x₀ w ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞)) z
    rw [penalized_quad_model_eq hr.ne_bot hγ hLγ z] at hle
    change _ ≤ r z + (edist (x₀ - ((γ : ℝ) / (1 + L * (γ : ℝ))) • g) z ^ 2 /
      (2 * ((Real.toNNReal ((γ : ℝ) / (1 + L * (γ : ℝ))) : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞)
    have hsub := EReal.sub_le_sub hle (le_refl (k : EReal))
    rwa [ereal_add_sub_coe_cancel] at hsub
  rw [TauCeti.moreauEnvelope_def, hmy,
    ← TauCeti.coe_moreauEnvelope_eq_moreauYosida hr.isProper hr.convex_epigraph
      hr.lowerSemicontinuous hτ y₀, ← EReal.coe_add, EReal.toReal_coe]
  simp only [k]; ring
end ProxSplitting

/-! ### Non-Vacuity and Threshold Sharpness Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `IsClosedConvexProper`: on any nontrivial real inner product
space `H`, `charIndicator (closedBall 0 1)` is closed, convex, and proper while taking `0` and `⊤`.
-/
theorem exists_nontrivial_isClosedConvexProper (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (r : H → EReal) (x y : H), r x = 0 ∧ r y = ⊤ ∧ IsClosedConvexProper r := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H); have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  set y : H := (2 / ‖u‖) • u
  have hy_notMem : y ∉ Metric.closedBall (0 : H) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hu_pos.ne']; norm_num
  have h0_mem : (0 : H) ∈ Metric.closedBall (0 : H) 1 := Metric.mem_closedBall_self zero_le_one
  exact ⟨VariationalAnalysis.charIndicator (Metric.closedBall (0 : H) 1), 0, y,
    VariationalAnalysis.charIndicator_of_mem h0_mem,
    VariationalAnalysis.charIndicator_of_notMem hy_notMem,
    isClosedConvexProper_charIndicator ⟨0, h0_mem⟩ Metric.isClosed_closedBall
      (convex_closedBall 0 1)⟩

/-- Negative `[Nontrivial]` witness for `IsClosedConvexProper`: on any nontrivial real inner product
space `H`, there exists a proper lower semicontinuous functional failing `IsClosedConvexProper`. -/
theorem exists_nontrivial_not_isClosedConvexProper (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ r : H → EReal, TauCeti.IsProper r ∧ LowerSemicontinuous r ∧ ¬ IsClosedConvexProper r := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H); set S : Set H := {0, u}
  refine ⟨VariationalAnalysis.charIndicator S,
    TauCeti.isProper_iff.2 ⟨VariationalAnalysis.charIndicator_ne_bot S, 0, by simp [S]⟩,
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2
      (isClosed_singleton.union isClosed_singleton), fun hccp ↦ ?_⟩
  have hconv := VariationalAnalysis.convex_epigraph_charIndicator_iff.1 hccp.convex_epigraph
  have hmid : (1 / 2 : ℝ) • (0 : H) + (1 / 2 : ℝ) • u ∈ S :=
    hconv (by simp [S]) (by simp [S]) (by norm_num) (by norm_num) (by norm_num)
  rw [smul_zero, zero_add] at hmid
  rcases hmid with h0 | hu_eq
  · exact hu ((smul_eq_zero.1 h0).resolve_left (by norm_num))
  · have hsub : ((1 / 2 : ℝ) - 1) • u = 0 := by rw [sub_smul, one_smul, hu_eq, sub_self]
    exact hu ((smul_eq_zero.1 hsub).resolve_left (by norm_num))

/-- Active `[Nontrivial]` composite witness on any nontrivial Hilbert space `H`: a genuinely
nonconvex `1`-weakly convex smooth cost `f(z) = -(1/2) ‖z‖^2` plus a nonsmooth constrained
regularizer `r(z) = ‖z‖ + δ_{closedBall 0 2}(z)`, with explicit nontrivial proximal contraction and
Moreau-envelope gradient at `γ = 1 / 2`. -/
theorem exists_nontrivial_compositeObj_moreau_witness (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (f : H → ℝ) (r : H → EReal) (x p : H),
      IsWeaklyConvex 1 f ∧ ¬ ConvexOn ℝ Set.univ f ∧ Continuous f ∧ IsClosedConvexProper r ∧
      (∃ z : H, r z = ⊤) ∧ p ≠ 0 ∧ p ≠ x ∧
      TauCeti.proximalMap (compositeObj f r) (1 / 2) x = p ∧
      ∇ (TauCeti.moreauEnvelope (compositeObj f r) (1 / 2)) x = p := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H); have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  set e : H := ‖u‖⁻¹ • u
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_of_nonneg (inv_pos.2 hu_pos).le, inv_mul_cancel₀ hu_pos.ne']
  have he_ne : e ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he_norm; norm_num at he_norm
  set f : H → ℝ := fun z ↦ -(1 / 2) * ‖z‖ ^ 2
  set B : Set H := Metric.closedBall (0 : H) 2
  set r : H → EReal := fun z ↦ (‖z‖ : EReal) + VariationalAnalysis.charIndicator B z
  have hf_wc : IsWeaklyConvex 1 f := by
    have hzero : ∀ z : H, -(1 / 2) * ‖z‖ ^ 2 + 1 / 2 * ‖z‖ ^ 2 = (0 : ℝ) := fun _ ↦ by ring
    simpa [isWeaklyConvex_iff, f, hzero] using
      convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set H))
  have hf_not_conv : ¬ ConvexOn ℝ Set.univ f := fun hconv ↦ by
    have hc := hconv.2 (mem_univ e) (mem_univ (-e)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [f, smul_neg, ← sub_eq_add_neg, sub_self, norm_zero, norm_neg, he_norm,
      smul_eq_mul] at hc
    norm_num at hc
  have hf_cont : Continuous f := continuous_const.mul (continuous_norm.pow 2)
  have hr_ccp : IsClosedConvexProper r := by
    have hnorm_wc : IsWeaklyConvex 0 (fun z : H ↦ ‖z‖) := by
      simpa [isWeaklyConvex_iff] using (convexOn_univ_norm : ConvexOn ℝ Set.univ (norm : H → ℝ))
    have h := isClosedConvexProper_compositeObj_add_quad hnorm_wc
      continuous_norm.lowerSemicontinuous
      (isClosedConvexProper_charIndicator ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
        Metric.isClosed_closedBall (convex_closedBall 0 2))
    simpa only [r, compositeObj_apply, zero_div, zero_mul, EReal.coe_zero, add_zero] using h
  have hr_top : ∃ z : H, r z = ⊤ := ⟨(3 : ℝ) • e, by
    have hnot : (3 : ℝ) • e ∉ B := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
        he_norm]; norm_num
    simp [r, hnot]⟩
  set x : H := (3 / 4 : ℝ) • e; set p : H := (1 / 2 : ℝ) • e
  have hp_ne0 : p ≠ 0 := smul_ne_zero (by norm_num) he_ne
  have hp_nex : p ≠ x := fun heq ↦ he_ne <| by
    have hsub : ((1 / 2 : ℝ) - 3 / 4) • e = 0 := by
      rw [sub_smul]; change p - x = 0; rw [heq, sub_self]
    exact (smul_eq_zero.1 hsub).resolve_left (by norm_num)
  have hγ : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
  have hργ : 0 < 1 - (1 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ) := by norm_num
  have hprox : TauCeti.proximalMap (compositeObj f r) (1 / 2) x = p := by
    have hsh :=
      proximalMap_compositeObj_eq_shifted hf_wc hf_cont.lowerSemicontinuous hr_ccp hγ hργ x
    have hfun : (fun z : H ↦ compositeObj f r z + ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) = r := by
      ext z; simp only [compositeObj_apply, f]
      rcases eq_or_ne (r z) ⊤ with hz | hz; · rw [hz, EReal.coe_add_top, EReal.top_add_coe]
      rw [← EReal.coe_toReal hz (hr_ccp.ne_bot z), ← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    have hstep :
        Real.toNNReal (((1 / 2 : ℝ≥0) : ℝ) / (1 - (1 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ))) = 1 := by
      ext; norm_num
    have hpt : (1 - (1 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ))⁻¹ • x = (3 / 2 : ℝ) • e := by
      simp only [x, smul_smul]; norm_num
    rw [hsh, hfun, hstep, hpt]; symm
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hr_ccp.isProper hr_ccp.convex_epigraph
      hr_ccp.lowerSemicontinuous zero_lt_one, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
      isMinOn_univ_iff]; intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, dist_eq_norm, dist_eq_norm]
    have hpB : p ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
        he_norm]; norm_num
    by_cases hzB : z ∈ B
    · simp only [r, VariationalAnalysis.charIndicator_of_mem hpB,
        VariationalAnalysis.charIndicator_of_mem hzB, add_zero, NNReal.coe_one, mul_one,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hp_val : ‖p‖ + ‖(3 / 2 : ℝ) • e - p‖ ^ 2 / 2 = 1 := by
        have hsub : (3 / 2 : ℝ) • e - p = (1 : ℝ) • e := by simp only [p]; module
        rw [hsub, one_smul, norm_smul, Real.norm_of_nonneg (by norm_num), he_norm]; norm_num
      have hcs : ⟪e, z⟫ ≤ ‖z‖ := by simpa only [he_norm, one_mul] using real_inner_le_norm e z
      have hz_exp : ‖(3 / 2 : ℝ) • e - z‖ ^ 2 = 9 / 4 - 3 * ⟪e, z⟫ + ‖z‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), he_norm,
          real_inner_smul_left]; ring
      rw [hp_val, hz_exp]; nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
    · simp [r, hzB]
  have hgrad : ∇ (TauCeti.moreauEnvelope (compositeObj f r) (1 / 2)) x = p := by
    rw [gradient_moreauEnvelope_compositeObj hf_wc hf_cont.lowerSemicontinuous hr_ccp hγ hργ x,
      hprox]
    simp only [x, p, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ← sub_smul, smul_smul]
    norm_num
  exact ⟨f, r, x, p, hf_wc, hf_not_conv, hf_cont, hr_ccp, hr_top, hp_ne0, hp_nex, hprox, hgrad⟩

/-- **Sharpness at the critical threshold `ρ * γ = 1`**: for `f(z) = -(1/2) z^2`,
`r = charIndicator [-1, 1]`, and `γ = 1`, the resolvent at `0` equals `[-1, 1]` (not a singleton)
and `moreauEnvelope (compositeObj f r) 1` equals `x ↦ x^2 / 2 - |x|` (not differentiable at `0`). -/
theorem not_subsingleton_and_not_differentiable_compositeObj_at_threshold :
    let f : ℝ → ℝ := fun z ↦ -(1 / 2) * z ^ 2
    let r : ℝ → EReal := VariationalAnalysis.charIndicator (Set.Icc (-1 : ℝ) 1)
    IsWeaklyConvex 1 f ∧ Continuous f ∧ IsClosedConvexProper r ∧
      TauCeti.moreauYosidaResolvent (compositeObj f r) 1 0 = Set.Icc (-1 : ℝ) 1 ∧
      ¬ (TauCeti.moreauYosidaResolvent (compositeObj f r) 1 0).Subsingleton ∧
      (∀ x : ℝ, TauCeti.moreauEnvelope (compositeObj f r) 1 x = x ^ 2 / 2 - |x|) ∧
      ¬ DifferentiableAt ℝ (TauCeti.moreauEnvelope (compositeObj f r) 1) 0 := by
  dsimp only; set f : ℝ → ℝ := fun z ↦ -(1 / 2) * z ^ 2; set C : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hf_wc : IsWeaklyConvex 1 f := by
    simpa [isWeaklyConvex_iff, f, Real.norm_eq_abs, sq_abs,
      show ∀ z : ℝ, -(1 / 2) * z ^ 2 + 1 / 2 * z ^ 2 = (0 : ℝ) from fun _ ↦ by ring] using
      convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
  have hf_cont : Continuous f := continuous_const.mul (continuous_pow 2)
  have hr_ccp : IsClosedConvexProper (VariationalAnalysis.charIndicator C) :=
    isClosedConvexProper_charIndicator ⟨0, by norm_num, by norm_num⟩ isClosed_Icc (convex_Icc _ _)
  have hpen (x z : ℝ) (hz : z ∈ C) :
      compositeObj f (VariationalAnalysis.charIndicator C) z +
          (edist x z ^ 2 / (2 * ((1 : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) =
        ((x ^ 2 / 2 - x * z : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, Real.dist_eq, sq_abs,
      NNReal.coe_one, mul_one, compositeObj_apply, VariationalAnalysis.charIndicator_of_mem hz,
      add_zero, ← EReal.coe_add]
    congr 1; simp only [f]; ring
  have hres :
      TauCeti.moreauYosidaResolvent (compositeObj f (VariationalAnalysis.charIndicator C)) 1 0 =
        C := by
    ext z; rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    by_cases hz : z ∈ C
    · simp only [hz, iff_true]; intro w; rw [hpen 0 z hz]
      by_cases hw : w ∈ C
      · rw [hpen 0 w hw]; norm_num
      · simp [compositeObj_apply, hw]
    · simp only [hz, iff_false]; intro hall; have h0 := hall 0
      rw [hpen 0 0 ⟨by norm_num, by norm_num⟩, compositeObj_apply,
        VariationalAnalysis.charIndicator_of_notMem hz] at h0
      simp at h0
  have hnot_sub :
      ¬ (TauCeti.moreauYosidaResolvent
          (compositeObj f (VariationalAnalysis.charIndicator C)) 1 0).Subsingleton := by
    rw [hres]; intro hsub
    have h1 : (-1 : ℝ) = 1 := hsub ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    norm_num at h1
  have henv : ∀ x : ℝ,
      TauCeti.moreauEnvelope (compositeObj f (VariationalAnalysis.charIndicator C)) 1 x =
        x ^ 2 / 2 - |x| := fun x ↦ by
    have hmy : TauCeti.moreauYosida (compositeObj f (VariationalAnalysis.charIndicator C)) 1 x =
        ((x ^ 2 / 2 - |x| : ℝ) : EReal) := by
      apply le_antisymm
      · rcases le_total 0 x with hx | hx
        · refine (TauCeti.moreauYosida_le _ 1 (edist_ne_top x 1)).trans ?_
          rw [hpen x 1 ⟨by norm_num, le_rfl⟩, abs_of_nonneg hx, mul_one]
        · refine (TauCeti.moreauYosida_le _ 1 (edist_ne_top x (-1))).trans ?_
          rw [hpen x (-1) ⟨le_rfl, by norm_num⟩, abs_of_nonpos hx]; ring_nf; rfl
      · refine TauCeti.le_moreauYosida_iff.2 fun z _ ↦ ?_
        by_cases hz : z ∈ C
        · rw [hpen x z hz, EReal.coe_le_coe_iff]
          have hxz : x * z ≤ |x| := calc
            x * z ≤ |x * z| := le_abs_self _
            _ = |x| * |z| := abs_mul x z
            _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (abs_le.2 hz) (abs_nonneg x)
            _ = |x| := mul_one _
          linarith
        · simp [compositeObj_apply, hz]
    rw [TauCeti.moreauEnvelope_def, hmy, EReal.toReal_coe]
  have hnot_diff : ¬ DifferentiableAt ℝ
      (TauCeti.moreauEnvelope (compositeObj f (VariationalAnalysis.charIndicator C)) 1) 0 := by
    rw [funext henv]; intro hd
    have hquad_d : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ 2 / 2) 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).differentiableAt
    have habs_d : DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 := by
      convert hquad_d.sub hd using 1; ext x; simp only [Pi.sub_apply]; ring
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      ((hasDerivAt_iff_isLittleO.1 habs_d.hasDerivAt).bound (by norm_num : (0 : ℝ) < 1 / 2))
    set L : ℝ := deriv (fun x : ℝ ↦ |x|) 0
    have hp := hball (y := δ / 2)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    have hm := hball (y := -(δ / 2))
      (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
    simp only [abs_zero, sub_zero, Real.norm_eq_abs, smul_eq_mul, abs_neg,
      abs_of_pos (half_pos hδ)] at hp hm
    have hp' : δ / 2 - (δ / 2) * L ≤ (1 / 2) * (δ / 2) := (le_abs_self _).trans hp
    have hm' : δ / 2 + (δ / 2) * L ≤ (1 / 2) * (δ / 2) := by
      have := (le_abs_self _).trans hm; linarith
    linarith
  exact ⟨hf_wc, hf_cont, hr_ccp, hres, hnot_sub, henv, hnot_diff⟩

/-- **Supercritical blowup when `1 - ρ * γ < 0`**: for `f(z) = -(1/2) z^2` (`1`-weakly convex),
`r = 0` (`IsClosedConvexProper 0`), and `γ = 2` (`1 - ρ * γ = -1 < 0`), the Moreau-Yosida
infimum at `0` collapses to `⊥` and the resolvent is empty. -/
theorem moreauYosida_compositeObj_eq_bot_of_gt_threshold :
    let f : ℝ → ℝ := fun z ↦ -(1 / 2) * z ^ 2
    let r : ℝ → EReal := 0
    IsWeaklyConvex 1 f ∧ IsClosedConvexProper r ∧
      TauCeti.moreauYosida (compositeObj f r) 2 0 = ⊥ ∧
      TauCeti.moreauYosidaResolvent (compositeObj f r) 2 0 = ∅ := by
  dsimp only; set f : ℝ → ℝ := fun z : ℝ ↦ -(1 / 2) * z ^ 2
  have hf_wc : IsWeaklyConvex 1 f := by
    simpa [isWeaklyConvex_iff, f, Real.norm_eq_abs, sq_abs,
      show ∀ z : ℝ, -(1 / 2) * z ^ 2 + 1 / 2 * z ^ 2 = (0 : ℝ) from fun _ ↦ by ring] using
      convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
  have hr_ccp : IsClosedConvexProper (0 : ℝ → EReal) := by
    rw [← VariationalAnalysis.charIndicator_univ]
    exact isClosedConvexProper_charIndicator univ_nonempty isClosed_univ convex_univ
  have hpen (z : ℝ) :
      compositeObj f 0 z + (edist (0 : ℝ) z ^ 2 / (2 * ((2 : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) =
        ((-z ^ 2 / 4 : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (by norm_num : (0 : ℝ≥0) < 2),
      Real.dist_eq, zero_sub, abs_neg, sq_abs, NNReal.coe_ofNat, compositeObj_apply,
      Pi.zero_apply, add_zero, ← EReal.coe_add]
    congr 1; simp only [f]; ring
  have hbot : TauCeti.moreauYosida (compositeObj f 0) 2 0 = ⊥ := by
    rw [eq_bot_iff]; by_contra! hgt
    obtain ⟨m, -, hm⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
    set z : ℝ := 2 * (|m| + 1)
    have hle := hm.le.trans (TauCeti.moreauYosida_le _ 2 (edist_ne_top 0 z))
    rw [hpen z, EReal.coe_le_coe_iff] at hle
    have hz_sq : 4 * (|m| + 1) ≤ z ^ 2 := by simp only [z]; nlinarith [abs_nonneg m]
    linarith [neg_le_abs m]
  have hempty : TauCeti.moreauYosidaResolvent (compositeObj f 0) 2 0 = ∅ := by
    ext z; simp only [mem_empty_iff_false, iff_false]; intro hz
    have heq := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hz).2
    rw [hpen z, hbot] at heq; exact EReal.coe_ne_bot _ heq
  exact ⟨hf_wc, hr_ccp, hbot, hempty⟩

end Witnesses

end NonsmoothOptimization

end
