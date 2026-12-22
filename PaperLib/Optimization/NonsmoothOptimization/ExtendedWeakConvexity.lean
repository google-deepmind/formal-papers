/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# Extended-Real Weak Convexity, Limiting Subdifferentials, and Proximal Calculus

Extends the weak convexity framework of `WeakConvexity` to proper lower semicontinuous
extended-real functionals `f : H → EReal` on real inner product and Hilbert spaces:

- **Extended-real weak convexity**: `IsErealWeaklyConvexOn` and `IsErealWeaklyConvex` via the
  extended-real secant inequality, bridge `isErealWeaklyConvexOn_coe_iff` /
  `isErealWeaklyConvex_coe_iff` to real-valued weak convexity, and quadratic shift into
  `VariationalAnalysis.InGamma0` (`inGamma0_add_half_norm_sq`).
- **Subdifferential equivalence and three-way characterization**: agreement of
  `VariationalAnalysis.innerFrechetSubdiff` and `VariationalAnalysis.innerLimitingSubdiff` on
  proper weakly convex functionals, convex-shift subdifferential equivalence, quadratic lower
  support characterization, and three-way equivalence (`isErealWeaklyConvex_coe_tfae`) on
  finite-dimensional Hilbert spaces.
- **Moreau envelope and proximal operator calculus**: single-valuedness, `(1 - τ * ρ)⁻¹`-Lipschitz
  continuity of `TauCeti.proximalMap f τ`, resolvent equivalence with
  `VariationalAnalysis.innerLimitingSubdiff f`, $C^1$ smoothness and gradient Lipschitzness of
  `TauCeti.moreauEnvelope f τ`, Yosida resolvent inversion, and stationarity coincidence.
- **Moreau semigroup inequality and local convexity transfer**: nested envelope inequality
  `moreauEnvelope_le_moreauEnvelope_add_div`, exact Yosida attainment, convexity preservation
  `convexOn_moreauEnvelope_of_convexOn_moreauEnvelope`, monotone-gradient convexity on convex
  sets, and nontrivial positive and sharpness witnesses on `ℝ`.

## Main declarations

- `NonsmoothOptimization.IsErealWeaklyConvexOn`, `NonsmoothOptimization.IsErealWeaklyConvex`,
  `NonsmoothOptimization.isErealWeaklyConvexOn_coe_iff`,
  `NonsmoothOptimization.isErealWeaklyConvex_coe_iff`,
  `NonsmoothOptimization.inGamma0_add_half_norm_sq`.
- `NonsmoothOptimization.mem_innerLimitingSubdiff_iff_mem_subdifferential_add_half_norm_sq`,
  `NonsmoothOptimization.innerFrechetSubdiff_eq_innerLimitingSubdiff_of_isErealWeaklyConvex`,
  `NonsmoothOptimization.mem_innerLimitingSubdiff_iff_quadratic_lower`,
  `NonsmoothOptimization.isErealWeaklyConvex_coe_tfae`.
- `NonsmoothOptimization.existsUnique_mem_moreauYosidaResolvent_of_isErealWeaklyConvex`,
  `NonsmoothOptimization.lipschitzWith_proximalMap_of_isErealWeaklyConvex`,
  `NonsmoothOptimization.eq_proximalMap_iff_mem_innerLimitingSubdiff_of_isErealWeaklyConvex`,
  `NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isErealWeaklyConvex`,
  `NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex`,
  `NonsmoothOptimization.lipschitzWith_gradient_moreauEnvelope_of_isErealWeaklyConvex`,
  `NonsmoothOptimization.contDiff_one_moreauEnvelope_of_isErealWeaklyConvex`,
  `NonsmoothOptimization.gradient_moreauEnvelope_eq_zero_iff_zero_mem_innerLimitingSubdiff`,
  `NonsmoothOptimization.gradient_moreauEnvelope_eq_iff_mem_innerLimitingSubdiff`.
- `NonsmoothOptimization.moreauEnvelope_le_moreauEnvelope_add_div`,
  `NonsmoothOptimization.moreauEnvelope_eq_moreauEnvelope_add_div_of_yosida`,
  `NonsmoothOptimization.convexOn_moreauEnvelope_of_convexOn_moreauEnvelope`,
  `NonsmoothOptimization.convexOn_of_monotone_gradient`.

## References

* Valdines Leite de Sousa Junior, Lucas Vidal de Meireles, Samara Costa Lima, Gilson do
  Nascimento Silva, *Local convergence of an inexact proximal algorithm for weakly convex
  functions*, arXiv:2308.02014 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace NonsmoothOptimization

/-! ### Private algebraic and `EReal` helpers -/

private lemma norm_convex_combo_sq_ereal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
  ring

private lemma hasStrictFDerivAt_half_norm_sq_ereal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (x : E) :
    HasStrictFDerivAt (fun w : E ↦ (c / 2) * ‖w‖ ^ 2)
      (InnerProductSpace.toDual ℝ E (c • x)) x := by
  convert (hasStrictFDerivAt_norm_sq x).const_mul (c / 2) using 1
  ext u
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private lemma penalized_eq_shifted_ereal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x z : E) :
    ((‖x - z‖ ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal) =
      (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) +
        (edist ((1 - ρ * (γ : ℝ))⁻¹ • x) z ^ 2 /
          (2 * ((Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ))) : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) -
        ((ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos hγ' hργ)
  have hσ_coe : (σ : ℝ) = (γ : ℝ) / (1 - ρ * (γ : ℝ)) :=
    Real.coe_toNNReal _ (div_pos hγ' hργ).le
  set x' : E := (1 - ρ * (γ : ℝ))⁻¹ • x
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ, dist_eq_norm,
    ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  have hsum_eq : -(ρ / 2) + (2 * (γ : ℝ))⁻¹ = (1 - ρ * (γ : ℝ)) / (2 * γ) := by field_simp; ring
  have hcs := TauCeti.mul_norm_sq_add_mul_norm_sub_sq (a := -(ρ / 2)) (b := (2 * (γ : ℝ))⁻¹)
    (hsum_eq ▸ div_ne_zero hργ.ne' (by positivity)) x z
  rw [show (2 * (γ : ℝ))⁻¹ / (-(ρ / 2) + (2 * (γ : ℝ))⁻¹) = (1 - ρ * (γ : ℝ))⁻¹ by
      field_simp; ring,
    show -(ρ / 2) * (2 * (γ : ℝ))⁻¹ / (-(ρ / 2) + (2 * (γ : ℝ))⁻¹) =
      -(ρ / (2 * (1 - ρ * (γ : ℝ)))) by rw [hsum_eq]; field_simp,
    show -(ρ / 2) + (2 * (γ : ℝ))⁻¹ = (2 * (σ : ℝ))⁻¹ by rw [hσ_coe]; field_simp; ring,
    norm_sub_rev z x'] at hcs
  linarith [show (2 * (σ : ℝ))⁻¹ * ‖x' - z‖ ^ 2 = ‖x' - z‖ ^ 2 / (2 * (σ : ℝ)) by ring,
    show (2 * (γ : ℝ))⁻¹ * ‖x - z‖ ^ 2 = ‖x - z‖ ^ 2 / (2 * (γ : ℝ)) by ring]

private lemma penalized_fun_eq_shifted_ereal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ} (f : E → EReal) {γ : ℝ≥0} (hγ : 0 < γ)
    (hργ : 0 < 1 - ρ * (γ : ℝ)) (x z : E) :
    f z + (edist x z ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞) =
      (f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) +
        (edist ((1 - ρ * (γ : ℝ))⁻¹ • x) z ^ 2 /
          (2 * ((Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ))) : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) -
        ((ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm,
    penalized_eq_shifted_ereal hγ hργ x z]
  set p : ℝ≥0∞ := edist ((1 - ρ * (γ : ℝ))⁻¹ • x) z ^ 2 /
    (2 * ((Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ))) : ℝ≥0) : ℝ≥0∞))
  cases hfz : f z with
  | bot =>
    rw [EReal.bot_add, EReal.bot_add, EReal.bot_add, EReal.bot_sub]
  | top =>
    have hp_top : p ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.pow_ne_top (edist_ne_top _ _)) (by positivity)
    set q : ℝ≥0 := p.toNNReal
    have hp_eq : (p : EReal) = ((q : ℝ) : EReal) := by
      rw [← ENNReal.coe_toNNReal hp_top]
      rfl
    have hr1 : (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) + ((q : ℝ) : EReal) -
        ((ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2 : ℝ) : EReal) ≠ ⊥ := by
      rw [← EReal.coe_add, ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
    rw [hp_eq, EReal.top_add_of_ne_bot hr1,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_sub_coe]
  | coe r =>
    have hp_top : p ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.pow_ne_top (edist_ne_top _ _)) (by positivity)
    set q : ℝ≥0 := p.toNNReal
    have hp_eq : (p : EReal) = ((q : ℝ) : EReal) := by
      rw [← ENNReal.coe_toNNReal hp_top]
      rfl
    rw [hp_eq, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub,
      ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring

/-! ### Extended-Real Weak Convexity and Quadratic Shift -/

section ExtendedWeakConvexityDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An extended-real functional `f : E → EReal` is *`ρ`-weakly convex on `s`* if for all
`x, y ∈ s` and `a, b ≥ 0` with `a + b = 1`,
`f (a • x + b • y) ≤ a * f x + b * f y + (ρ / 2) * a * b * ‖x - y‖ ^ 2`. -/
def IsErealWeaklyConvexOn (ρ : ℝ) (s : Set E) (f : E → EReal) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) ≤
      (a : EReal) * f x + (b : EReal) * f y + (((ρ / 2) * a * b * ‖x - y‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `IsErealWeaklyConvexOn`. -/
theorem isErealWeaklyConvexOn_def (ρ : ℝ) (s : Set E) (f : E → EReal) :
    IsErealWeaklyConvexOn ρ s f =
      (∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤
          (a : EReal) * f x + (b : EReal) * f y +
            (((ρ / 2) * a * b * ‖x - y‖ ^ 2 : ℝ) : EReal)) := rfl

/-- Membership/logical characterization of `IsErealWeaklyConvexOn`. -/
@[simp, grind =]
theorem isErealWeaklyConvexOn_iff {ρ : ℝ} {s : Set E} {f : E → EReal} :
    IsErealWeaklyConvexOn ρ s f ↔
      ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤
          (a : EReal) * f x + (b : EReal) * f y +
            (((ρ / 2) * a * b * ‖x - y‖ ^ 2 : ℝ) : EReal) := Iff.rfl

/-- Unit-interval characterization of `IsErealWeaklyConvexOn`: `α ∈ Set.Icc (0 : ℝ) 1` with
convex combination `α • x + (1 - α) • y`. -/
theorem isErealWeaklyConvexOn_iff_Icc {ρ : ℝ} {s : Set E} {f : E → EReal} :
    IsErealWeaklyConvexOn ρ s f ↔
      ∀ x ∈ s, ∀ y ∈ s, ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
        f (α • x + (1 - α) • y) ≤
          (α : EReal) * f x + ((1 - α : ℝ) : EReal) * f y +
            (((ρ * α * (1 - α) / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
  refine ⟨fun h x hx y hy α hα ↦ ?_, fun h x hx y hy a b ha hb hab ↦ ?_⟩
  · convert h x hx y hy α (1 - α) hα.1 (sub_nonneg.2 hα.2) (add_sub_cancel α 1) using 3
    ring
  · have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    convert h x hx y hy a ⟨ha, by linarith⟩ using 3
    ring

/-- An extended-real functional `f : E → EReal` is globally *`ρ`-weakly convex* if it is
`ρ`-weakly convex on `Set.univ`. -/
def IsErealWeaklyConvex (ρ : ℝ) (f : E → EReal) : Prop :=
  IsErealWeaklyConvexOn ρ Set.univ f

/-- Definitional unfolding of `IsErealWeaklyConvex`. -/
theorem isErealWeaklyConvex_def (ρ : ℝ) (f : E → EReal) :
    IsErealWeaklyConvex ρ f = IsErealWeaklyConvexOn ρ Set.univ f := rfl

/-- Logical characterization of `IsErealWeaklyConvex`. -/
@[simp, grind =]
theorem isErealWeaklyConvex_iff {ρ : ℝ} {f : E → EReal} :
    IsErealWeaklyConvex ρ f ↔
      ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤
          (a : EReal) * f x + (b : EReal) * f y +
            (((ρ / 2) * a * b * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
  simp [IsErealWeaklyConvex]

/-- Bridge between extended-real weak convexity of a real coercion on a convex set `s` and
`IsWeaklyConvexOn ρ s f`. -/
theorem isErealWeaklyConvexOn_coe_iff {ρ : ℝ} {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} :
    IsErealWeaklyConvexOn ρ s (fun z ↦ (f z : EReal)) ↔ IsWeaklyConvexOn ρ s f := by
  rw [isErealWeaklyConvexOn_iff, isWeaklyConvexOn_iff]
  refine ⟨fun h ↦ ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩,
    fun h x hx y hy a b ha hb hab ↦ ?_⟩
  · have hc := h x hx y hy a b ha hb hab
    simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hc
    simp only [smul_eq_mul]
    rw [norm_convex_combo_sq_ereal x y ha hb hab]
    linarith
  · have hc := h.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hc
    rw [norm_convex_combo_sq_ereal x y ha hb hab] at hc
    simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- Bridge between global extended-real weak convexity of a real coercion and `IsWeaklyConvex`. -/
theorem isErealWeaklyConvex_coe_iff {ρ : ℝ} {f : E → ℝ} :
    IsErealWeaklyConvex ρ (fun z ↦ (f z : EReal)) ↔ IsWeaklyConvex ρ f :=
  isErealWeaklyConvexOn_coe_iff convex_univ

/-- Subset restriction of `IsErealWeaklyConvexOn`. -/
theorem IsErealWeaklyConvexOn.mono_set {ρ : ℝ} {s t : Set E} {f : E → EReal}
    (hf : IsErealWeaklyConvexOn ρ t f) (hst : s ⊆ t) : IsErealWeaklyConvexOn ρ s f :=
  fun x hx y hy ↦ hf x (hst hx) y (hst hy)

/-- Global `IsErealWeaklyConvex` implies `IsErealWeaklyConvexOn` on every subset. -/
theorem IsErealWeaklyConvex.isErealWeaklyConvexOn {ρ : ℝ} {s : Set E} {f : E → EReal}
    (hf : IsErealWeaklyConvex ρ f) : IsErealWeaklyConvexOn ρ s f :=
  hf.mono_set (subset_univ s)

/-- Monotonicity of `IsErealWeaklyConvexOn` in the modulus `ρ`. -/
theorem IsErealWeaklyConvexOn.mono {ρ₁ ρ₂ : ℝ} {s : Set E} {f : E → EReal}
    (hf : IsErealWeaklyConvexOn ρ₁ s f) (hρ : ρ₁ ≤ ρ₂) :
    IsErealWeaklyConvexOn ρ₂ s f := by
  intro x hx y hy a b ha hb hab
  have h1 := hf x hx y hy a b ha hb hab
  have hq : (((ρ₁ / 2) * a * b * ‖x - y‖ ^ 2 : ℝ) : EReal) ≤
      (((ρ₂ / 2) * a * b * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith
  exact h1.trans (add_le_add le_rfl hq)

/-- Epigraph convexity of `z ↦ f z + (ρ / 2) * ‖z‖ ^ 2` on a convex set `s` is equivalent to
`IsErealWeaklyConvexOn ρ s f` whenever `f` never takes `⊥` on `s`. -/
theorem convex_epigraph_add_half_norm_sq_iff {ρ : ℝ} {s : Set E} (hs : Convex ℝ s)
    {f : E → EReal} (hbot : ∀ z ∈ s, f z ≠ ⊥) :
    Convex ℝ
        {p : E × ℝ | p.1 ∈ s ∧ f p.1 + (((ρ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} ↔
      IsErealWeaklyConvexOn ρ s f := by
  set h : E → EReal := fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
  refine ⟨fun hconv x hx y hy a b ha hb hab ↦ ?_,
    fun hwc ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab ↦ ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simp
      · cases hfx : f x with
        | bot => exact absurd hfx (hbot x hx)
        | top =>
          have hbn : (b : EReal) * f y ≠ ⊥ := by
            cases hfy : f y with
            | bot => exact absurd hfy (hbot y hy)
            | top => rw [EReal.coe_mul_top_of_pos hb_pos]; exact top_ne_bot
            | coe ry => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
          have hadd_ne : (b : EReal) * f y +
              (((ρ / 2) * a * b * ‖x - y‖ ^ 2 : ℝ) : EReal) ≠ ⊥ :=
            EReal.add_ne_bot_iff.2 ⟨hbn, EReal.coe_ne_bot _⟩
          rw [EReal.coe_mul_top_of_pos ha_pos, add_assoc, EReal.top_add_of_ne_bot hadd_ne]
          exact le_top
        | coe rx =>
          cases hfy : f y with
          | bot => exact absurd hfy (hbot y hy)
          | top =>
            have han : (a : EReal) * ((rx : EReal)) ≠ ⊥ := by
              rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
            rw [EReal.coe_mul_top_of_pos hb_pos, EReal.add_top_of_ne_bot han, EReal.top_add_coe]
            exact le_top
          | coe ry =>
            set t₁ : ℝ := rx + (ρ / 2) * ‖x‖ ^ 2
            set t₂ : ℝ := ry + (ρ / 2) * ‖y‖ ^ 2
            have hp₁ : (x, t₁) ∈ {p : E × ℝ | p.1 ∈ s ∧ h p.1 ≤ (p.2 : EReal)} :=
              ⟨hx, by simp [h, hfx, t₁]⟩
            have hp₂ : (y, t₂) ∈ {p : E × ℝ | p.1 ∈ s ∧ h p.1 ≤ (p.2 : EReal)} :=
              ⟨hy, by simp [h, hfy, t₂]⟩
            have hmem := (hconv hp₁ hp₂ ha hb hab).2
            simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmem
            change f (a • x + b • y) + (((ρ / 2) * ‖a • x + b • y‖ ^ 2 : ℝ) : EReal) ≤
              ((a * t₁ + b * t₂ : ℝ) : EReal) at hmem
            cases hfz : f (a • x + b • y) with
            | bot => simp
            | top =>
              rw [hfz, EReal.top_add_coe] at hmem
              exact absurd (top_le_iff.1 hmem) (EReal.coe_ne_top _)
            | coe rz =>
              rw [hfz, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmem
              simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
              rw [norm_convex_combo_sq_ereal x y ha hb hab] at hmem
              dsimp only [t₁, t₂] at hmem
              linarith
  · simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    refine ⟨hs h₁.1 h₂.1 ha hb hab, ?_⟩
    have hfin {z : E} (hzs : z ∈ s) {r : ℝ} (hz : h z ≤ (r : EReal)) :
        f z ≠ ⊤ ∧ (f z).toReal + (ρ / 2) * ‖z‖ ^ 2 ≤ r := by
      have hz_top : f z ≠ ⊤ := fun ht ↦ by
        have hz' : (⊤ : EReal) + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) ≤ (r : EReal) := by
          simpa [h, ht] using hz
        rw [EReal.top_add_coe] at hz'
        exact EReal.coe_ne_top r (top_le_iff.1 hz')
      have hz' : ((f z).toReal : EReal) + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) ≤ (r : EReal) := by
        simpa only [h, EReal.coe_toReal hz_top (hbot z hzs)] using hz
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hz'
      exact ⟨hz_top, hz'⟩
    obtain ⟨hf₁, hr₁⟩ := hfin h₁.1 h₁.2
    obtain ⟨hf₂, hr₂⟩ := hfin h₂.1 h₂.2
    have hsec := hwc x₁ h₁.1 x₂ h₂.1 a b ha hb hab
    rw [← EReal.coe_toReal hf₁ (hbot x₁ h₁.1), ← EReal.coe_toReal hf₂ (hbot x₂ h₂.1),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add] at hsec
    have hadd := add_le_add hsec (le_refl (((ρ / 2) * ‖a • x₁ + b • x₂‖ ^ 2 : ℝ) : EReal))
    rw [← EReal.coe_add] at hadd
    refine hadd.trans ?_
    rw [EReal.coe_le_coe_iff, norm_convex_combo_sq_ereal x₁ x₂ ha hb hab]
    nlinarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb]

/-- Quadratic shift into `VariationalAnalysis.InGamma0`: for any proper lower semicontinuous
`ρ`-weakly convex functional `f : E → EReal`, the shifted functional
`z ↦ f z + (ρ / 2) * ‖z‖ ^ 2` belongs to `Γ₀(E)`. -/
theorem inGamma0_add_half_norm_sq {ρ : ℝ} {f : E → EReal} (hprop : TauCeti.IsProper f)
    (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f) :
    VariationalAnalysis.InGamma0 (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) := by
  refine ⟨⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hprop.ne_bot z, EReal.coe_ne_bot _⟩,
      let ⟨z₀, hz₀⟩ := hprop.exists_ne_top; ⟨z₀, EReal.add_ne_top hz₀ (EReal.coe_ne_top _)⟩⟩,
    hlsc.add' (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous
      fun z ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inl (hprop.ne_bot z)), ?_⟩
  have hconv := (convex_epigraph_add_half_norm_sq_iff (ρ := ρ) convex_univ
    (fun z _ ↦ hprop.ne_bot z)).2 hwc
  convert hconv using 1
  ext ⟨z, r⟩
  simp

end ExtendedWeakConvexityDefs

/-! ### Subdifferential Calculus and Three-Way Equivalence -/

section WeakSubdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma mem_innerFrechetSubdiff_of_quadratic_lower {ρ : ℝ} {f : H → EReal}
    {x v : H} (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤)
    (hquad : ∀ y : H, f x + ((⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y) :
    v ∈ VariationalAnalysis.innerFrechetSubdiff f x := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨hbot, htop, fun ε hε ↦ ⟨2 * ε / (|ρ| + 1), by positivity, fun y hy ↦ ?_⟩⟩
  have hle_quad : f x + ((⟪v, y - x⟫ - ε * ‖y - x‖ : ℝ) : EReal) ≤
      f x + ((⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) := by
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hρ1 : 0 < |ρ| + 1 := by positivity
    have hy_mul : (|ρ| + 1) * ‖y - x‖ ≤ 2 * ε := (lt_div_iff₀' hρ1).1 hy |>.le
    have hρ_le : ρ ≤ |ρ| + 1 := le_trans (le_abs_self ρ) (by linarith)
    have hquad_le : (ρ / 2) * ‖y - x‖ ^ 2 ≤ ε * ‖y - x‖ := by
      calc (ρ / 2) * ‖y - x‖ ^ 2
          = (ρ * ‖y - x‖) * ‖y - x‖ / 2 := by ring
        _ ≤ ((|ρ| + 1) * ‖y - x‖) * ‖y - x‖ / 2 := by gcongr
        _ ≤ (2 * ε) * ‖y - x‖ / 2 := by gcongr
        _ = ε * ‖y - x‖ := by ring
    linarith
  have hsub_eq : ((f x).toReal + ⟪v, y - x⟫ - ε * ‖y - x‖ : EReal) =
      f x + ((⟪v, y - x⟫ - ε * ‖y - x‖ : ℝ) : EReal) := by
    conv_rhs => rw [← EReal.coe_toReal htop hbot]
    rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]
    ring
  exact hsub_eq.trans_le (hle_quad.trans (hquad y))

private lemma quadratic_lower_of_mem_innerFrechetSubdiff {ρ : ℝ} {f : H → EReal}
    (hbot_all : ∀ z : H, f z ≠ ⊥) (hwc : IsErealWeaklyConvex ρ f) {x v : H}
    (hv : v ∈ VariationalAnalysis.innerFrechetSubdiff f x) (y : H) :
    f x + ((⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos] at hv
  rcases hv with ⟨hbot, htop, hfd⟩
  rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
  · rw [hy_top]; exact le_top
  rcases eq_or_ne y x with rfl | hyx
  · simp
  have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hy_top (hbot_all y),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  suffices h : ⟪v, y - x⟫ ≤ (f y).toReal - (f x).toReal + (ρ / 2) * ‖y - x‖ ^ 2 by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ε₂ : ℝ := ε / 2
  have hε₂ : 0 < ε₂ := half_pos hε
  set ε' : ℝ := ε₂ / ‖y - x‖
  have hε' : 0 < ε' := div_pos hε₂ hyx_pos
  obtain ⟨δ, hδ, hball⟩ := hfd ε' hε'
  set t : ℝ := min (1 / 2 : ℝ) (min (δ / (2 * ‖y - x‖)) (ε₂ / ((|ρ| + 1) * ‖y - x‖ ^ 2)))
  have ht_pos : 0 < t := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  set z : H := (1 - t) • x + t • y
  have hzx : z - x = t • (y - x) := by simp only [z]; module
  have hzx_norm : ‖z - x‖ < δ := by
    rw [hzx, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ δ / (2 * ‖y - x‖) := (min_le_right _ _).trans (min_le_left _ _)
    calc t * ‖y - x‖ ≤ (δ / (2 * ‖y - x‖)) * ‖y - x‖ := by gcongr
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have h1 := hball z hzx_norm
  have h2 := hwc x (mem_univ x) y (mem_univ y) (1 - t) t (sub_nonneg.2 ht_le_one) ht_pos.le
    (sub_add_cancel 1 t)
  have hfz_bot : f z ≠ ⊥ := hbot_all z
  have hfz_top : f z ≠ ⊤ := by
    intro htop_z
    have h2' := h2
    rw [htop_z, ← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hy_top (hbot_all y),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add] at h2'
    exact EReal.coe_ne_top _ (top_le_iff.1 h2')
  rw [← EReal.coe_toReal hfz_top hfz_bot, EReal.coe_le_coe_iff] at h1
  rw [← EReal.coe_toReal hfz_top hfz_bot, ← EReal.coe_toReal htop hbot,
    ← EReal.coe_toReal hy_top (hbot_all y), ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, norm_sub_rev x y] at h2
  rw [hzx, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
  have hε'_eq : ε' * (t * ‖y - x‖) = t * ε₂ := by simp only [ε']; field_simp
  have h_mul : t * (⟪v, y - x⟫ - ε₂) ≤
      t * ((f y).toReal - (f x).toReal + (ρ / 2) * (1 - t) * ‖y - x‖ ^ 2) := by
    nlinarith [h1, h2, hε'_eq]
  have h_div := le_of_mul_le_mul_left h_mul ht_pos
  have ht_eps : t * ((|ρ| + 1) * ‖y - x‖ ^ 2) ≤ ε₂ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have h_neg_rho : -(ρ / 2) ≤ |ρ| + 1 := by
    linarith [neg_le_abs ρ, abs_nonneg ρ]
  have h_t_rem : (ρ / 2) * (1 - t) * ‖y - x‖ ^ 2 ≤ (ρ / 2) * ‖y - x‖ ^ 2 + ε₂ := by
    have h1' : -(ρ / 2) * (t * ‖y - x‖ ^ 2) ≤ (|ρ| + 1) * (t * ‖y - x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h_neg_rho (mul_nonneg ht_pos.le (sq_nonneg _))
    linarith [show (|ρ| + 1) * (t * ‖y - x‖ ^ 2) = t * ((|ρ| + 1) * ‖y - x‖ ^ 2) by ring,
      show (ρ / 2) * (1 - t) * ‖y - x‖ ^ 2 =
        (ρ / 2) * ‖y - x‖ ^ 2 + -(ρ / 2) * (t * ‖y - x‖ ^ 2) by ring]
  have hε2_eq : ε₂ + ε₂ = ε := add_halves ε
  linarith

/-- **Quadratic lower-estimator characterization of `innerLimitingSubdiff`** for proper
`ρ`-weakly convex functionals on a Hilbert space. -/
theorem mem_innerLimitingSubdiff_iff_quadratic_lower [CompleteSpace H] {ρ : ℝ}
    {f : H → EReal} (hbot_all : ∀ z : H, f z ≠ ⊥) (hwc : IsErealWeaklyConvex ρ f)
    {x v : H} :
    v ∈ VariationalAnalysis.innerLimitingSubdiff f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
        ∀ y : H, f x + ((⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y := by
  refine ⟨fun hv ↦ ?_, fun ⟨hbot, htop, hquad⟩ ↦
    VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff f x
      (mem_innerFrechetSubdiff_of_quadratic_lower hbot htop hquad)⟩
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hv
  rcases hv with ⟨hbot, htop, u, d, hmem, hu, hval, hd⟩
  refine ⟨hbot, htop, fun y ↦ ?_⟩
  rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
  · rw [hy_top]; exact le_top
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hy_top (hbot_all y),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hlim : Tendsto
      (fun n ↦ (f (u n)).toReal + (⟪d n, y - u n⟫ - (ρ / 2) * ‖y - u n‖ ^ 2))
      atTop (𝓝 ((f x).toReal + (⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2))) := by
    refine hval.add ((hd.inner (tendsto_const_nhds.sub hu)).sub ?_)
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.sub hu).norm.pow 2)
  refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  have hqn := quadratic_lower_of_mem_innerFrechetSubdiff hbot_all hwc (hmem n) y
  have hfn_bot : f (u n) ≠ ⊥ := (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1
    (hmem n)).1
  have hfn_top : f (u n) ≠ ⊤ := (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1
    (hmem n)).2.1
  rwa [← EReal.coe_toReal hfn_top hfn_bot, ← EReal.coe_toReal hy_top (hbot_all y),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hqn

/-- Real-valued quadratic lower-estimator inequality for limiting subgradients of proper
`ρ`-weakly convex functionals. -/
theorem toReal_add_sub_le_toReal_of_mem_innerLimitingSubdiff [CompleteSpace H] {ρ : ℝ}
    {f : H → EReal} (hbot_all : ∀ z : H, f z ≠ ⊥) (hwc : IsErealWeaklyConvex ρ f)
    {x v : H} (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff f x)
    {y : H} (hy : f y ≠ ⊤) :
    (f x).toReal + ⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 ≤ (f y).toReal := by
  obtain ⟨hbot, htop, hquad⟩ := (mem_innerLimitingSubdiff_iff_quadratic_lower hbot_all hwc).1 hv
  have h := hquad y
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hy (hbot_all y),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  linarith

/-- On a Hilbert space, `VariationalAnalysis.innerFrechetSubdiff` and
`VariationalAnalysis.innerLimitingSubdiff` coincide everywhere for proper `ρ`-weakly convex
functionals. -/
theorem innerFrechetSubdiff_eq_innerLimitingSubdiff_of_isErealWeaklyConvex [CompleteSpace H]
    {ρ : ℝ} {f : H → EReal} (hbot_all : ∀ z : H, f z ≠ ⊥) (hwc : IsErealWeaklyConvex ρ f)
    (x : H) :
    VariationalAnalysis.innerFrechetSubdiff f x = VariationalAnalysis.innerLimitingSubdiff f x := by
  ext v
  refine ⟨fun hv ↦ VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff f x hv,
    fun hv ↦ ?_⟩
  obtain ⟨hbot, htop, hquad⟩ := (mem_innerLimitingSubdiff_iff_quadratic_lower hbot_all hwc).1 hv
  exact mem_innerFrechetSubdiff_of_quadratic_lower hbot htop hquad

/-- Convex-shift subdifferential equivalence: for proper `ρ`-weakly convex `f : H → EReal`,
`v ∈ innerLimitingSubdiff f x` if and only if
`v + ρ • x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ f z + (ρ / 2) * ‖z‖ ^ 2) x`. -/
theorem mem_innerLimitingSubdiff_iff_mem_subdifferential_add_half_norm_sq [CompleteSpace H]
    {ρ : ℝ} {f : H → EReal} (hbot_all : ∀ z : H, f z ≠ ⊥) (hwc : IsErealWeaklyConvex ρ f)
    {x v : H} :
    v ∈ VariationalAnalysis.innerLimitingSubdiff f x ↔
      v + ρ • x ∈ TauCeti.subdifferential (innerₗ H)
        (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) x := by
  rw [mem_innerLimitingSubdiff_iff_quadratic_lower hbot_all hwc]
  have hstrong : (f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      ∀ y : H, f x + ((⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y) ↔
      v ∈ TauCeti.strongSubdifferential (-ρ) f x := by
    rw [TauCeti.mem_strongSubdifferential_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
    rw [show ⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 = ⟪v, y - x⟫ + -ρ / 2 * ‖y - x‖ ^ 2 by ring]
  rw [hstrong, TauCeti.mem_strongSubdifferential_iff_mem_subdifferential_sub, neg_smul,
    sub_neg_eq_add]
  have hfun : (fun z : H ↦ f z - (((-ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) =
      fun z : H ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
    ext z
    rw [sub_eq_add_neg, ← EReal.coe_neg, show -((-ρ / 2) * ‖z‖ ^ 2) = (ρ / 2) * ‖z‖ ^ 2 by ring]
  rw [hfun]

/-- Three-way characterization of global `ρ`-weak convexity for locally Lipschitz functions on a
finite-dimensional Hilbert space: (1) extended-real secant inequality, (2) convexity of
`z ↦ f z + (ρ / 2) * ‖z‖ ^ 2`, and (3) quadratic lower support by `innerLimitingSubdiff`. -/
theorem isErealWeaklyConvex_coe_tfae [FiniteDimensional ℝ H] {ρ : ℝ} {f : H → ℝ}
    (hlip : ∀ x, VariationalAnalysis.IsLocallyLipschitzAt f x) :
    List.TFAE [
      IsErealWeaklyConvex ρ (fun z ↦ (f z : EReal)),
      ConvexOn ℝ Set.univ (fun z ↦ f z + (ρ / 2) * ‖z‖ ^ 2),
      ∀ x y : H, ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) x,
        f x + ⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 ≤ f y
    ] := by
  tfae_have 1 ↔ 2 := by
    rw [isErealWeaklyConvex_coe_iff, isWeaklyConvex_iff]
  tfae_have 1 → 3 := fun hwc x y v hv ↦ by
    have h := toReal_add_sub_le_toReal_of_mem_innerLimitingSubdiff
      (fun _ ↦ EReal.coe_ne_bot _) hwc hv (EReal.coe_ne_top (f y))
    simpa only [EReal.toReal_coe] using h
  tfae_have 3 → 1 := fun hquad ↦ by
    rw [isErealWeaklyConvex_coe_iff]
    have htfae := (isWeaklyConvex_tfae (ρ := ρ) hlip).out 3 1
    refine htfae.1 fun x y v hv ↦ ?_
    have hv' : v ∈ VariationalAnalysis.clarkeGradSubdiff f x := mem_clarkeGradSet_iff.1 hv
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff (hlip x)] at hv'
    refine convexHull_min (t := {w : H | f x + ⟪w, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 ≤ f y})
      (fun w hw ↦ hquad x y w hw) ?_ hv'
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    simp only [mem_ofPred_eq] at hw₁ hw₂ ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := mul_le_mul_of_nonneg_left hw₁ ha
    have h2 := mul_le_mul_of_nonneg_left hw₂ hb
    have hfy_comb : a * f y + b * f y = f y := by linear_combination f y * hab
    have hfx_comb : a * (f x - (ρ / 2) * ‖y - x‖ ^ 2) + b * (f x - (ρ / 2) * ‖y - x‖ ^ 2) =
        f x - (ρ / 2) * ‖y - x‖ ^ 2 := by
      linear_combination (f x - (ρ / 2) * ‖y - x‖ ^ 2) * hab
    linarith
  tfae_finish

end WeakSubdifferential

/-! ### Moreau Envelopes and Proximal Operators for Extended-Real Weakly Convex Functionals -/

section ExtendedWeakMoreau

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma shifted_gamma0_data {ρ : ℝ} {f : H → EReal} (hprop : TauCeti.IsProper f)
    (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f) :
    let ψ : H → EReal := fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
    TauCeti.IsProper ψ ∧ Convex ℝ {p : H × ℝ | ψ p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous ψ := by
  have hg := inGamma0_add_half_norm_sq hprop hlsc hwc
  exact ⟨TauCeti.isProper_iff.2 ⟨hg.ne_bot, hg.exists_ne_top⟩,
    hg.convex_epigraph, hg.lowerSemicontinuous⟩

omit [CompleteSpace H] in
/-- Quadratic-shift identity for `TauCeti.moreauYosida` on extended-real `ρ`-weakly convex
functionals when `0 < γ` and `0 < 1 - ρ * γ`. -/
theorem moreauYosida_eq_shifted_weak_ereal {ρ : ℝ} (f : H → EReal) {γ : ℝ≥0}
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.moreauYosida f γ x =
      TauCeti.moreauYosida (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))) ((1 - ρ * (γ : ℝ))⁻¹ • x) -
        ((ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  set ψ : H → EReal := fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
  set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))
  set x' : H := (1 - ρ * (γ : ℝ))⁻¹ • x
  set c : ℝ := ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2
  rw [TauCeti.moreauYosida_eq_iInf, TauCeti.moreauYosida_eq_iInf]
  refine le_antisymm ?_ (le_iInf fun z ↦ by
    rw [penalized_fun_eq_shifted_ereal f hγ hργ x z]
    exact EReal.sub_le_sub
      (iInf_le (fun w : H ↦ ψ w + (edist x' w ^ 2 / (2 * (σ : ℝ≥0∞)) : ℝ≥0∞)) z) le_rfl)
  have hle_iInf : (⨅ w : H, f w + (edist x w ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞)) +
      (c : EReal) ≤ ⨅ w : H, ψ w + (edist x' w ^ 2 / (2 * (σ : ℝ≥0∞)) : ℝ≥0∞) := le_iInf fun z ↦ by
    have hle := iInf_le (fun w : H ↦ f w + (edist x w ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞)) z
    rw [penalized_fun_eq_shifted_ereal f hγ hργ x z] at hle
    exact (add_le_add_left hle (c : EReal)).trans_eq EReal.sub_add_cancel
  have hsub := EReal.sub_le_sub hle_iInf (le_refl (c : EReal))
  rwa [show ∀ a : EReal, a + (c : EReal) - (c : EReal) = a from fun a ↦ by
    rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel,
      EReal.coe_zero, add_zero]] at hsub

/-- Real envelope quadratic-shift identity for proper lower semicontinuous `ρ`-weakly convex
functionals when `0 < γ` and `0 < 1 - ρ * γ`. -/
theorem moreauEnvelope_eq_shifted_weak_ereal {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.moreauEnvelope f γ x =
      TauCeti.moreauEnvelope (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))) ((1 - ρ * (γ : ℝ))⁻¹ • x) -
        ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2 := by
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_gamma0_data hprop hlsc hwc
  rw [TauCeti.moreauEnvelope_def, moreauYosida_eq_shifted_weak_ereal f hγ hργ x,
    ← TauCeti.coe_moreauEnvelope_eq_moreauYosida hψ_prop hψ_conv hψ_lsc
      (Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hγ) hργ)) _,
    ← EReal.coe_sub, EReal.toReal_coe]

/-- **Unique proximal point for proper lsc `ρ`-weakly convex functionals** when `0 < γ` and
`0 < 1 - ρ * γ`. -/
theorem existsUnique_mem_moreauYosidaResolvent_of_isErealWeaklyConvex {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    ∃! p : H, p ∈ TauCeti.moreauYosidaResolvent f γ x := by
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_gamma0_data hprop hlsc hwc
  set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hγ) hργ)
  have hres : TauCeti.moreauYosidaResolvent f γ x =
      TauCeti.moreauYosidaResolvent (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal))
        σ ((1 - ρ * (γ : ℝ))⁻¹ • x) := by
    ext p
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
      TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun z ↦ ?_
    rw [penalized_fun_eq_shifted_ereal f hγ hργ x p, penalized_fun_eq_shifted_ereal f hγ hργ x z]
    set c : ℝ := ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2
    exact ⟨fun h ↦ by
        have h' := add_le_add_left h (c : EReal)
        rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at h',
      fun h ↦ EReal.sub_le_sub h le_rfl⟩
  rw [hres]
  exact TauCeti.existsUnique_mem_moreauYosidaResolvent hψ_prop hψ_conv hψ_lsc hσ _

/-- `TauCeti.proximalMap f γ x` belongs to `TauCeti.moreauYosidaResolvent f γ x`. -/
theorem proximalMap_mem_moreauYosidaResolvent_of_isErealWeaklyConvex {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.proximalMap f γ x ∈ TauCeti.moreauYosidaResolvent f γ x :=
  TauCeti.proximalMap_mem_of_nonempty
    (existsUnique_mem_moreauYosidaResolvent_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x).exists

/-- Singleton characterization of `TauCeti.proximalMap f γ x` for proper lsc `ρ`-weakly convex
functionals. -/
theorem eq_proximalMap_iff_mem_moreauYosidaResolvent_of_isErealWeaklyConvex {ρ : ℝ}
    {f : H → EReal} (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
    (hwc : IsErealWeaklyConvex ρ f) {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    {x p : H} :
    p = TauCeti.proximalMap f γ x ↔ p ∈ TauCeti.moreauYosidaResolvent f γ x :=
  have huniq :=
    existsUnique_mem_moreauYosidaResolvent_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x
  ⟨fun h ↦ h ▸ proximalMap_mem_moreauYosidaResolvent_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x,
    fun hp ↦ huniq.unique hp
      (proximalMap_mem_moreauYosidaResolvent_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x)⟩

/-- Resolvent singleton equality `moreauYosidaResolvent f γ x = {proximalMap f γ x}`. -/
theorem moreauYosidaResolvent_eq_singleton_proximalMap_of_isErealWeaklyConvex {ρ : ℝ}
    {f : H → EReal} (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
    (hwc : IsErealWeaklyConvex ρ f) {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (x : H) :
    TauCeti.moreauYosidaResolvent f γ x = {TauCeti.proximalMap f γ x} := by
  ext p
  rw [mem_singleton_iff,
    eq_proximalMap_iff_mem_moreauYosidaResolvent_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ]

/-- Quadratic-shift identity for `TauCeti.proximalMap`. -/
theorem proximalMap_eq_shifted_weak_ereal {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.proximalMap f γ x =
      TauCeti.proximalMap (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))) ((1 - ρ * (γ : ℝ))⁻¹ • x) := by
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_gamma0_data hprop hlsc hwc
  set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hγ) hργ)
  have hres : TauCeti.moreauYosidaResolvent f γ x =
      TauCeti.moreauYosidaResolvent (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal))
        σ ((1 - ρ * (γ : ℝ))⁻¹ • x) := by
    ext p
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
      TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun z ↦ ?_
    rw [penalized_fun_eq_shifted_ereal f hγ hργ x p, penalized_fun_eq_shifted_ereal f hγ hργ x z]
    set c : ℝ := ρ / (2 * (1 - ρ * (γ : ℝ))) * ‖x‖ ^ 2
    exact ⟨fun h ↦ by
        have h' := add_le_add_left h (c : EReal)
        rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at h',
      fun h ↦ EReal.sub_le_sub h le_rfl⟩
  have huniq :=
    existsUnique_mem_moreauYosidaResolvent_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x
  exact huniq.unique
    (proximalMap_mem_moreauYosidaResolvent_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x)
    (by rw [hres]; exact TauCeti.proximalMap_mem_of_nonempty (hres ▸ huniq.exists))

/-- Finiteness of `TauCeti.moreauYosida f γ x` (`≠ ⊥` and `≠ ⊤`) under weak convexity. -/
theorem moreauYosida_ne_bot_of_isErealWeaklyConvex {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.moreauYosida f γ x ≠ ⊥ := by
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_gamma0_data hprop hlsc hwc
  have hσ : 0 < Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ))) :=
    Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hγ) hργ)
  rw [moreauYosida_eq_shifted_weak_ereal f hγ hργ x, sub_eq_add_neg, ← EReal.coe_neg]
  exact EReal.add_ne_bot_iff.2
    ⟨TauCeti.moreauYosida_ne_bot_of_isProper hψ_prop hψ_conv hψ_lsc hσ _, EReal.coe_ne_bot _⟩

/-- Coercion of `TauCeti.moreauEnvelope f γ x` equals `TauCeti.moreauYosida f γ x`. -/
theorem coe_moreauEnvelope_eq_moreauYosida_of_isErealWeaklyConvex {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    ((TauCeti.moreauEnvelope f γ x : ℝ) : EReal) = TauCeti.moreauYosida f γ x := by
  rw [TauCeti.moreauEnvelope_def]
  exact EReal.coe_toReal (TauCeti.moreauYosida_ne_top_of_isProper hprop hγ x)
    (moreauYosida_ne_bot_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x)

/-- At every `x : H`, `f (TauCeti.proximalMap f γ x) ≠ ⊤`. -/
theorem apply_proximalMap_ne_top_of_isErealWeaklyConvex {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    f (TauCeti.proximalMap f γ x) ≠ ⊤ :=
  TauCeti.apply_ne_top_of_mem_moreauYosidaResolvent
    (proximalMap_mem_moreauYosidaResolvent_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x)
    (TauCeti.moreauYosida_ne_top_of_isProper hprop hγ x)

/-- Attainment identity for the Moreau envelope of a proper lsc `ρ`-weakly convex functional:
`moreauEnvelope f γ x = (f (proximalMap f γ x)).toReal + ‖x - proximalMap f γ x‖ ^ 2 / (2 * γ)`. -/
theorem moreauEnvelope_eq_toReal_add_div_of_isErealWeaklyConvex {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    TauCeti.moreauEnvelope f γ x =
      (f (TauCeti.proximalMap f γ x)).toReal +
        ‖x - TauCeti.proximalMap f γ x‖ ^ 2 / (2 * (γ : ℝ)) := by
  have hp := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1
    (proximalMap_mem_moreauYosidaResolvent_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x)).2
  have hp_top := apply_proximalMap_ne_top_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm,
    ← EReal.coe_toReal hp_top (hprop.ne_bot _), ← EReal.coe_add,
    ← coe_moreauEnvelope_eq_moreauYosida_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x,
    EReal.coe_eq_coe_iff] at hp
  exact hp.symm

/-- Extended-real upper bound for the Moreau envelope at any `z : H`. -/
theorem moreauEnvelope_le_add_div_of_isErealWeaklyConvex {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x z : H) :
    ((TauCeti.moreauEnvelope f γ x : ℝ) : EReal) ≤
      f z + ((‖x - z‖ ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal) := by
  rw [coe_moreauEnvelope_eq_moreauYosida_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x,
    ← dist_eq_norm, ← TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ]
  exact TauCeti.moreauYosida_le f γ (edist_ne_top x z)

/-- Real-valued upper bound for the Moreau envelope at any `z : H` with `f z ≠ ⊤`. -/
theorem moreauEnvelope_le_toReal_add_div_of_isErealWeaklyConvex {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) {z : H} (hz : f z ≠ ⊤) :
    TauCeti.moreauEnvelope f γ x ≤ (f z).toReal + ‖x - z‖ ^ 2 / (2 * (γ : ℝ)) := by
  have h := moreauEnvelope_le_add_div_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x z
  rwa [← EReal.coe_toReal hz (hprop.ne_bot z), ← EReal.coe_add, EReal.coe_le_coe_iff] at h

/-- **Lipschitz continuity of the weakly convex proximal map**: for `0 < γ` and `0 < 1 - ρ * γ`,
`TauCeti.proximalMap f γ` is `(1 - ρ * γ)⁻¹`-Lipschitz on `H`. -/
theorem lipschitzWith_proximalMap_of_isErealWeaklyConvex {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) :
    LipschitzWith (Real.toNNReal (1 - ρ * (γ : ℝ))⁻¹) (TauCeti.proximalMap f γ) := by
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_gamma0_data hprop hlsc hwc
  set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / (1 - ρ * (γ : ℝ)))
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hγ) hργ)
  have h1 : LipschitzWith 1
      (TauCeti.proximalMap (fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) σ) :=
    TauCeti.lipschitzWith_proximalMap hψ_prop hψ_conv hψ_lsc hσ
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [proximalMap_eq_shifted_weak_ereal hprop hlsc hwc hγ hργ x,
    proximalMap_eq_shifted_weak_ereal hprop hlsc hwc hγ hργ y]
  have hxy := h1.dist_le_mul ((1 - ρ * (γ : ℝ))⁻¹ • x) ((1 - ρ * (γ : ℝ))⁻¹ • y)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hργ.le)] at hxy
  simp only [dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.2 hργ.le)]
  exact hxy

/-- **Resolvent characterization via limiting subdifferential**:
`p = TauCeti.proximalMap f γ x ↔ (γ : ℝ)⁻¹ • (x - p) ∈ innerLimitingSubdiff f p`. -/
theorem eq_proximalMap_iff_mem_innerLimitingSubdiff_of_isErealWeaklyConvex {ρ : ℝ}
    {f : H → EReal} (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
    (hwc : IsErealWeaklyConvex ρ f) {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    {x p : H} :
    p = TauCeti.proximalMap f γ x ↔
      ((γ : ℝ)⁻¹ • (x - p)) ∈ VariationalAnalysis.innerLimitingSubdiff f p := by
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_gamma0_data hprop hlsc hwc
  set α : ℝ := 1 - ρ * (γ : ℝ)
  set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / α)
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hγ) hργ)
  have hσ_coe : (σ : ℝ) = (γ : ℝ) / α := Real.coe_toNNReal _ (div_pos (NNReal.coe_pos.2 hγ) hργ).le
  rw [proximalMap_eq_shifted_weak_ereal hprop hlsc hwc hγ hργ x,
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hψ_prop hψ_conv hψ_lsc hσ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hψ_prop hψ_conv hσ,
    mem_innerLimitingSubdiff_iff_mem_subdifferential_add_half_norm_sq hprop.ne_bot hwc]
  have hvec : (σ : ℝ)⁻¹ • (α⁻¹ • x - p) = (γ : ℝ)⁻¹ • (x - p) + ρ • p := by
    have hα_ne : α ≠ 0 := hργ.ne'
    have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hγ).ne'
    have h1 : (σ : ℝ)⁻¹ * α⁻¹ = (γ : ℝ)⁻¹ := by
      rw [hσ_coe]; field_simp
    have h2 : -(σ : ℝ)⁻¹ = -((γ : ℝ)⁻¹) + ρ := by
      have : α + ρ * (γ : ℝ) = 1 := by simp only [α]; ring
      rw [hσ_coe]; field_simp; linarith
    calc (σ : ℝ)⁻¹ • (α⁻¹ • x - p)
        = ((σ : ℝ)⁻¹ * α⁻¹) • x + (-(σ : ℝ)⁻¹) • p := by module
      _ = (γ : ℝ)⁻¹ • x + (-((γ : ℝ)⁻¹) + ρ) • p := by rw [h1, h2]
      _ = (γ : ℝ)⁻¹ • (x - p) + ρ • p := by module
  rw [hvec]

/-- Proximal limiting subgradient inclusion:
`(γ : ℝ)⁻¹ • (x - TauCeti.proximalMap f γ x) ∈ innerLimitingSubdiff f (proximalMap f γ x)`. -/
theorem smul_sub_proximalMap_mem_innerLimitingSubdiff {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    ((γ : ℝ)⁻¹ • (x - TauCeti.proximalMap f γ x)) ∈
      VariationalAnalysis.innerLimitingSubdiff f (TauCeti.proximalMap f γ x) :=
  (eq_proximalMap_iff_mem_innerLimitingSubdiff_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ).1 rfl

/-- **Fréchet differentiability and gradient formula** for the Moreau envelope of a proper lsc
`ρ`-weakly convex functional when `0 < γ` and `0 < 1 - ρ * γ`. -/
theorem hasGradientAt_moreauEnvelope_of_isErealWeaklyConvex {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    HasGradientAt (TauCeti.moreauEnvelope f γ)
      ((γ : ℝ)⁻¹ • (x - TauCeti.proximalMap f γ x)) x := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set α : ℝ := 1 - ρ * (γ : ℝ)
  set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / α)
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos hγ' hργ)
  have hσ_coe : (σ : ℝ) = (γ : ℝ) / α := Real.coe_toNNReal _ (div_pos hγ' hργ).le
  set ψ : H → EReal := fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_gamma0_data hprop hlsc hwc
  have hcomp := (TauCeti.hasGradientAt_moreauEnvelope hψ_prop hψ_conv hψ_lsc hσ
    (α⁻¹ • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul α⁻¹)
  have hquad : HasFDerivAt (fun y : H ↦ (ρ / (2 * α)) * ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ H ((ρ / α) • x)) x := by
    rw [show (fun y : H ↦ (ρ / (2 * α)) * ‖y‖ ^ 2) = fun y : H ↦ ((ρ / α) / 2) * ‖y‖ ^ 2 by
      ext y; field_simp]
    exact (hasStrictFDerivAt_half_norm_sq_ereal (ρ / α) x).hasFDerivAt
  rw [show TauCeti.moreauEnvelope f γ =
      (TauCeti.moreauEnvelope ψ σ ∘ (α⁻¹ • ·)) - (fun y : H ↦ (ρ / (2 * α)) * ‖y‖ ^ 2) from
      funext fun y ↦ moreauEnvelope_eq_shifted_weak_ereal hprop hlsc hwc hγ hργ y,
    hasGradientAt_iff_hasFDerivAt]
  convert hcomp.sub hquad using 1
  rw [proximalMap_eq_shifted_weak_ereal hprop hlsc hwc hγ hργ x]
  set p := TauCeti.proximalMap ψ σ (α⁻¹ • x)
  ext d
  simp only [sub_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left]
  have hα_ne : α ≠ 0 := hργ.ne'
  have hγ_ne : (γ : ℝ) ≠ 0 := hγ'.ne'
  rw [hσ_coe]
  have hc1 : ((γ : ℝ) / α)⁻¹ * (α⁻¹ * α⁻¹) - ρ / α = (γ : ℝ)⁻¹ := by
    have : α + ρ * (γ : ℝ) = 1 := by simp only [α]; ring
    field_simp; linarith
  have hc2 : ((γ : ℝ) / α)⁻¹ * α⁻¹ = (γ : ℝ)⁻¹ := by field_simp
  linear_combination -⟪x, d⟫ * hc1 + ⟪p, d⟫ * hc2

/-- Gradient formula `∇ (TauCeti.moreauEnvelope f γ) x = γ⁻¹ • (x - TauCeti.proximalMap f γ x)`. -/
theorem gradient_moreauEnvelope_of_isErealWeaklyConvex {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    ∇ (TauCeti.moreauEnvelope f γ) x =
      (γ : ℝ)⁻¹ • (x - TauCeti.proximalMap f γ x) :=
  (hasGradientAt_moreauEnvelope_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x).gradient

/-- **Lipschitz continuity of the Moreau envelope gradient** for proper lsc `ρ`-weakly convex
functionals when `0 < γ` and `0 < 1 - ρ * γ`. -/
theorem lipschitzWith_gradient_moreauEnvelope_of_isErealWeaklyConvex {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) :
    LipschitzWith (Real.toNNReal (max (γ : ℝ)⁻¹ (|ρ| / (1 - ρ * (γ : ℝ)))))
      (∇ (TauCeti.moreauEnvelope f γ)) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set α : ℝ := 1 - ρ * (γ : ℝ)
  set σ : ℝ≥0 := Real.toNNReal ((γ : ℝ) / α)
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos hγ' hργ)
  set ψ : H → EReal := fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_gamma0_data hprop hlsc hwc
  set L : ℝ := max (γ : ℝ)⁻¹ (|ρ| / α)
  have hL_nn : 0 ≤ L := le_trans (by positivity) (le_max_left _ _)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hL_nn, dist_eq_norm, dist_eq_norm,
    gradient_moreauEnvelope_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x,
    gradient_moreauEnvelope_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ y,
    proximalMap_eq_shifted_weak_ereal hprop hlsc hwc hγ hργ x,
    proximalMap_eq_shifted_weak_ereal hprop hlsc hwc hγ hργ y]
  set p := TauCeti.proximalMap ψ σ (α⁻¹ • x)
  set q := TauCeti.proximalMap ψ σ (α⁻¹ • y)
  set d : H := x - y
  set u : H := p - q
  have hα_ne : α ≠ 0 := hργ.ne'
  have hγ_ne : (γ : ℝ) ≠ 0 := hγ'.ne'
  have hfirm' : ‖u‖ ^ 2 ≤ α⁻¹ * ⟪u, d⟫ := by
    have hfirm := TauCeti.norm_proximalMap_sub_sq_le_inner hψ_prop hψ_conv hψ_lsc hσ
      (α⁻¹ • x) (α⁻¹ • y)
    rwa [show α⁻¹ • x - α⁻¹ • y = α⁻¹ • d by simp only [d, smul_sub],
      real_inner_smul_right] at hfirm
  rw [show (γ : ℝ)⁻¹ • (x - p) - (γ : ℝ)⁻¹ • (y - q) = (γ : ℝ)⁻¹ • (d - u) by
      simp only [d, u]; module, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ'.le)]
  have h1 : α * ‖u‖ ^ 2 ≤ ⟪u, d⟫ := by
    have := mul_le_mul_of_nonneg_left hfirm' hργ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul] at this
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
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg u) hu_le 2
      have hcoef : (γ : ℝ)⁻¹ ^ 2 * (1 + (1 - 2 * α) * α⁻¹ ^ 2) = (ρ / α) ^ 2 := by
        rw [show 1 + (1 - 2 * α) * α⁻¹ ^ 2 = ((1 - α) / α) ^ 2 by field_simp; ring,
          show 1 - α = ρ * (γ : ℝ) by simp only [α]; ring]; field_simp
      have hL2_sq : (ρ / α) ^ 2 ≤ L ^ 2 := by
        simpa [div_pow, sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ |ρ| / α)
          (le_max_right _ _) 2
      calc (γ : ℝ)⁻¹ ^ 2 * ‖d - u‖ ^ 2
          ≤ (γ : ℝ)⁻¹ ^ 2 * ((1 + (1 - 2 * α) * α⁻¹ ^ 2) * ‖d‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
        _ = (ρ / α) ^ 2 * ‖d‖ ^ 2 := by rw [← mul_assoc, hcoef]
        _ ≤ L ^ 2 * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_right hL2_sq (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' (by linarith) (mul_nonneg hL_nn (norm_nonneg d))).2

/-- **$C^1$-smoothness of the Moreau envelope** for proper lsc `ρ`-weakly convex functionals
when `0 < γ` and `0 < 1 - ρ * γ`. -/
theorem contDiff_one_moreauEnvelope_of_isErealWeaklyConvex {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) :
    ContDiff ℝ 1 (TauCeti.moreauEnvelope f γ) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasGradientAt_moreauEnvelope_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x
    ).differentiableAt, ?_⟩
  have hfd : fderiv ℝ (TauCeti.moreauEnvelope f γ) =
      fun x ↦ (InnerProductSpace.toDual ℝ H) (∇ (TauCeti.moreauEnvelope f γ) x) := by
    ext x d
    rw [(hasGradientAt_moreauEnvelope_of_isErealWeaklyConvex
      hprop hlsc hwc hγ hργ x).hasFDerivAt.fderiv,
      gradient_moreauEnvelope_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x]
  rw [hfd]
  exact (InnerProductSpace.toDual ℝ H).continuous.comp
    (lipschitzWith_gradient_moreauEnvelope_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ).continuous

/-- **Stationarity coincidence**:
`∇ (TauCeti.moreauEnvelope f γ) x = 0 ↔ 0 ∈ innerLimitingSubdiff f x`. -/
theorem gradient_moreauEnvelope_eq_zero_iff_zero_mem_innerLimitingSubdiff {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    ∇ (TauCeti.moreauEnvelope f γ) x = 0 ↔
      (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff f x := by
  rw [gradient_moreauEnvelope_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ x]
  have hprox := (eq_proximalMap_iff_mem_innerLimitingSubdiff_of_isErealWeaklyConvex
    hprop hlsc hwc hγ hργ (x := x) (p := x)).symm
  rw [sub_self, smul_zero] at hprox
  rw [hprox]
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  constructor
  · intro h0
    have hx : x - TauCeti.proximalMap f γ x = 0 := by
      have := congrArg ((γ : ℝ) • ·) h0
      rwa [smul_zero, smul_inv_smul₀ hγ'.ne'] at this
    exact sub_eq_zero.1 hx
  · intro hpx
    rw [← hpx, sub_self, smul_zero]

/-- **Yosida resolvent identity**:
`v = ∇ (TauCeti.moreauEnvelope f γ) z ↔ ∃ p : H, v ∈ innerLimitingSubdiff f p ∧ z = p + γ • v`. -/
theorem gradient_moreauEnvelope_eq_iff_mem_innerLimitingSubdiff {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) {z v : H} :
    v = ∇ (TauCeti.moreauEnvelope f γ) z ↔
      ∃ p : H, v ∈ VariationalAnalysis.innerLimitingSubdiff f p ∧ z = p + (γ : ℝ) • v := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  constructor
  · rintro rfl
    refine ⟨TauCeti.proximalMap f γ z, ?_, ?_⟩
    · rw [gradient_moreauEnvelope_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ z]
      exact smul_sub_proximalMap_mem_innerLimitingSubdiff hprop hlsc hwc hγ hργ z
    · rw [gradient_moreauEnvelope_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ z,
        smul_inv_smul₀ hγ'.ne', add_sub_cancel]
  · rintro ⟨p, hp, rfl⟩
    have hv_eq : ((γ : ℝ)⁻¹ • ((p + (γ : ℝ) • v) - p)) = v := by
      rw [add_sub_cancel_left, inv_smul_smul₀ hγ'.ne']
    have hp_eq : p = TauCeti.proximalMap f γ (p + (γ : ℝ) • v) :=
      (eq_proximalMap_iff_mem_innerLimitingSubdiff_of_isErealWeaklyConvex
        hprop hlsc hwc hγ hργ).2 (by rwa [hv_eq])
    rw [gradient_moreauEnvelope_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ, ← hp_eq, hv_eq]

end ExtendedWeakMoreau

/-! ### Moreau Semigroup Inequality and Local Convexity Transfer -/

section SemigroupAndConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Differentiable functions on a convex set `U` with monotone gradient are convex on `U`. -/
theorem convexOn_of_monotone_gradient {U : Set H} {g : H → ℝ} {G : H → H}
    (hU : Convex ℝ U) (hgrad : ∀ x ∈ U, HasGradientAt g (G x) x)
    (hmono : ∀ x ∈ U, ∀ y ∈ U, 0 ≤ ⟪G x - G y, x - y⟫) :
    ConvexOn ℝ U g := by
  refine ⟨hU, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set z : H := a • x + b • y
  have hz : z ∈ U := hU hx hy ha hb hab
  have hsec {w : H} (hw : w ∈ U) : ⟪G z, w - z⟫ ≤ g w - g z := by
    let φ : ℝ → ℝ := fun t ↦ g (z + t • (w - z))
    let φ' : ℝ → ℝ := fun t ↦ ⟪G (z + t • (w - z)), w - z⟫
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (w - z) ∈ U := fun t ht ↦ by
      have hc := hU hz hw (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      rwa [show (1 - t) • z + t • w = z + t • (w - z) by module] at hc
    have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
      have hmap : ContinuousOn (fun t : ℝ ↦ z + t • (w - z)) (Icc (0 : ℝ) 1) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      exact ContinuousOn.comp (fun u hu ↦ (hgrad u hu).continuousAt.continuousWithinAt) hmap
        (fun t ht ↦ hmem t ht)
    have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ z + s • (w - z)) (w - z) t := by
        simpa using ((hasDerivAt_id t).smul_const (w - z)).const_add z
      have h0 : HasDerivAt (g ∘ fun s : ℝ ↦ z + s • (w - z)) (φ' t) t := by
        simpa [φ', InnerProductSpace.toDual_apply_apply] using
          (hgrad _ (hmem t (Ioo_subset_Icc_self ht))).hasFDerivAt.comp_hasDerivAt t hline
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' (by norm_num : (0 : ℝ) < 1) hcont hd
    simp only [φ, φ', zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, div_one] at hslope
    set wc : H := z + c • (w - z)
    have hwc : wc ∈ U := hmem c (Ioo_subset_Icc_self hc)
    have hm := hmono wc hwc z hz
    have hwc_sub : wc - z = c • (w - z) := by simp only [wc]; module
    rw [hwc_sub, inner_sub_left, real_inner_smul_right, real_inner_smul_right, hslope] at hm
    have hle : c * ⟪G z, w - z⟫ ≤ c * (g w - g z) := by linarith
    exact le_of_mul_le_mul_left hle hc.1
  have hx_le := hsec hx
  have hy_le := hsec hy
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    simp only [z]
    calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
        = (a • x + b • y) - (a + b) • (a • x + b • y) := by module
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hinner : a * ⟪G z, x - z⟫ + b * ⟪G z, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hpos : 0 ≤ a * (g x - g z) + b * (g y - g z) := by
    nlinarith [mul_le_mul_of_nonneg_left hx_le ha, mul_le_mul_of_nonneg_left hy_le hb]
  rw [show g z = a * g z + b * g z by linear_combination -g z * hab]
  linarith

omit [CompleteSpace H] in
private lemma div_norm_sub_le_add_div {γ lam : ℝ} (hγ : 0 < γ) (hgl : γ < lam) (x y w : H) :
    ‖y - x‖ ^ 2 / (2 * lam) ≤ ‖y - w‖ ^ 2 / (2 * γ) + ‖w - x‖ ^ 2 / (2 * (lam - γ)) := by
  have hlam : 0 < lam := hγ.trans hgl
  have hlg : 0 < lam - γ := sub_pos.2 hgl
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hlg_ne : lam - γ ≠ 0 := hlg.ne'
  have hid : ‖y - w‖ ^ 2 / (2 * γ) + ‖w - x‖ ^ 2 / (2 * (lam - γ)) - ‖y - x‖ ^ 2 / (2 * lam) =
      (lam / (2 * γ * (lam - γ))) *
        ‖w - (((lam - γ) / lam) • y + (γ / lam) • x)‖ ^ 2 := by
    have hvec : w - (((lam - γ) / lam) • y + (γ / lam) • x) =
        ((lam - γ) / lam) • (w - y) + (γ / lam) • (w - x) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul,
        show (lam - γ) / lam + γ / lam = 1 by field_simp; ring, one_smul]
    rw [hvec, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg hlg.le hlam.le),
      Real.norm_of_nonneg (div_nonneg hγ.le hlam.le),
      real_inner_smul_left, real_inner_smul_right, norm_sub_rev y w]
    have hxy : ‖y - x‖ ^ 2 = ‖w - y‖ ^ 2 + ‖w - x‖ ^ 2 - 2 * ⟪w - y, w - x⟫ := by
      rw [show y - x = (w - x) - (w - y) by abel, norm_sub_sq_real, real_inner_comm (w - x) (w - y)]
      ring
    rw [hxy]
    field_simp
    ring
  have hnn : 0 ≤ (lam / (2 * γ * (lam - γ))) *
      ‖w - (((lam - γ) / lam) • y + (γ / lam) • x)‖ ^ 2 := by positivity
  linarith

/-- **Moreau envelope semigroup upper bound**: for any proper lsc `ρ`-weakly convex functional
`f : H → EReal` with `0 < γ < λ` and `0 < 1 - ρ * λ`,
`moreauEnvelope f λ x ≤ moreauEnvelope f γ w + ‖w - x‖ ^ 2 / (2 * (λ - γ))` for all `x, w : H`. -/
theorem moreauEnvelope_le_moreauEnvelope_add_div {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    (hρ : 0 ≤ ρ) {γ lam : ℝ≥0} (hγ : 0 < γ) (hgl : γ < lam)
    (hρl : 0 < 1 - ρ * (lam : ℝ)) (x w : H) :
    TauCeti.moreauEnvelope f lam x ≤
      TauCeti.moreauEnvelope f γ w + ‖w - x‖ ^ 2 / (2 * ((lam : ℝ) - (γ : ℝ))) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hgl' : (γ : ℝ) < (lam : ℝ) := NNReal.coe_lt_coe.2 hgl
  have hlam : 0 < lam := hγ.trans hgl
  have hργ : 0 < 1 - ρ * (γ : ℝ) := by nlinarith
  set y : H := TauCeti.proximalMap f γ w
  have hy_top : f y ≠ ⊤ := apply_proximalMap_ne_top_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ w
  have hle_lam := moreauEnvelope_le_toReal_add_div_of_isErealWeaklyConvex
    hprop hlsc hwc hlam hρl x hy_top
  have heq_gam := moreauEnvelope_eq_toReal_add_div_of_isErealWeaklyConvex
    hprop hlsc hwc hγ hργ w
  have hquad := div_norm_sub_le_add_div hγ' hgl' x y w
  rw [norm_sub_rev y x, norm_sub_rev y w] at hquad
  linarith

/-- **Exact Moreau semigroup attainment at a Yosida fixed point**: if
`z = x - (λ - γ) • ∇ (moreauEnvelope f γ) z`, then `proximalMap f λ x = proximalMap f γ z` and
`moreauEnvelope f λ x = moreauEnvelope f γ z + ‖z - x‖ ^ 2 / (2 * (λ - γ))`. -/
theorem moreauEnvelope_eq_moreauEnvelope_add_div_of_yosida {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    (hρ : 0 ≤ ρ) {γ lam : ℝ≥0} (hγ : 0 < γ) (hgl : γ < lam)
    (hρl : 0 < 1 - ρ * (lam : ℝ)) {x z : H}
    (hz : z = x - ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) z) :
    TauCeti.proximalMap f lam x = TauCeti.proximalMap f γ z ∧
      TauCeti.moreauEnvelope f lam x =
        TauCeti.moreauEnvelope f γ z + ‖z - x‖ ^ 2 / (2 * ((lam : ℝ) - (γ : ℝ))) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 (hγ.trans hgl)
  have hgl' : (γ : ℝ) < (lam : ℝ) := NNReal.coe_lt_coe.2 hgl
  have hlg : (lam : ℝ) - (γ : ℝ) ≠ 0 := (sub_pos.2 hgl').ne'
  have hργ : 0 < 1 - ρ * (γ : ℝ) := by nlinarith
  set y : H := TauCeti.proximalMap f γ z
  set v : H := ∇ (TauCeti.moreauEnvelope f γ) z
  have hv_def : v = (γ : ℝ)⁻¹ • (z - y) :=
    gradient_moreauEnvelope_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ z
  have hv_mem : v ∈ VariationalAnalysis.innerLimitingSubdiff f y := by
    rw [hv_def]
    exact smul_sub_proximalMap_mem_innerLimitingSubdiff hprop hlsc hwc hγ hργ z
  have hzy : z - y = (γ : ℝ) • v := by rw [hv_def, smul_inv_smul₀ hγ'.ne']
  have hxz : x - z = ((lam : ℝ) - (γ : ℝ)) • v := by
    rw [hz, sub_sub_cancel]
  have hxy : x - y = (lam : ℝ) • v := by
    calc x - y = (x - z) + (z - y) := by abel
      _ = ((lam : ℝ) - (γ : ℝ)) • v + (γ : ℝ) • v := by rw [hxz, hzy]
      _ = (lam : ℝ) • v := by rw [← add_smul, sub_add_cancel]
  have hv_lam : (lam : ℝ)⁻¹ • (x - y) = v := by rw [hxy, inv_smul_smul₀ hlam'.ne']
  have hy_eq : TauCeti.proximalMap f lam x = y :=
    ((eq_proximalMap_iff_mem_innerLimitingSubdiff_of_isErealWeaklyConvex
      hprop hlsc hwc (hγ.trans hgl) hρl).2 (hv_lam ▸ hv_mem)).symm
  refine ⟨hy_eq, ?_⟩
  rw [moreauEnvelope_eq_toReal_add_div_of_isErealWeaklyConvex
      hprop hlsc hwc (hγ.trans hgl) hρl x,
    moreauEnvelope_eq_toReal_add_div_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ z,
    hy_eq]
  change (f y).toReal + ‖x - y‖ ^ 2 / (2 * (lam : ℝ)) =
    (f y).toReal + ‖z - y‖ ^ 2 / (2 * (γ : ℝ)) + ‖z - x‖ ^ 2 / (2 * ((lam : ℝ) - (γ : ℝ)))
  rw [hxy, hzy, norm_sub_rev z x, hxz, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg hlam'.le, Real.norm_of_nonneg hγ'.le,
    Real.norm_of_nonneg (sub_pos.2 hgl').le, mul_pow, mul_pow, mul_pow]
  field_simp
  ring

/-- **Local convexity transfer for Moreau envelopes**: if `e_γ f` is convex on a convex set `s`
and every `x ∈ t` (`Convex ℝ t`) admits `z ∈ s` solving `z = x - (λ - γ) • ∇ (e_γ f) z`, then
`e_λ f` is convex on `t`. -/
theorem convexOn_moreauEnvelope_of_convexOn_moreauEnvelope {ρ : ℝ} {f : H → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f) (hwc : IsErealWeaklyConvex ρ f)
    (hρ : 0 ≤ ρ) {γ lam : ℝ≥0} (hγ : 0 < γ) (hgl : γ < lam)
    (hρl : 0 < 1 - ρ * (lam : ℝ)) {s t : Set H} (ht : Convex ℝ t)
    (hs_conv : ConvexOn ℝ s (TauCeti.moreauEnvelope f γ))
    (hz_exists : ∀ x ∈ t, ∃ z ∈ s,
      z = x - ((lam : ℝ) - (γ : ℝ)) • ∇ (TauCeti.moreauEnvelope f γ) z) :
    ConvexOn ℝ t (TauCeti.moreauEnvelope f lam) := by
  have hgl' : (γ : ℝ) < (lam : ℝ) := NNReal.coe_lt_coe.2 hgl
  refine ⟨ht, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  obtain ⟨z₁, hz₁s, hz₁⟩ := hz_exists x₁ hx₁
  obtain ⟨z₂, hz₂s, hz₂⟩ := hz_exists x₂ hx₂
  set xθ : H := a • x₁ + b • x₂
  set zθ : H := a • z₁ + b • z₂
  have hzθs : zθ ∈ s := hs_conv.1 hz₁s hz₂s ha hb hab
  have hsem := moreauEnvelope_le_moreauEnvelope_add_div
    hprop hlsc hwc hρ hγ hgl hρl xθ zθ
  have hgam := hs_conv.2 hz₁s hz₂s ha hb hab
  simp only [smul_eq_mul] at hgam
  have heq₁ := (moreauEnvelope_eq_moreauEnvelope_add_div_of_yosida
    hprop hlsc hwc hρ hγ hgl hρl hz₁).2
  have heq₂ := (moreauEnvelope_eq_moreauEnvelope_add_div_of_yosida
    hprop hlsc hwc hρ hγ hgl hρl hz₂).2
  have hnorm_sq : ‖zθ - xθ‖ ^ 2 ≤ a * ‖z₁ - x₁‖ ^ 2 + b * ‖z₂ - x₂‖ ^ 2 := by
    rw [show zθ - xθ = a • (z₁ - x₁) + b • (z₂ - x₂) by simp only [zθ, xθ]; module,
      norm_convex_combo_sq_ereal (z₁ - x₁) (z₂ - x₂) ha hb hab]
    nlinarith [mul_nonneg ha hb, sq_nonneg ‖(z₁ - x₁) - (z₂ - x₂)‖]
  have hden : 0 < 2 * ((lam : ℝ) - (γ : ℝ)) := by linarith
  have hdiv : ‖zθ - xθ‖ ^ 2 / (2 * ((lam : ℝ) - (γ : ℝ))) ≤
      a * (‖z₁ - x₁‖ ^ 2 / (2 * ((lam : ℝ) - (γ : ℝ)))) +
        b * (‖z₂ - x₂‖ ^ 2 / (2 * ((lam : ℝ) - (γ : ℝ)))) := by
    rw [div_le_iff₀ hden]
    calc ‖zθ - xθ‖ ^ 2 ≤ a * ‖z₁ - x₁‖ ^ 2 + b * ‖z₂ - x₂‖ ^ 2 := hnorm_sq
      _ = (a * (‖z₁ - x₁‖ ^ 2 / (2 * ((lam : ℝ) - (γ : ℝ)))) +
            b * (‖z₂ - x₂‖ ^ 2 / (2 * ((lam : ℝ) - (γ : ℝ))))) *
            (2 * ((lam : ℝ) - (γ : ℝ))) := by field_simp
  calc TauCeti.moreauEnvelope f lam xθ
      ≤ TauCeti.moreauEnvelope f γ zθ + ‖zθ - xθ‖ ^ 2 / (2 * ((lam : ℝ) - (γ : ℝ))) := hsem
    _ ≤ (a * TauCeti.moreauEnvelope f γ z₁ + b * TauCeti.moreauEnvelope f γ z₂) +
          (a * (‖z₁ - x₁‖ ^ 2 / (2 * ((lam : ℝ) - (γ : ℝ)))) +
            b * (‖z₂ - x₂‖ ^ 2 / (2 * ((lam : ℝ) - (γ : ℝ))))) := add_le_add hgam hdiv
    _ = a * (TauCeti.moreauEnvelope f γ z₁ + ‖z₁ - x₁‖ ^ 2 / (2 * ((lam : ℝ) - (γ : ℝ)))) +
          b * (TauCeti.moreauEnvelope f γ z₂ + ‖z₂ - x₂‖ ^ 2 / (2 * ((lam : ℝ) - (γ : ℝ)))) := by
        ring
    _ = a * TauCeti.moreauEnvelope f lam x₁ + b * TauCeti.moreauEnvelope f lam x₂ := by
        rw [← heq₁, ← heq₂]

end SemigroupAndConvexity

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive and sharpness witnesses on `ℝ` for `IsErealWeaklyConvex` and its Moreau envelope
calculus: `f(z) = -z ^ 2 / 2` is proper, continuous, and globally `1`-weakly convex (and not
`ρ`-weakly convex for `ρ < 1`), and for `0 < γ < 1` its Moreau envelope `e_γ f(x) = -x^2 / (2(1-γ))`
is $C^1$ with gradient `-x / (1 - γ)` and proximal map `x / (1 - γ)`. -/
theorem exists_nontrivial_ereal_weak_moreau_witness :
    let f : ℝ → EReal := fun z ↦ ((-(1 / 2 : ℝ) * z ^ 2 : ℝ) : EReal)
    TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ IsErealWeaklyConvex 1 f ∧
      (∀ ρ < (1 : ℝ), ¬ IsErealWeaklyConvex ρ f) ∧
      ∀ {γ : ℝ≥0}, 0 < γ → (γ : ℝ) < 1 →
        ContDiff ℝ 1 (TauCeti.moreauEnvelope f γ) ∧
          TauCeti.proximalMap f γ 2 = 2 / (1 - (γ : ℝ)) := by
  intro f
  have hprop : TauCeti.IsProper f := TauCeti.isProper_coe _
  have hlsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp (continuous_const.mul (continuous_pow 2))).lowerSemicontinuous
  have hwc : IsErealWeaklyConvex 1 f := by
    rw [isErealWeaklyConvex_coe_iff, isWeaklyConvex_iff]
    convert convexOn_const (0 : ℝ) convex_univ using 1
    ext z
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨hprop, hlsc, hwc, fun ρ hρ hbad ↦ ?_, fun {γ} hγ hγ1 ↦ ?_⟩
  · have hsec := hbad 1 (mem_univ 1) (-1) (mem_univ (-1)) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [f, smul_eq_mul, Real.norm_eq_abs, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hsec
    norm_num at hsec
    linarith
  · have hργ : 0 < 1 - (1 : ℝ) * (γ : ℝ) := by linarith
    refine ⟨contDiff_one_moreauEnvelope_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ, ?_⟩
    symm
    rw [eq_proximalMap_iff_mem_innerLimitingSubdiff_of_isErealWeaklyConvex hprop hlsc hwc hγ hργ,
      mem_innerLimitingSubdiff_iff_quadratic_lower hprop.ne_bot hwc]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
    simp only [f, smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hγ).ne'
    have h1γ_ne : 1 - (γ : ℝ) ≠ 0 := by linarith
    have hdiff : -(1 / 2 : ℝ) * y ^ 2 -
        (-(1 / 2 : ℝ) * (2 / (1 - (γ : ℝ))) ^ 2 +
          ((γ : ℝ)⁻¹ * (2 - 2 / (1 - (γ : ℝ))) * (y - 2 / (1 - (γ : ℝ))) -
            (1 / 2 : ℝ) * (y - 2 / (1 - (γ : ℝ))) ^ 2)) = 0 := by
      field_simp
      ring
    linarith

end Witnesses

end NonsmoothOptimization
