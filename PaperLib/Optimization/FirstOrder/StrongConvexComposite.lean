/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.ProximalMoreau.Basic
public import PaperLib.Optimization.FirstOrder.VariableMetricProx

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Closed Proper Strongly Convex Functionals and Composite Subdifferential Calculus

Reusable theory of closed proper `μ`-strongly convex extended-real functionals on real inner product
and Hilbert spaces, building on `Optimization.ProxMoreau.IsClosedProperConvex`, `TauCeti.IsProper`,
`TauCeti.IsStrongConvexEReal`, `TauCeti.erealCompositeObj`, `TauCeti.subdifferential`, and
`TauCeti.moreauYosidaResolvent`, proved under standard Lean axioms:

1. **Effective-domain and composite closure helpers on
   `Optimization.ProxMoreau.IsClosedProperConvex`**: convexity of the effective domain
   `{x | h x ≠ ⊤}`, convexity of `(h ·).toReal` on the effective domain, preservation under
   `TauCeti.erealCompositeObj`, and embedding into `0`-strong convexity.
2. **Closed proper `μ`-strongly convex functionals (`Optimization.IsClosedProperStrongConvex`)**:
   conjunction of `0 ≤ μ`, `Optimization.ProxMoreau.IsClosedProperConvex`, and
   `TauCeti.IsStrongConvexEReal μ`, monotonicity in `μ`, composite sum closure, quadratic
   regularization (`add_quad`), quadratic de-regularization (`sub_quad`), and the subgradient
   tangent-paraboloid inequality.
3. **Smooth-plus-nonsmooth subdifferential calculus**: exact subdifferential sum rule
   `u ∈ ∂(f + h)(x) ↔ u - ∇f(x) ∈ ∂h(x)` for convex differentiable `f : H → ℝ` and proper convex
   `h : H → EReal`, plus quadratic-perturbation optimality characterizations.
4. **Hilbert-space attainment and minimum-distance minimizers**: unique global minimizers for
   strongly convex and quadratically penalized functionals, and unique minimum-distance projections
   onto nonempty minimizer sets of closed proper convex functionals.
5. **Non-vacuity and sharpness witnesses**: `1`-strong convexity of `(x ↦ ‖x‖ ^ 2 / 2)` and failure
   of positive-modulus strong convexity for constant functionals on nontrivial spaces.

## Main declarations

- **Extensions on `Optimization.ProxMoreau.IsClosedProperConvex` and strongly convex predicates**:
  `Optimization.ProxMoreau.IsClosedProperConvex.convex_dom`,
  `Optimization.ProxMoreau.IsClosedProperConvex.convexOn_toReal`,
  `Optimization.ProxMoreau.IsClosedProperConvex.erealCompositeObj`,
  `Optimization.ProxMoreau.IsClosedProperConvex.isClosedProperStrongConvex_zero`,
  `Optimization.IsClosedProperStrongConvex`, `Optimization.isClosedProperStrongConvex_def`,
  `Optimization.isClosedProperStrongConvex_iff`,
  `Optimization.IsClosedProperStrongConvex.mono`,
  `Optimization.IsClosedProperStrongConvex.of_strongConvexOn_continuous`,
  `Optimization.IsClosedProperStrongConvex.erealCompositeObj`,
  `Optimization.IsClosedProperStrongConvex.add_quad`,
  `Optimization.IsClosedProperStrongConvex.sub_quad`,
  `Optimization.IsClosedProperStrongConvex.subgradient_ineq`.
- **Composite subdifferential calculus & Hilbert minimizers**:
  `Optimization.mem_subdifferential_erealCompositeObj_iff`,
  `Optimization.isMinOn_add_quad_iff_mem_subdifferential`,
  `Optimization.mem_subdifferential_add_quad_iff`,
  `Optimization.IsClosedProperStrongConvex.existsUnique_isMin`,
  `Optimization.existsUnique_isMin_add_quad`,
  `Optimization.existsUnique_closest_minimizer`.
- **Non-vacuity and sharpness witnesses**:
  `Optimization.isClosedProperStrongConvex_half_norm_sq`,
  `Optimization.not_isClosedProperStrongConvex_const_of_pos`.

## References

* Matthew X. Burns, Jiaming Liang, *Improved Analysis of Restarted Accelerated Gradient and
  Augmented Lagrangian Methods via Inexact Proximal Point Frameworks*, arXiv:2602.17878 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Optimization

open ProxMoreau

/-! ### 1. Closed proper convex extensions and strongly convex extended-real functionals -/

section ExtendedConvexDom

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- The effective domain `{x | h x ≠ ⊤}` of a closed proper convex functional is convex. -/
theorem ProxMoreau.IsClosedProperConvex.convex_dom {h : E → EReal}
    (hh : ProxMoreau.IsClosedProperConvex h) : Convex ℝ {x | h x ≠ ⊤} :=
  TauCeti.convex_setOf_ne_top hh.convex_epigraph

/-- The real representative `(h ·).toReal` is convex on `{x | h x ≠ ⊤}`. -/
theorem ProxMoreau.IsClosedProperConvex.convexOn_toReal {h : E → EReal}
    (hh : ProxMoreau.IsClosedProperConvex h) :
    ConvexOn ℝ {x | h x ≠ ⊤} (fun x ↦ (h x).toReal) :=
  TauCeti.convexOn_toReal hh.convex_epigraph hh.ne_bot

end ExtendedConvexDom

section ExtendedConvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma lsc_coe_add_ereal {X : Type*} [TopologicalSpace X] {f : X → ℝ} {h : X → EReal}
    (hf_cont : Continuous f) (hbot : ∀ x, h x ≠ ⊥) (hlsc : LowerSemicontinuous h) :
    LowerSemicontinuous (TauCeti.erealCompositeObj f h) := by
  intro x r hr
  rcases eq_or_ne r ⊥ with rfl | hr_bot
  · exact Filter.Eventually.of_forall fun y ↦
      bot_lt_iff_ne_bot.2 (TauCeti.erealCompositeObj_ne_bot hbot y)
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · exact absurd hr not_top_lt
  set a := r.toReal
  rw [← EReal.coe_toReal hr_top hr_bot] at hr ⊢
  classical
  set b := (h x).toReal
  let c : ℝ := if h x = ⊤ then f x - 1 else f x - (f x + b - a) / 2
  have hc_lt : c < f x ∧ ((a - c : ℝ) : EReal) < h x := by
    rcases eq_or_ne (h x) ⊤ with hx_top | hx_top
    · simp only [c, hx_top, ↓reduceIte]; exact ⟨by linarith, EReal.coe_lt_top _⟩
    · have hxb : (b : EReal) = h x := EReal.coe_toReal hx_top (hbot x)
      rw [TauCeti.erealCompositeObj_def, ← hxb, ← EReal.coe_add, gt_iff_lt,
        EReal.coe_lt_coe_iff] at hr
      simp only [c, hx_top, ↓reduceIte]
      refine ⟨by linarith, ?_⟩
      rw [← hxb, EReal.coe_lt_coe_iff]; linarith
  filter_upwards [hf_cont.continuousAt.eventually (Ioi_mem_nhds hc_lt.1),
      hlsc x _ hc_lt.2] with y hyf hyh
  rcases eq_or_ne (h y) ⊤ with hyt | hyt
  · rw [TauCeti.erealCompositeObj_def, hyt, EReal.coe_add_top]; exact EReal.coe_lt_top a
  · rw [TauCeti.erealCompositeObj_def,
      show (a : EReal) = (c : EReal) + ((a - c : ℝ) : EReal) by rw [← EReal.coe_add]; congr 1; ring]
    exact EReal.add_lt_add_of_lt_of_le (EReal.coe_lt_coe_iff.2 hyf) hyh.le (EReal.coe_ne_bot _) hyt

/-- Adding a continuous real convex function via `TauCeti.erealCompositeObj` preserves
`Optimization.ProxMoreau.IsClosedProperConvex`. -/
theorem ProxMoreau.IsClosedProperConvex.erealCompositeObj {f : H → ℝ} {h : H → EReal}
    (hf_conv : ConvexOn ℝ univ f) (hf_cont : Continuous f)
    (hh : ProxMoreau.IsClosedProperConvex h) :
    ProxMoreau.IsClosedProperConvex (TauCeti.erealCompositeObj f h) := by
  have heq : TauCeti.erealCompositeObj f h = fun x ↦ h x + (f x : EReal) := by
    ext x; rw [TauCeti.erealCompositeObj_def, add_comm]
  exact heq ▸ hh.add_coe hf_conv hf_cont

/-- An extended-real functional `φ : H → EReal` is closed, proper, and `μ`-strongly convex (`0 ≤ μ`)
if it satisfies `Optimization.ProxMoreau.IsClosedProperConvex φ` and
`TauCeti.IsStrongConvexEReal μ φ`. -/
def IsClosedProperStrongConvex (μ : ℝ) (φ : H → EReal) : Prop :=
  0 ≤ μ ∧ IsClosedProperConvex φ ∧ TauCeti.IsStrongConvexEReal μ φ

/-- Definitional unfolding of `Optimization.IsClosedProperStrongConvex`. -/
theorem isClosedProperStrongConvex_def (μ : ℝ) (φ : H → EReal) :
    IsClosedProperStrongConvex μ φ =
      (0 ≤ μ ∧ IsClosedProperConvex φ ∧ TauCeti.IsStrongConvexEReal μ φ) := by
  rfl

@[simp, grind =]
theorem isClosedProperStrongConvex_iff {μ : ℝ} {φ : H → EReal} :
    IsClosedProperStrongConvex μ φ ↔
      0 ≤ μ ∧ IsClosedProperConvex φ ∧ TauCeti.IsStrongConvexEReal μ φ := by
  rfl

private lemma strongConvexOn_quad_centered (c : ℝ) (x₀ : H) :
    StrongConvexOn univ c (fun x : H ↦ c / 2 * ‖x - x₀‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : H ↦ c / 2 * ‖x - x₀‖ ^ 2 - c / 2 * ‖x‖ ^ 2) =
      fun x ↦ -c * ⟪x, x₀⟫ + c / 2 * ‖x₀‖ ^ 2 := by ext x; rw [norm_sub_sq_real]; ring
  have hlin : ConvexOn ℝ univ (fun x : H ↦ -c * ⟪x, x₀⟫) :=
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]; linarith⟩
  exact heq ▸ hlin.add_const (c / 2 * ‖x₀‖ ^ 2)

private lemma hasFDerivAt_quad_centered (c : ℝ) (x₀ z : H) :
    HasFDerivAt (fun x : H ↦ c / 2 * ‖x - x₀‖ ^ 2) (innerSL ℝ (c • (z - x₀))) z := by
  have hsq := ((hasStrictFDerivAt_norm_sq (z - x₀)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const x₀)).const_mul (c / 2)
  refine hsq.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, real_inner_smul_left]
  ring

/-- Every `IsClosedProperConvex` functional satisfies `IsClosedProperStrongConvex 0`. -/
theorem ProxMoreau.IsClosedProperConvex.isClosedProperStrongConvex_zero {h : H → EReal}
    (hh : ProxMoreau.IsClosedProperConvex h) : IsClosedProperStrongConvex 0 h :=
  ⟨le_rfl, hh, TauCeti.isStrongConvexEReal_zero_of_convex_epigraph hh.ne_bot hh.convex_epigraph⟩

namespace IsClosedProperStrongConvex

/-- Nonnegativity `0 ≤ μ` of the strong convexity modulus. -/
theorem nonneg {μ : ℝ} {φ : H → EReal} (hφ : IsClosedProperStrongConvex μ φ) : 0 ≤ μ := hφ.1

/-- Closedness, properness, and convexity of an `IsClosedProperStrongConvex` functional. -/
theorem isClosedProperConvex {μ : ℝ} {φ : H → EReal} (hφ : IsClosedProperStrongConvex μ φ) :
    IsClosedProperConvex φ := hφ.2.1

/-- Underlying `TauCeti.IsStrongConvexEReal μ φ` property. -/
theorem isStrongConvexEReal {μ : ℝ} {φ : H → EReal} (hφ : IsClosedProperStrongConvex μ φ) :
    TauCeti.IsStrongConvexEReal μ φ := hφ.2.2

/-- Real-representative `μ`-strong convexity on `{x | φ x ≠ ⊤}`. -/
theorem strongConvexOn {μ : ℝ} {φ : H → EReal} (hφ : IsClosedProperStrongConvex μ φ) :
    StrongConvexOn {x | φ x ≠ ⊤} μ (fun x ↦ (φ x).toReal) :=
  (TauCeti.isStrongConvexEReal_iff.1 hφ.2.2).2

/-- Lowering the strong convexity parameter preserves `IsClosedProperStrongConvex`. -/
theorem mono {μ₁ μ₂ : ℝ} {φ : H → EReal} (hμ₁ : 0 ≤ μ₁) (hle : μ₁ ≤ μ₂)
    (hφ : IsClosedProperStrongConvex μ₂ φ) : IsClosedProperStrongConvex μ₁ φ :=
  ⟨hμ₁, hφ.isClosedProperConvex, hφ.isStrongConvexEReal.mono hle⟩

/-- Coercing a continuous `μ`-strongly convex real function (`0 ≤ μ`) into `EReal` yields an
`IsClosedProperStrongConvex μ` functional. -/
theorem of_strongConvexOn_continuous {μ : ℝ} {ψ : H → ℝ} (hμ : 0 ≤ μ)
    (hψ : StrongConvexOn univ μ ψ) (hcont : Continuous ψ) :
    IsClosedProperStrongConvex μ (fun x ↦ (ψ x : EReal)) := by
  have hconv : ConvexOn ℝ univ ψ := strongConvexOn_zero.1 (hψ.mono hμ)
  exact ⟨hμ, isClosedProperConvex_coe hconv hcont,
    TauCeti.isStrongConvexEReal_coe hψ⟩

private lemma add_strongConvexOn {μ c : ℝ} {g : H → ℝ} {φ : H → EReal}
    (hc : 0 ≤ c) (hg : StrongConvexOn univ c g) (hg_cont : Continuous g)
    (hφ : IsClosedProperStrongConvex μ φ) :
    IsClosedProperStrongConvex (μ + c) (TauCeti.erealCompositeObj g φ) := by
  have hg_conv : ConvexOn ℝ univ g := strongConvexOn_zero.1 (hg.mono hc)
  have hcpc := hφ.isClosedProperConvex.erealCompositeObj hg_conv hg_cont
  refine ⟨add_nonneg hφ.nonneg hc, hcpc, TauCeti.isStrongConvexEReal_iff.2 ⟨hcpc.ne_bot, ?_⟩⟩
  have hdom : {x | TauCeti.erealCompositeObj g φ x ≠ ⊤} = {x | φ x ≠ ⊤} := by ext x; simp
  rw [hdom]
  refine ⟨hφ.isClosedProperConvex.convex_dom, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hφ_sc := hφ.strongConvexOn.2 hx hy ha hb hab
  have hg_sc := hg.2 (mem_univ x) (mem_univ y) ha hb hab
  have hto {z : H} (hz : φ z ≠ ⊤) :
      (TauCeti.erealCompositeObj g φ z).toReal = g z + (φ z).toReal := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hφ.isClosedProperConvex.ne_bot z) hz,
      EReal.toReal_coe, TauCeti.compositeObj_def]
  dsimp only at hφ_sc ⊢
  rw [hto (hφ.isClosedProperConvex.convex_dom hx hy ha hb hab), hto hx, hto hy]
  simp only [smul_eq_mul] at hφ_sc hg_sc ⊢
  linarith

/-- Adding a continuous `μ`-strongly convex real function `g` (`0 ≤ μ`) to a closed proper convex
functional `h` yields an `IsClosedProperStrongConvex μ` composite objective. -/
theorem erealCompositeObj {μ : ℝ} {g : H → ℝ} {h : H → EReal} (hμ : 0 ≤ μ)
    (hg : StrongConvexOn univ μ g) (hg_cont : Continuous g) (hh : IsClosedProperConvex h) :
    IsClosedProperStrongConvex μ (TauCeti.erealCompositeObj g h) := by
  simpa only [zero_add] using add_strongConvexOn hμ hg hg_cont hh.isClosedProperStrongConvex_zero

/-- Adding `(c / 2) * ‖· - x₀‖ ^ 2` (`0 ≤ c`) increases the strong convexity modulus by `c`. -/
theorem add_quad {μ c : ℝ} {φ : H → EReal} (hc : 0 ≤ c) (x₀ : H)
    (hφ : IsClosedProperStrongConvex μ φ) :
    IsClosedProperStrongConvex (μ + c) (fun x ↦ φ x + ((c / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) := by
  have heq : (fun x ↦ φ x + ((c / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) =
      TauCeti.erealCompositeObj (fun x ↦ c / 2 * ‖x - x₀‖ ^ 2) φ := by
    ext x; rw [TauCeti.erealCompositeObj_def, add_comm]
  exact heq ▸ add_strongConvexOn hc (strongConvexOn_quad_centered c x₀) (by fun_prop) hφ

/-- First-order tangent-paraboloid inequality for subgradients of `IsClosedProperStrongConvex μ φ`.
-/
theorem subgradient_ineq {μ : ℝ} {φ : H → EReal} (hφ : IsClosedProperStrongConvex μ φ) {z u : H}
    (hu : u ∈ TauCeti.subdifferential (innerₗ H) φ z) {x : H} (hx : φ x ≠ ⊤) :
    (φ z).toReal + ⟪u, x - z⟫ + μ / 2 * ‖x - z‖ ^ 2 ≤ (φ x).toReal := by
  have h := TauCeti.toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential
    hφ.isStrongConvexEReal hu hx
  rwa [real_inner_comm] at h

end IsClosedProperStrongConvex

/-- Subtracting `(c / 2) * ‖· - x₀‖ ^ 2` from an `IsClosedProperStrongConvex (μ + c)` functional
leaves an `IsClosedProperStrongConvex μ` functional (`0 ≤ μ`). -/
theorem IsClosedProperStrongConvex.sub_quad {μ c : ℝ} {Γ : H → EReal} (hμ : 0 ≤ μ)
    (x₀ : H) (hΓ : IsClosedProperStrongConvex (μ + c) Γ) :
    IsClosedProperStrongConvex μ (fun x ↦ Γ x - ((c / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) := by
  set Φ : H → EReal := fun x ↦ Γ x - ((c / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)
  have heq : Φ = TauCeti.erealCompositeObj (fun x ↦ -(c / 2 * ‖x - x₀‖ ^ 2)) Γ := by
    ext x; dsimp only [Φ]
    rw [TauCeti.erealCompositeObj_def, add_comm, EReal.coe_neg, sub_eq_add_neg]
  have hne_bot : ∀ x, Φ x ≠ ⊥ :=
    heq ▸ TauCeti.erealCompositeObj_ne_bot hΓ.isClosedProperConvex.ne_bot
  have hdom : {x | Φ x ≠ ⊤} = {x | Γ x ≠ ⊤} := by ext x; simp [heq]
  have hlsc : LowerSemicontinuous Φ := heq ▸ lsc_coe_add_ereal (by fun_prop)
    hΓ.isClosedProperConvex.ne_bot hΓ.isClosedProperConvex.lowerSemicontinuous
  have hsc : StrongConvexOn {x | Φ x ≠ ⊤} μ (fun x ↦ (Φ x).toReal) := by
    rw [hdom]
    refine ⟨hΓ.isClosedProperConvex.convex_dom, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hΓ_sc := hΓ.strongConvexOn.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hΓ_sc ⊢
    have hto (z : H) (hz : Γ z ≠ ⊤) :
        (Φ z).toReal = (Γ z).toReal - c / 2 * ‖z - x₀‖ ^ 2 := by
      rw [heq, TauCeti.erealCompositeObj_eq_coe_compositeObj (hΓ.isClosedProperConvex.ne_bot z) hz,
        EReal.toReal_coe, TauCeti.compositeObj_def]; ring
    rw [hto x hx, hto y hy, hto _ (hΓ.isClosedProperConvex.convex_dom hx hy ha hb hab)]
    have hcomb : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
      calc (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (x - x₀) + b • (y - x₀) := by module
    have h1 : ‖a • (x - x₀) + b • (y - x₀)‖ ^ 2 =
        a ^ 2 * ‖x - x₀‖ ^ 2 + 2 * a * b * ⟪x - x₀, y - x₀⟫ + b ^ 2 * ‖y - x₀‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right]; ring
    have h2 := norm_sub_sq_real (x - x₀) (y - x₀)
    rw [show (x - x₀) - (y - x₀) = x - y by abel] at h2
    have hnorm : ‖(a • x + b • y) - x₀‖ ^ 2 =
        a * ‖x - x₀‖ ^ 2 + b * ‖y - x₀‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
      rw [hcomb, h1]
      nlinarith [show a ^ 2 = a - a * b by rw [show b = 1 - a by linarith]; ring,
        show b ^ 2 = b - a * b by rw [show a = 1 - b by linarith]; ring]
    rw [hnorm]; linarith
  have hconv_epi : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2} := by
    classical
    have hite : Φ = fun x ↦ if x ∈ {z | Φ z ≠ ⊤} then ((Φ x).toReal : EReal) else ⊤ := by
      ext x; by_cases hx : Φ x ≠ ⊤
      · simp [hx, EReal.coe_toReal hx (hne_bot x)]
      · simp [not_not.1 hx]
    exact hite ▸ TauCeti.convexOn_iff_convex_epigraph_ite.1 (strongConvexOn_zero.1 (hsc.mono hμ))
  obtain ⟨x₁, hx₁⟩ := hΓ.isClosedProperConvex.exists_ne_top
  exact ⟨hμ, isClosedProperConvex_iff.2
    ⟨TauCeti.isProper_iff.2 ⟨hne_bot, x₁, by simpa [heq] using hx₁⟩, hconv_epi, hlsc⟩,
    TauCeti.isStrongConvexEReal_iff.2 ⟨hne_bot, hsc⟩⟩

/-! ### 2. Subdifferential calculus and quadratic-penalized minimizers -/

/-- Sum rule for subdifferentials of `erealCompositeObj f h` when `f` is convex with Fréchet
gradient `g` on all of `H`. -/
theorem mem_subdifferential_erealCompositeObj_iff {f : H → ℝ} {g : H → H} {h : H → EReal}
    (hh : TauCeti.IsProper h) (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (x u : H) :
    u ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f h) x ↔
      u - g x ∈ TauCeti.subdifferential (innerₗ H) h x := by
  let fTil : H → ℝ := fun z ↦ f z - ⟪u, z⟫
  let gTil : H → H := fun z ↦ g z - u
  have hfTil_conv : ConvexOn ℝ univ fTil := ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
    have h1 := hf_conv.2 (mem_univ z₁) (mem_univ z₂) ha hb hab
    simp only [fTil, smul_eq_mul, inner_add_right, real_inner_smul_right] at h1 ⊢; linarith⟩
  have hfTil_deriv : ∀ z, HasFDerivAt fTil (innerSL ℝ (gTil z)) z := fun z ↦
    ((hf_deriv z).sub (innerSL ℝ u).hasFDerivAt).congr_fderiv (by ext v; simp [gTil])
  have hsub_iff : u ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj f h) x ↔
      ∀ z : H, TauCeti.erealCompositeObj fTil h x ≤ TauCeti.erealCompositeObj fTil h z := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨fun ⟨_, hx_top, hle⟩ z ↦ ?_, fun hmin ↦ ?_⟩
    · rcases eq_or_ne (h z) ⊤ with hzt | hzt
      · simp [TauCeti.erealCompositeObj_def, hzt]
      have hx_htop : h x ≠ ⊤ := mt (TauCeti.erealCompositeObj_eq_top_iff (f := f)).2 hx_top
      have h1 := hle z
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot x) hx_htop,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot z) hzt,
        innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot x) hx_htop,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot z) hzt, EReal.coe_le_coe_iff]
      simp only [TauCeti.compositeObj_def, fTil] at h1 ⊢; rw [inner_sub_right] at h1; linarith
    · obtain ⟨z₀, hz₀⟩ := hh.exists_ne_top
      have hx_htop : h x ≠ ⊤ := fun htop ↦ hz₀ <| by
        have h0 := hmin z₀
        rwa [TauCeti.erealCompositeObj_def, htop, EReal.coe_add_top, top_le_iff,
          TauCeti.erealCompositeObj_eq_top_iff] at h0
      refine ⟨TauCeti.erealCompositeObj_ne_bot hh.ne_bot x, by simpa using hx_htop, fun z ↦ ?_⟩
      rcases eq_or_ne (h z) ⊤ with hzt | hzt
      · simp [TauCeti.erealCompositeObj_def, hzt]
      have h1 := hmin z
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot x) hx_htop,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot z) hzt, EReal.coe_le_coe_iff] at h1
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot x) hx_htop,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot z) hzt,
        innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [TauCeti.compositeObj_def, fTil] at h1 ⊢; rw [inner_sub_right]; linarith
  have hneg_eq : -gTil x = u - g x := by simp [gTil]
  exact hsub_iff.trans <| (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le
    hh hconv hfTil_conv hfTil_deriv x).symm.trans (by rw [hneg_eq])

/-- Subdifferential optimality for adding a quadratic `(aInv / 2) * ‖· - x₀‖ ^ 2`:
`z` globally minimizes `x ↦ φ x + ((aInv / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)` iff
`aInv • (x₀ - z) ∈ TauCeti.subdifferential (innerₗ H) φ z`. -/
theorem isMinOn_add_quad_iff_mem_subdifferential {φ : H → EReal}
    (hφ : IsClosedProperConvex φ) {aInv : ℝ} (ha : 0 ≤ aInv) (x₀ z : H) :
    (∀ x : H, φ z + ((aInv / 2 * ‖z - x₀‖ ^ 2 : ℝ) : EReal) ≤
        φ x + ((aInv / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) ↔
      aInv • (x₀ - z) ∈ TauCeti.subdifferential (innerₗ H) φ z := by
  let q : H → ℝ := fun x ↦ aInv / 2 * ‖x - x₀‖ ^ 2
  let gq : H → H := fun x ↦ aInv • (x - x₀)
  have hq_conv : ConvexOn ℝ univ q :=
    strongConvexOn_zero.1 ((strongConvexOn_quad_centered aInv x₀).mono ha)
  have h0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.erealCompositeObj q φ) z ↔
      ∀ x : H, φ z + ((q z : ℝ) : EReal) ≤ φ x + ((q x : ℝ) : EReal) := by
    have hcomp_prop : TauCeti.IsProper (TauCeti.erealCompositeObj q φ) :=
      TauCeti.isProper_iff.2 ⟨TauCeti.erealCompositeObj_ne_bot hφ.ne_bot,
        let ⟨x₁, hx₁⟩ := hφ.exists_ne_top; ⟨x₁, by simpa using hx₁⟩⟩
    rw [TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ H) hcomp_prop z]
    exact forall_congr' fun _ ↦ by simp only [TauCeti.erealCompositeObj_def, add_comm]
  have heq : 0 - gq z = aInv • (x₀ - z) := by simp only [gq, zero_sub, ← smul_neg, neg_sub]
  rw [← h0, mem_subdifferential_erealCompositeObj_iff hφ.isProper hφ.convex_epigraph hq_conv
    (hasFDerivAt_quad_centered aInv x₀) z 0, heq]

/-- Adding `(c / 2) * ‖· - x₀‖ ^ 2` shifts subdifferentials by `c • (x - x₀)`. -/
theorem mem_subdifferential_add_quad_iff {c : ℝ} {φ : H → EReal}
    (hc : 0 ≤ c) (hφ : IsClosedProperConvex φ) (x₀ x u : H) :
    u ∈ TauCeti.subdifferential (innerₗ H)
        (fun z ↦ φ z + ((c / 2 * ‖z - x₀‖ ^ 2 : ℝ) : EReal)) x ↔
      u - c • (x - x₀) ∈ TauCeti.subdifferential (innerₗ H) φ x := by
  let q : H → ℝ := fun z ↦ c / 2 * ‖z - x₀‖ ^ 2
  have hq_conv : ConvexOn ℝ univ q :=
    strongConvexOn_zero.1 ((strongConvexOn_quad_centered c x₀).mono hc)
  have heq : (fun z ↦ φ z + ((c / 2 * ‖z - x₀‖ ^ 2 : ℝ) : EReal)) =
      TauCeti.erealCompositeObj q φ := by ext z; rw [TauCeti.erealCompositeObj_def, add_comm]
  exact heq ▸ mem_subdifferential_erealCompositeObj_iff hφ.isProper hφ.convex_epigraph hq_conv
    (hasFDerivAt_quad_centered c x₀) x u

section HilbertMinimizers

variable [CompleteSpace H]

/-- Existence and uniqueness of global minimizer for `IsClosedProperStrongConvex μ φ` when `0 < μ`.
-/
theorem IsClosedProperStrongConvex.existsUnique_isMin {μ : ℝ} {φ : H → EReal}
    (hμ : 0 < μ) (hφ : IsClosedProperStrongConvex μ φ) :
    ∃! xStar : H, φ xStar ≠ ⊤ ∧ ∀ z : H, φ xStar ≤ φ z := by
  let ψ : H → EReal := fun x ↦ φ x - ((μ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)
  have hψ : IsClosedProperStrongConvex 0 ψ := by
    simpa only [ψ, sub_zero] using
      IsClosedProperStrongConvex.sub_quad le_rfl (0 : H) ((zero_add μ).symm ▸ hφ)
  let τ : ℝ≥0 := Real.toNNReal μ⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.2 (inv_pos.2 hμ)
  have hpen_eq (y : H) : ψ y + ((edist (0 : H) y ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal) = φ y := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_zero_left,
      Real.coe_toNNReal _ (inv_nonneg.2 hμ.le)]
    rcases eq_or_ne (φ y) ⊤ with hyt | hyt
    · simp only [ψ, hyt, EReal.top_sub_coe, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    · dsimp only [ψ]
      rw [← EReal.coe_toReal hyt (hφ.isClosedProperConvex.ne_bot y), ← EReal.coe_sub,
        ← EReal.coe_add, EReal.coe_eq_coe_iff]
      field_simp; ring
  have hmem_iff (y : H) :
      y ∈ TauCeti.moreauYosidaResolvent ψ τ 0 ↔ φ y ≠ ⊤ ∧ ∀ z : H, φ y ≤ φ z := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff]
    simp only [ne_eq, edist_ne_top, not_false_eq_true, forall_const, true_and, hpen_eq]
    refine ⟨fun hle ↦ ⟨fun htop ↦ hφ.isClosedProperConvex.exists_ne_top.elim fun z₀ hz₀ ↦ hz₀ ?_,
      hle⟩, fun ⟨_, hmin⟩ z ↦ hmin z⟩
    have h0 := hle z₀
    rwa [htop, top_le_iff] at h0
  obtain ⟨xS, hxS, hu⟩ := TauCeti.existsUnique_mem_moreauYosidaResolvent
    hψ.isClosedProperConvex.isProper hψ.isClosedProperConvex.convex_epigraph
    hψ.isClosedProperConvex.lowerSemicontinuous hτ 0
  exact ⟨xS, (hmem_iff xS).1 hxS, fun y hy ↦ hu y ((hmem_iff y).2 hy)⟩

/-- Existence and uniqueness of minimizer of `x ↦ φ x + ((aInv / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)`
when `IsClosedProperStrongConvex μ φ`, `0 ≤ aInv`, and `0 < μ + aInv`. -/
theorem existsUnique_isMin_add_quad {μ aInv : ℝ} {φ : H → EReal}
    (hφ : IsClosedProperStrongConvex μ φ) (ha : 0 ≤ aInv) (hpos : 0 < μ + aInv) (x₀ : H) :
    ∃! z : H, φ z ≠ ⊤ ∧ ∀ x : H,
      φ z + ((aInv / 2 * ‖z - x₀‖ ^ 2 : ℝ) : EReal) ≤
        φ x + ((aInv / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal) := by
  have htop_iff (z : H) :
      φ z + ((aInv / 2 * ‖z - x₀‖ ^ 2 : ℝ) : EReal) = ⊤ ↔ φ z = ⊤ := by
    rw [add_comm, ← TauCeti.erealCompositeObj_def (fun y ↦ aInv / 2 * ‖y - x₀‖ ^ 2) φ z,
      TauCeti.erealCompositeObj_eq_top_iff]
  simpa only [ne_eq, htop_iff] using (hφ.add_quad ha x₀).existsUnique_isMin hpos

/-- If `φ : H → EReal` is closed, proper, and convex, and its minimizer set `X_*` is nonempty,
then there exists a unique `xStar ∈ X_*` minimizing `‖x₀ - x‖` over `X_*`. -/
theorem existsUnique_closest_minimizer {φ : H → EReal} (hφ : IsClosedProperConvex φ)
    (x₀ : H) (hne : ∃ xStar : H, ∀ z : H, φ xStar ≤ φ z) :
    ∃! xStar : H, (∀ z : H, φ xStar ≤ φ z) ∧
      ∀ y : H, (∀ z : H, φ y ≤ φ z) → ‖x₀ - xStar‖ ≤ ‖x₀ - y‖ := by
  let Xstar : Set H := {x : H | ∀ z : H, φ x ≤ φ z}
  have hX_ne : Xstar.Nonempty := hne
  have hX_closed : IsClosed Xstar := by
    have heq : Xstar = ⋂ z : H, φ ⁻¹' Iic (φ z) := by ext x; simp [Xstar]
    exact heq ▸ isClosed_iInter fun z ↦ hφ.lowerSemicontinuous.isClosed_preimage (φ z)
  have hX_conv : Convex ℝ Xstar := by
    intro x hx y hy a b ha hb hab z
    rcases eq_or_ne (φ z) ⊤ with hzt | hzt
    · rw [hzt]; exact le_top
    obtain ⟨z₀, hz₀⟩ := hφ.exists_ne_top
    have hx_top : φ x ≠ ⊤ := ne_top_of_le_ne_top hz₀ (hx z₀)
    have hy_top : φ y ≠ ⊤ := ne_top_of_le_ne_top hz₀ (hy z₀)
    have hle := TauCeti.le_coe_of_convex_epigraph hφ.convex_epigraph hx_top hy_top ha hb hab
    have h1 := EReal.toReal_le_toReal (hx z) (hφ.ne_bot x) hzt
    have h2 := EReal.toReal_le_toReal (hy z) (hφ.ne_bot y) hzt
    have hsum : a * (φ x).toReal + b * (φ y).toReal ≤ (φ z).toReal := by
      have h3 : a * (φ z).toReal + b * (φ z).toReal = (φ z).toReal := by
        rw [← add_mul, hab, one_mul]
      nlinarith
    exact hle.trans ((EReal.coe_le_coe_iff.2 hsum).trans_eq (EReal.coe_toReal hzt (hφ.ne_bot z)))
  obtain ⟨xStar, hxStar, hnorm⟩ :=
    exists_norm_eq_iInf_of_complete_convex hX_ne hX_closed.isComplete hX_conv x₀
  have hx_min : ∀ y : H, y ∈ Xstar → ‖x₀ - xStar‖ ≤ ‖x₀ - y‖ := fun y hy ↦
    hnorm ▸ ciInf_le ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨y, hy⟩ : Xstar)
  refine ⟨xStar, ⟨hxStar, hx_min⟩, fun y ⟨hyS, hy_min⟩ ↦ ?_⟩
  by_contra hne_xy
  have hmid : (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y ∈ Xstar :=
    hX_conv hxStar hyS (by positivity) (by positivity) (by norm_num)
  have hneq : ‖x₀ - xStar‖ = ‖x₀ - y‖ := le_antisymm (hx_min y hyS) (hy_min xStar hxStar)
  have hpara := parallelogram_law_with_norm ℝ (x₀ - xStar) (x₀ - y)
  have hadd : (x₀ - xStar) + (x₀ - y) =
      (2 : ℝ) • (x₀ - ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y)) := by module
  rw [hadd, show (x₀ - xStar) - (x₀ - y) = y - xStar by abel, ← hneq, norm_smul,
    Real.norm_of_nonneg (by norm_num)] at hpara
  have hmid_le := hx_min _ hmid
  have hpos : 0 < ‖y - xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne_xy))
  have hsq : (2 * ‖x₀ - xStar‖) ^ 2 ≤
      (2 * ‖x₀ - ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y)‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith

end HilbertMinimizers

/-! ### 3. Non-vacuity and sharpness witnesses -/

/-- The squared-norm potential `x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)` is closed, proper, and
`1`-strongly convex on any real inner product space `H`. -/
theorem isClosedProperStrongConvex_half_norm_sq :
    IsClosedProperStrongConvex 1 (fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) := by
  have heq : (fun x : H ↦ (1 : ℝ) / 2 * ‖x - 0‖ ^ 2) = fun x : H ↦ ‖x‖ ^ 2 / 2 := by
    ext x; rw [sub_zero]; ring
  exact IsClosedProperStrongConvex.of_strongConvexOn_continuous zero_le_one
    (heq ▸ strongConvexOn_quad_centered 1 (0 : H)) (by fun_prop)

/-- On any nontrivial real inner product space, a finite constant functional satisfies
`IsClosedProperConvex` (hence `IsClosedProperStrongConvex 0`) yet fails
`IsClosedProperStrongConvex μ` for every `0 < μ`. -/
theorem not_isClosedProperStrongConvex_const_of_pos [Nontrivial H] (c : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsClosedProperConvex (fun _ : H ↦ (c : EReal)) ∧
      ¬ IsClosedProperStrongConvex μ (fun _ : H ↦ (c : EReal)) := by
  refine ⟨isClosedProperConvex_coe (convexOn_const c convex_univ)
    continuous_const, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hsc := h.strongConvexOn.2
  have hineq := @hsc v (by simp) 0 (by simp) (1 / 2) (1 / 2)
    (by positivity) (by positivity) (by norm_num)
  simp only [EReal.toReal_coe, smul_eq_mul, sub_zero] at hineq
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  nlinarith

end ExtendedConvex

end Optimization

end
