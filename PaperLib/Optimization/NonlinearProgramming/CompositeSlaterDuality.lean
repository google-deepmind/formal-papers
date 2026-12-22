/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AugmentedLagrangian.LinearAugmentedLagrangian
public import PaperLib.Optimization.FirstOrder.StrongConvexComposite
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Linearly Constrained Composite Optimization and Slater Strong Duality

Reusable duality, attainment, and augmented Lagrangian smoothness theory for linearly constrained
composite convex programs
`min { f(x) + h(x) | x ∈ dom h, A x = b }`
on real inner product spaces, building on `Optimization.linearLagrangian`,
`Optimization.linearAugLagrangian`, `Optimization.ProxMoreau.IsClosedProperConvex`,
`TauCeti.compositeObj`, and `intrinsicInterior`, proved under standard Lean axioms:

1. **Primal value, Lagrangian dual objective, and Slater's condition**:
   `Optimization.HasLinearCompositeSlater`, `Optimization.linearCompositePrimalVal`,
   `Optimization.linearCompositeDualObj`, and weak duality on feasible points.
2. **Smooth part of the linear augmented Lagrangian**: convexity on `Set.univ` and
   `(L_f + ρ * ‖A‖ ^ 2)`-Lipschitz gradient regularity on real Hilbert spaces.
3. **Compact-domain attainment and dual properties**: Weierstrass attainment of
   `TauCeti.compositeObj f h` on closed subsets when `dom h` is bounded, pointwise attainment and
   lower boundedness of the dual objective, convexity and continuity of the negated dual objective,
   and primal attainment under Slater's condition.
4. **Slater strong duality and minimum-distance dual maximizers**: zero duality gap and dual
   attainment via geometric Hahn–Banach separation and Banach's open mapping theorem on the
   projected affine direction of `dom h`, together with existence and uniqueness of the closest
   dual maximizer to any reference multiplier `lam₀`.
5. **Non-vacuity witness**: closed unit-ball indicator composite program with identity constraint
   map satisfying closed proper convexity, bounded effective domain, Slater's condition, and zero
   primal and dual optimal values.

## Main declarations

- **Slater's condition, primal value, and dual objective**:
  `Optimization.HasLinearCompositeSlater`, `Optimization.hasLinearCompositeSlater_def`,
  `Optimization.hasLinearCompositeSlater_iff`, `Optimization.linearCompositePrimalVal`,
  `Optimization.linearCompositePrimalVal_def`, `Optimization.linearCompositeDualObj`,
  `Optimization.linearCompositeDualObj_def`,
  `Optimization.linearCompositeDualObj_le_compositeObj_of_feasible`.
- **Linear augmented Lagrangian convexity and smoothness**:
  `Optimization.convexOn_linearAugLagrangian_univ`,
  `Optimization.hasLipschitzGrad_linearAugLagrangian`.
- **Attainment, strong duality, and closest dual maximizer**:
  `Optimization.exists_isMinOn_compositeObj_of_isBounded`,
  `Optimization.exists_isMinOn_linearCompositeDualObj`,
  `Optimization.linearCompositeDualObj_le_linearLagrangian`,
  `Optimization.convexOn_neg_linearCompositeDualObj`,
  `Optimization.exists_isMinOn_linearCompositePrimalVal`,
  `Optimization.exists_linearCompositeDualMax_of_slater`,
  `Optimization.continuous_neg_linearCompositeDualObj`,
  `Optimization.existsUnique_closest_linearCompositeDualMax`.
- **Non-vacuity witness**:
  `Optimization.hasLinearCompositeSlater_zero_id`.

## References

* Matthew X. Burns, Jiaming Liang, *Improved Analysis of Restarted Accelerated Gradient and
  Augmented Lagrangian Methods via Inexact Proximal Point Frameworks*, arXiv:2602.17878 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped ENNReal NNReal RealInnerProductSpace

namespace Optimization

open ProxMoreau

/-! ### 1. Slater's condition, primal value, dual objective, and augmented Lagrangian smoothness -/

section CoreConstrained

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Slater's condition for linearly constrained composite optimization: the relative interior
`intrinsicInterior ℝ {x | h x ≠ ⊤}` intersects the affine feasible set `{x | A x = b}`. -/
def HasLinearCompositeSlater (h : E → EReal) (A : E →L[ℝ] F) (b : F) : Prop :=
  (intrinsicInterior ℝ {x : E | h x ≠ ⊤} ∩ {x : E | A x = b}).Nonempty

/-- Definitional unfolding of `Optimization.HasLinearCompositeSlater`. -/
theorem hasLinearCompositeSlater_def (h : E → EReal) (A : E →L[ℝ] F) (b : F) :
    HasLinearCompositeSlater h A b =
      (intrinsicInterior ℝ {x : E | h x ≠ ⊤} ∩ {x : E | A x = b}).Nonempty := by
  rfl

@[simp, grind =]
theorem hasLinearCompositeSlater_iff {h : E → EReal} {A : E →L[ℝ] F} {b : F} :
    HasLinearCompositeSlater h A b ↔
      (intrinsicInterior ℝ {x : E | h x ≠ ⊤} ∩ {x : E | A x = b}).Nonempty := by
  rfl

/-- Primal optimal value `inf {f(x) + h(x) | x ∈ dom h, A x = b}` of a linearly constrained
composite optimization problem. -/
def linearCompositePrimalVal (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F) : ℝ :=
  sInf {r : ℝ | ∃ x : E, h x ≠ ⊤ ∧ A x = b ∧ TauCeti.compositeObj f h x = r}

/-- Definitional unfolding of `Optimization.linearCompositePrimalVal`. -/
theorem linearCompositePrimalVal_def (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F) :
    linearCompositePrimalVal f h A b =
      sInf {r : ℝ | ∃ x : E, h x ≠ ⊤ ∧ A x = b ∧ TauCeti.compositeObj f h x = r} := by
  rfl

/-- Lagrangian dual objective `d(lam) = inf_{x ∈ dom h} (f(x) + h(x) + ⟪lam, A x - b⟫)` of a
linearly constrained composite optimization problem. -/
def linearCompositeDualObj (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F) (lam : F) : ℝ :=
  sInf {r : ℝ | ∃ x : E, h x ≠ ⊤ ∧
    linearLagrangian (TauCeti.compositeObj f h) A b x lam = r}

/-- Definitional unfolding of `Optimization.linearCompositeDualObj`. -/
theorem linearCompositeDualObj_def (f : E → ℝ) (h : E → EReal) (A : E →L[ℝ] F) (b : F)
    (lam : F) :
    linearCompositeDualObj f h A b lam = sInf {r : ℝ | ∃ x : E, h x ≠ ⊤ ∧
      linearLagrangian (TauCeti.compositeObj f h) A b x lam = r} := by
  rfl

/-- Weak duality: for any feasible point `x ∈ dom h` (`A x = b`) and multiplier `lam`,
`linearCompositeDualObj f h A b lam ≤ compositeObj f h x` whenever the Lagrangian values on
`dom h` are bounded below. -/
theorem linearCompositeDualObj_le_compositeObj_of_feasible {f : E → ℝ} {h : E → EReal}
    {A : E →L[ℝ] F} {b : F} {lam : F}
    (hbdd : BddBelow {r : ℝ | ∃ z : E, h z ≠ ⊤ ∧
      linearLagrangian (TauCeti.compositeObj f h) A b z lam = r})
    {x : E} (hx_dom : h x ≠ ⊤) (hx_feas : A x = b) :
    linearCompositeDualObj f h A b lam ≤ TauCeti.compositeObj f h x := by
  rw [linearCompositeDualObj_def]
  exact csInf_le hbdd ⟨x, hx_dom, linearLagrangian_of_feasible hx_feas lam⟩

/-- Convexity of the smooth part `x ↦ linearAugLagrangian f A b ρ x lam` of the augmented
Lagrangian on `Set.univ` when `f` is convex on `Set.univ` and `0 ≤ ρ`. -/
theorem convexOn_linearAugLagrangian_univ {f : E → ℝ} {A : E →L[ℝ] F} {b : F} {ρ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hρ : 0 ≤ ρ) (lam : F) :
    ConvexOn ℝ univ (fun x : E ↦ linearAugLagrangian f A b ρ x lam) := by
  have hsc := strongConvexOn_linearAugLagrangian_add_tikhonov A b hf_conv hρ lam 0
  simp only [zero_div, zero_mul, add_zero] at hsc
  exact strongConvexOn_zero.1 hsc

end CoreConstrained

section HilbertAugLagSmooth

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `(L_f + ρ * ‖A‖ ^ 2)`-Lipschitz gradient regularity of `x ↦ linearAugLagrangian f A b ρ x lam`
when `f` has `L_f`-Lipschitz gradient `grad_f` and `0 ≤ ρ`. -/
theorem hasLipschitzGrad_linearAugLagrangian {L_f ρ : ℝ} {f : E → ℝ} {grad_f : E → E}
    {A : E →L[ℝ] F} {b : F} (hf_lip : TauCeti.HasLipschitzGrad L_f f grad_f) (hρ : 0 ≤ ρ)
    (lam : F) :
    TauCeti.HasLipschitzGrad (L_f + ρ * ‖A‖ ^ 2)
      (fun x : E ↦ linearAugLagrangian f A b ρ x lam)
      (fun x : E ↦ grad_f x + A.adjoint lam + ρ • A.adjoint (A x - b)) := by
  refine ⟨add_nonneg hf_lip.nonneg (mul_nonneg hρ (sq_nonneg ‖A‖)), fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_linearAugLagrangian
        (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hf_lip.hasFDerivAt x)) lam)
  · rw [show (grad_f x + A.adjoint lam + ρ • A.adjoint (A x - b)) -
        (grad_f y + A.adjoint lam + ρ • A.adjoint (A y - b)) =
        (grad_f x - grad_f y) + ρ • A.adjoint (A (x - y)) by simp only [map_sub, smul_sub]; abel]
    have hadj : ‖A.adjoint (A (x - y))‖ ≤ ‖A‖ ^ 2 * ‖x - y‖ := by
      calc ‖A.adjoint (A (x - y))‖
          ≤ ‖(A.adjoint : F →L[ℝ] E)‖ * ‖A (x - y)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖A‖ * ‖A (x - y)‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ ‖A‖ * (‖A‖ * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm A _) (norm_nonneg A)
        _ = ‖A‖ ^ 2 * ‖x - y‖ := by ring
    calc ‖(grad_f x - grad_f y) + ρ • A.adjoint (A (x - y))‖
        ≤ ‖grad_f x - grad_f y‖ + ‖ρ • A.adjoint (A (x - y))‖ := norm_add_le _ _
      _ ≤ L_f * ‖x - y‖ + ρ * (‖A‖ ^ 2 * ‖x - y‖) := by
          rw [norm_smul, Real.norm_of_nonneg hρ]
          exact add_le_add (hf_lip.lipschitz x y) (mul_le_mul_of_nonneg_left hadj hρ)
      _ = (L_f + ρ * ‖A‖ ^ 2) * ‖x - y‖ := by ring

end HilbertAugLagSmooth

/-! ### 2. Compact-domain attainment, dual regularity, and Slater strong duality -/

section LscHelper

private lemma lsc_erealCompositeObj {X : Type*} [TopologicalSpace X] {f : X → ℝ} {h : X → EReal}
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
    · simp only [c, hx_top, ↓reduceIte]
      exact ⟨by linarith, EReal.coe_lt_top _⟩
    · have hxb : (b : EReal) = h x := EReal.coe_toReal hx_top (hbot x)
      rw [TauCeti.erealCompositeObj_def, ← hxb, ← EReal.coe_add, gt_iff_lt,
        EReal.coe_lt_coe_iff] at hr
      simp only [c, hx_top, ↓reduceIte]
      refine ⟨by linarith, ?_⟩
      rw [← hxb, EReal.coe_lt_coe_iff]
      linarith
  filter_upwards [hf_cont.continuousAt.eventually (Ioi_mem_nhds hc_lt.1),
      hlsc x _ hc_lt.2] with y hyf hyh
  rcases eq_or_ne (h y) ⊤ with hyt | hyt
  · rw [TauCeti.erealCompositeObj_def, hyt, EReal.coe_add_top]
    exact EReal.coe_lt_top a
  · rw [TauCeti.erealCompositeObj_def,
      show (a : EReal) = (c : EReal) + ((a - c : ℝ) : EReal) by
        rw [← EReal.coe_add]; congr 1; ring]
    exact EReal.add_lt_add_of_lt_of_le (EReal.coe_lt_coe_iff.2 hyf) hyh.le
      (EReal.coe_ne_bot _) hyt

end LscHelper

section CompactAttainment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Compact-sublevel attainment for `TauCeti.compositeObj f h`: when `h` is closed, proper, and
convex, `f` is continuous, and `dom h` is bounded, every closed subset `S` intersecting `dom h`
admits a minimizer of `compositeObj f h` over `S ∩ dom h`. -/
theorem exists_isMinOn_compositeObj_of_isBounded {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤}) {S : Set E} (hS_closed : IsClosed S)
    (hS_ne : (S ∩ {x : E | h x ≠ ⊤}).Nonempty) :
    ∃ xStar ∈ S, h xStar ≠ ⊤ ∧ ∀ y ∈ S, h y ≠ ⊤ →
      TauCeti.compositeObj f h xStar ≤ TauCeti.compositeObj f h y := by
  obtain ⟨x₀, hx₀S, hx₀_dom⟩ := hS_ne
  let α : ℝ := TauCeti.compositeObj f h x₀
  let K : Set E := S ∩ (TauCeti.erealCompositeObj f h ⁻¹' Iic (α : EReal))
  have hx₀_le : TauCeti.erealCompositeObj f h x₀ ≤ (α : EReal) := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot x₀) hx₀_dom]
  have hK_ne : K.Nonempty := ⟨x₀, hx₀S, hx₀_le⟩
  have hK_sub_dom : K ⊆ {x : E | h x ≠ ⊤} := fun x hx htop ↦ by
    have hle : TauCeti.erealCompositeObj f h x ≤ (α : EReal) := hx.2
    rw [TauCeti.erealCompositeObj_eq_top_iff.2 htop, top_le_iff] at hle
    exact EReal.coe_ne_top α hle
  have hlsc : LowerSemicontinuous (TauCeti.erealCompositeObj f h) :=
    lsc_erealCompositeObj hf_cont hh.ne_bot hh.lowerSemicontinuous
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    (hS_closed.inter (hlsc.isClosed_preimage (α : EReal))) (hdom_bdd.subset hK_sub_dom)
  have hK_lsc_real : LowerSemicontinuousOn (TauCeti.compositeObj f h) K := by
    intro x hx r hr
    have hlt : (r : EReal) < TauCeti.erealCompositeObj f h x := by
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot x) (hK_sub_dom hx),
        EReal.coe_lt_coe_iff]
      exact hr
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hlsc x _ hlt] with y hy hyK
    rwa [gt_iff_lt, TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot y) (hK_sub_dom hyK),
      EReal.coe_lt_coe_iff] at hy
  obtain ⟨xStar, hxStarK, hmin⟩ := hK_lsc_real.exists_isMinOn hK_ne hK_compact
  refine ⟨xStar, hxStarK.1, hK_sub_dom hxStarK, fun y hyS hy_dom ↦ ?_⟩
  by_cases hyK : y ∈ K
  · exact isMinOn_iff.1 hmin y hyK
  · have hnot : ¬ (TauCeti.erealCompositeObj f h y ≤ (α : EReal)) := fun hle ↦ hyK ⟨hyS, hle⟩
    push Not at hnot
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot y) hy_dom,
      EReal.coe_lt_coe_iff] at hnot
    exact (isMinOn_iff.1 hmin x₀ ⟨hx₀S, hx₀_le⟩).trans hnot.le

end CompactAttainment

section DualProperties

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Pointwise attainment and boundedness below of `linearCompositeDualObj f h A b lam` for every
multiplier `lam : F` when `dom h` is bounded. -/
theorem exists_isMinOn_linearCompositeDualObj {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤}) (A : E →L[ℝ] F) (b : F) (lam : F) :
    (∃ u : E, h u ≠ ⊤ ∧
      linearLagrangian (TauCeti.compositeObj f h) A b u lam =
        linearCompositeDualObj f h A b lam) ∧
      BddBelow {r : ℝ | ∃ x : E, h x ≠ ⊤ ∧
        linearLagrangian (TauCeti.compositeObj f h) A b x lam = r} := by
  let fLam : E → ℝ := fun x ↦ f x + ⟪lam, A x - b⟫
  have hfLam_cont : Continuous fLam :=
    hf_cont.add (continuous_const.inner (A.continuous.sub continuous_const))
  obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
  obtain ⟨u, _, hu_dom, hu_min⟩ := exists_isMinOn_compositeObj_of_isBounded hh hfLam_cont hdom_bdd
    isClosed_univ ⟨x₀, mem_univ x₀, hx₀⟩
  have hlag_eq (z : E) : linearLagrangian (TauCeti.compositeObj f h) A b z lam =
      TauCeti.compositeObj fLam h z := by
    simp only [linearLagrangian_def, TauCeti.compositeObj_def, fLam]
    ring
  have hbdd : BddBelow {r : ℝ | ∃ x : E, h x ≠ ⊤ ∧
      linearLagrangian (TauCeti.compositeObj f h) A b x lam = r} := by
    refine ⟨TauCeti.compositeObj fLam h u, ?_⟩
    rintro r ⟨x, hx_dom, rfl⟩
    exact hlag_eq x ▸ hu_min x (mem_univ x) hx_dom
  have heq : linearLagrangian (TauCeti.compositeObj f h) A b u lam =
      linearCompositeDualObj f h A b lam := by
    refine le_antisymm ?_ (csInf_le hbdd ⟨u, hu_dom, rfl⟩)
    refine le_csInf ⟨_, ⟨u, hu_dom, rfl⟩⟩ ?_
    rintro r ⟨x, hx_dom, rfl⟩
    rw [hlag_eq u, hlag_eq x]
    exact hu_min x (mem_univ x) hx_dom
  exact ⟨⟨u, hu_dom, heq⟩, hbdd⟩

/-- For every `x ∈ dom h`, `linearCompositeDualObj f h A b lam` bounds the composite Lagrangian
`linearLagrangian (compositeObj f h) A b x lam` from below when `dom h` is bounded. -/
theorem linearCompositeDualObj_le_linearLagrangian {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤}) (A : E →L[ℝ] F) (b : F)
    (lam : F) {x : E} (hx_dom : h x ≠ ⊤) :
    linearCompositeDualObj f h A b lam ≤
      linearLagrangian (TauCeti.compositeObj f h) A b x lam :=
  csInf_le (exists_isMinOn_linearCompositeDualObj hh hf_cont hdom_bdd A b lam).2 ⟨x, hx_dom, rfl⟩

/-- Convexity of the negated dual objective `lam ↦ -linearCompositeDualObj f h A b lam` on
`Set.univ`. -/
theorem convexOn_neg_linearCompositeDualObj {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤}) (A : E →L[ℝ] F) (b : F) :
    ConvexOn ℝ univ (fun lam : F ↦ -linearCompositeDualObj f h A b lam) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a c ha hc hac ↦ ?_⟩
  simp only [smul_eq_mul]
  obtain ⟨⟨u, hu_dom, hu_eq⟩, _⟩ :=
    exists_isMinOn_linearCompositeDualObj hh hf_cont hdom_bdd A b (a • lam₁ + c • lam₂)
  have h1 := linearCompositeDualObj_le_linearLagrangian hh hf_cont hdom_bdd A b lam₁ hu_dom
  have h2 := linearCompositeDualObj_le_linearLagrangian hh hf_cont hdom_bdd A b lam₂ hu_dom
  rw [← hu_eq, linearLagrangian_def, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [linearLagrangian_def] at h1 h2
  have hsplit : TauCeti.compositeObj f h u =
      a * TauCeti.compositeObj f h u + c * TauCeti.compositeObj f h u := by
    rw [← add_mul, hac, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hc]

/-- Attainment of `linearCompositePrimalVal` under Slater's condition and boundedness of `dom h`. -/
theorem exists_isMinOn_linearCompositePrimalVal {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤}) {A : E →L[ℝ] F} {b : F}
    (hsl : HasLinearCompositeSlater h A b) :
    ∃ xStar : E, h xStar ≠ ⊤ ∧ A xStar = b ∧
      TauCeti.compositeObj f h xStar = linearCompositePrimalVal f h A b ∧
      ∀ y : E, h y ≠ ⊤ → A y = b →
        TauCeti.compositeObj f h xStar ≤ TauCeti.compositeObj f h y := by
  obtain ⟨x₀, hx₀_ri, hx₀_feas⟩ := hsl
  obtain ⟨xStar, hxStar_feas, hxStar_dom, hxStar_min⟩ :=
    exists_isMinOn_compositeObj_of_isBounded hh hf_cont hdom_bdd
      (isClosed_eq A.continuous continuous_const)
      ⟨x₀, hx₀_feas, intrinsicInterior_subset hx₀_ri⟩
  have hbdd : BddBelow {r : ℝ | ∃ x : E, h x ≠ ⊤ ∧ A x = b ∧ TauCeti.compositeObj f h x = r} := by
    refine ⟨TauCeti.compositeObj f h xStar, ?_⟩
    rintro r ⟨y, hy_dom, hy_feas, rfl⟩
    exact hxStar_min y hy_feas hy_dom
  have heq : TauCeti.compositeObj f h xStar = linearCompositePrimalVal f h A b := by
    refine le_antisymm (le_csInf ⟨_, ⟨xStar, hxStar_dom, hxStar_feas, rfl⟩⟩ ?_)
      (csInf_le hbdd ⟨xStar, hxStar_dom, hxStar_feas, rfl⟩)
    rintro r ⟨y, hy_dom, hy_feas, rfl⟩
    exact hxStar_min y hy_feas hy_dom
  exact ⟨xStar, hxStar_dom, hxStar_feas, heq, fun y hy_dom hy_feas ↦ hxStar_min y hy_feas hy_dom⟩

/-- Slater strong duality and dual attainment for linearly constrained composite convex programs:
under `IsClosedProperConvex h`, convex continuous `f`, bounded `dom h`, and
`HasLinearCompositeSlater h A b`, there exists a multiplier `lamStar : F` attaining
`linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b`, and weak duality
`linearCompositeDualObj f h A b lam ≤ linearCompositePrimalVal f h A b` holds for all `lam : F`. -/
theorem exists_linearCompositeDualMax_of_slater {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤}) {A : E →L[ℝ] F} {b : F}
    (hsl : HasLinearCompositeSlater h A b) :
    (∃ lamStar : F, linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b) ∧
      ∀ lam : F, linearCompositeDualObj f h A b lam ≤ linearCompositePrimalVal f h A b := by
  obtain ⟨xPrimal, hxP_dom, hxP_feas, hxP_eq, hxP_min⟩ :=
    exists_isMinOn_linearCompositePrimalVal hh hf_cont hdom_bdd hsl
  have hweak : ∀ lam : F,
      linearCompositeDualObj f h A b lam ≤ linearCompositePrimalVal f h A b := fun lam ↦ by
    rw [← hxP_eq]
    exact linearCompositeDualObj_le_compositeObj_of_feasible
      (exists_isMinOn_linearCompositeDualObj hh hf_cont hdom_bdd A b lam).2 hxP_dom hxP_feas
  refine ⟨?_, hweak⟩
  obtain ⟨x₀, hx₀_ri, hx₀_feas⟩ := hsl
  have hx₀_eq : A x₀ = b := hx₀_feas
  have hx₀_dom : h x₀ ≠ ⊤ := intrinsicInterior_subset hx₀_ri
  let V : Submodule ℝ E := vectorSpan ℝ {x : E | h x ≠ ⊤}
  let Y : Submodule ℝ F := Submodule.map A.toLinearMap V
  let phiHat : ℝ := linearCompositePrimalVal f h A b
  let C : Set (Y × ℝ) :=
    {q : Y × ℝ | ∃ x : E, h x ≠ ⊤ ∧ (q.1 : F) = A x - b ∧ TauCeti.compositeObj f h x ≤ q.2}
  have hmemY (x : E) (hx : h x ≠ ⊤) : A x - b ∈ Y :=
    ⟨x - x₀, vsub_mem_vectorSpan ℝ hx hx₀_dom, by simp [map_sub, hx₀_eq]⟩
  have hC_conv : Convex ℝ C := by
    rintro ⟨u₁, r₁⟩ ⟨x₁, hx₁, hu₁, hr₁⟩ ⟨u₂, r₂⟩ ⟨x₂, hx₂, hu₂, hr₂⟩ a c ha hc hac
    refine ⟨a • x₁ + c • x₂, hh.convex_dom hx₁ hx₂ ha hc hac, ?_, ?_⟩
    · change a • (u₁ : F) + c • (u₂ : F) = A (a • x₁ + c • x₂) - b
      rw [hu₁, hu₂, map_add, map_smul, map_smul, smul_sub, smul_sub]
      conv_rhs => rw [show b = (a + c) • b by rw [hac, one_smul], add_smul]
      abel
    · have hconv_φ := (TauCeti.convexOn_compositeObj hf_conv hh.convex_epigraph hh.ne_bot).2
        hx₁ hx₂ ha hc hac
      simp only [smul_eq_mul] at hconv_φ
      exact hconv_φ.trans (add_le_add (mul_le_mul_of_nonneg_left hr₁ ha)
        (mul_le_mul_of_nonneg_left hr₂ hc))
  have hlsc_comp : LowerSemicontinuous (TauCeti.erealCompositeObj f h) :=
    lsc_erealCompositeObj hf_cont hh.ne_bot hh.lowerSemicontinuous
  have hC_closed : IsClosed C := by
    rw [← isSeqClosed_iff_isClosed]
    intro s q hs hlim
    have hr_tend := continuous_snd.continuousAt.tendsto.comp hlim
    have hbd_ev : ∀ᶠ k in atTop, (s k).2 ≤ q.2 + 1 :=
      (hr_tend.eventually (Iio_mem_nhds (lt_add_one q.2))).mono fun _ hk ↦ hk.le
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hbd_ev
    let Kset : Set E := TauCeti.erealCompositeObj f h ⁻¹' Iic ((q.2 + 1 : ℝ) : EReal)
    have hK_sub_dom : Kset ⊆ {x : E | h x ≠ ⊤} := fun x hx htop ↦ by
      have hle : TauCeti.erealCompositeObj f h x ≤ ((q.2 + 1 : ℝ) : EReal) := hx
      rw [TauCeti.erealCompositeObj_eq_top_iff.2 htop, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    have hK_compact : IsCompact Kset := Metric.isCompact_of_isClosed_isBounded
      (hlsc_comp.isClosed_preimage ((q.2 + 1 : ℝ) : EReal)) (hdom_bdd.subset hK_sub_dom)
    choose xseq hxseq using fun k : ℕ ↦ hs (k + K₀)
    have hx_memK (k : ℕ) : xseq k ∈ Kset := by
      change TauCeti.erealCompositeObj f h (xseq k) ≤ ((q.2 + 1 : ℝ) : EReal)
      rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot _) (hxseq k).1,
        EReal.coe_le_coe_iff]
      exact (hxseq k).2.2.trans (hK₀ (k + K₀) (Nat.le_add_left K₀ k))
    obtain ⟨xLim, hxLim_mem, φ_sub, hφ_strict, hxLim_tend⟩ := hK_compact.tendsto_subseq hx_memK
    have hxLim_dom : h xLim ≠ ⊤ := hK_sub_dom hxLim_mem
    have hshift : Tendsto (fun k : ℕ ↦ φ_sub k + K₀) atTop atTop :=
      tendsto_atTop.2 fun N ↦ eventually_atTop.2 ⟨N, fun k hk ↦
        (hk.trans (hφ_strict.id_le k)).trans (Nat.le_add_right _ K₀)⟩
    have hlim_sub : Tendsto (fun k ↦ s (φ_sub k + K₀)) atTop (𝓝 q) := hlim.comp hshift
    have hu_eq : (q.1 : F) = A xLim - b := by
      have h1 : Tendsto (fun k ↦ ((s (φ_sub k + K₀)).1 : F)) atTop (𝓝 (q.1 : F)) :=
        (continuous_subtypeVal.comp continuous_fst).continuousAt.tendsto.comp hlim_sub
      have h2 : Tendsto (fun k ↦ A (xseq (φ_sub k)) - b) atTop (𝓝 (A xLim - b)) :=
        (A.continuous.sub continuous_const).continuousAt.tendsto.comp hxLim_tend
      rw [show (fun k ↦ ((s (φ_sub k + K₀)).1 : F)) = fun k ↦ A (xseq (φ_sub k)) - b from
        funext fun k ↦ (hxseq (φ_sub k)).2.1] at h1
      exact tendsto_nhds_unique h1 h2
    have hr_le : TauCeti.compositeObj f h xLim ≤ q.2 := by
      by_contra! hlt
      let m := (q.2 + TauCeti.compositeObj f h xLim) / 2
      have hm_lt : (m : EReal) < TauCeti.erealCompositeObj f h xLim := by
        rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot xLim) hxLim_dom,
          EReal.coe_lt_coe_iff]
        dsimp only [m]
        linarith
      have hev1 := hxLim_tend.eventually (hlsc_comp xLim _ hm_lt)
      have hev2 := (continuous_snd.continuousAt.tendsto.comp hlim_sub).eventually
        (Iio_mem_nhds (by dsimp only [m]; linarith : q.2 < m))
      obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
      dsimp only [Function.comp_def] at hk1 hk2
      rw [gt_iff_lt,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hh.ne_bot _) (hxseq (φ_sub k)).1,
        EReal.coe_lt_coe_iff] at hk1
      linarith [(hxseq (φ_sub k)).2.2]
    exact ⟨xLim, hxLim_dom, hu_eq, hr_le⟩
  have hnot_mem (k : ℕ) : ((0 : Y), phiHat - (1 : ℝ) / ((k : ℝ) + 1)) ∉ C := by
    rintro ⟨x, hx_dom, hx_feas, hx_le⟩
    have hopt : phiHat ≤ TauCeti.compositeObj f h x := by
      dsimp only [phiHat]
      rw [← hxP_eq]
      exact hxP_min x hx_dom (sub_eq_zero.1 hx_feas.symm)
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  choose Ψ u_sep hΨ_pt hΨ_set using fun k ↦
    geometric_hahn_banach_point_closed hC_conv hC_closed (hnot_mem k)
  have hΨ_ne (k : ℕ) : Ψ k ≠ 0 := fun h0 ↦ by
    have h1 := hΨ_pt k
    have h2 := hΨ_set k ((0 : Y), TauCeti.compositeObj f h x₀)
      ⟨x₀, hx₀_dom, by simp [hx₀_eq], le_rfl⟩
    simp only [h0, zero_apply] at h1 h2
    linarith
  have hY_fin : FiniteDimensional ℝ Y := Module.Finite.map V A.toLinearMap
  let v_raw : ℕ → Y × ℝ := fun k ↦
    ((InnerProductSpace.toDual ℝ Y).symm (Ψ k ∘SL ContinuousLinearMap.inl ℝ Y ℝ), Ψ k ((0 : Y), 1))
  have hg_ne (k : ℕ) : v_raw k ≠ 0 := fun h0 ↦ hΨ_ne k <| ContinuousLinearMap.ext fun ⟨u, r⟩ ↦ by
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    simp only [v_raw, Prod.fst_zero, Prod.snd_zero, EmbeddingLike.map_eq_zero_iff] at h1 h2
    rw [show (u, r) = (u, 0) + r • ((0 : Y), (1 : ℝ)) by simp, map_add, map_smul, smul_eq_mul]
    have hu0 : Ψ k (u, 0) = (Ψ k ∘SL ContinuousLinearMap.inl ℝ Y ℝ) u := rfl
    rw [hu0, h1, h2]
    simp
  let g_seq' : ℕ → StrongDual ℝ (Y × ℝ) := fun k ↦ (‖v_raw k‖)⁻¹ • Ψ k
  let v_norm : ℕ → Y × ℝ := fun k ↦ (‖v_raw k‖)⁻¹ • v_raw k
  have hv_mem (k : ℕ) : v_norm k ∈ Metric.sphere (0 : Y × ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hg_ne k))]
  obtain ⟨vLim, hvLim_sph, φ_sub, hφ_sub_mono, hvLim_tend⟩ :=
    (isCompact_sphere (0 : Y × ℝ) 1).tendsto_subseq hv_mem
  have hvLim_norm : ‖vLim‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hvLim_sph
  let μ : StrongDual ℝ Y := InnerProductSpace.toDual ℝ Y vLim.1
  let α : ℝ := vLim.2
  let gLim : Y × ℝ → ℝ := fun q ↦ μ q.1 + α * q.2
  have hgLim_decomp (u : Y) (r : ℝ) : gLim (u, r) = μ u + α * r := rfl
  have hg_eval (k : ℕ) (q : Y × ℝ) :
      g_seq' k q = ⟪(v_norm k).1, q.1⟫ + (v_norm k).2 * q.2 := by
    have hq_eq : q = (q.1, 0) + q.2 • ((0 : Y), (1 : ℝ)) := by simp
    conv_lhs => rw [hq_eq, map_add, map_smul]
    simp only [g_seq', v_norm, v_raw, smul_apply, smul_eq_mul, Prod.smul_fst, Prod.smul_snd,
      real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    have hu0 : Ψ k (q.1, 0) = (Ψ k ∘SL ContinuousLinearMap.inl ℝ Y ℝ) q.1 := rfl
    rw [hu0]
    ring
  have hg_ineq (k : ℕ) {q : Y × ℝ} (hq : q ∈ C) :
      g_seq' k ((0 : Y), phiHat - (1 : ℝ) / ((k : ℝ) + 1)) < g_seq' k q := by
    simpa [g_seq', smul_apply, smul_eq_mul] using
      mul_lt_mul_of_pos_left ((hΨ_pt k).trans (hΨ_set k q hq))
        (inv_pos.2 (norm_pos_iff.2 (hg_ne k)))
  have hlim_ineq {q : Y × ℝ} (hq : q ∈ C) : gLim ((0 : Y), phiHat) ≤ gLim q := by
    have hv1 := continuous_fst.continuousAt.tendsto.comp hvLim_tend
    have hv2 := continuous_snd.continuousAt.tendsto.comp hvLim_tend
    have hinv := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hφ_sub_mono.tendsto_atTop
    have hL0 : Tendsto (fun k ↦ (v_norm (φ_sub k)).2 * (phiHat - 1 / ((φ_sub k : ℝ) + 1)))
        atTop (𝓝 (gLim ((0 : Y), phiHat))) := by
      simpa [gLim, μ, α] using hv2.mul (tendsto_const_nhds.sub hinv)
    have hR0 : Tendsto (fun k ↦ ⟪(v_norm (φ_sub k)).1, q.1⟫ + (v_norm (φ_sub k)).2 * q.2)
        atTop (𝓝 (gLim q)) := by
      simpa [gLim, μ, α] using (hv1.inner tendsto_const_nhds).add (hv2.mul tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto (hL0.congr fun k ↦ by rw [hg_eval]; simp)
      (hR0.congr fun k ↦ (hg_eval (φ_sub k) q).symm)
      (Filter.Eventually.of_forall fun k ↦ (hg_ineq (φ_sub k) hq).le)
  have hα_nn : 0 ≤ α := by
    by_contra! hneg
    let R : ℝ := max (TauCeti.compositeObj f h x₀) ((gLim ((0 : Y), phiHat) - 1) / α)
    have hR2 : gLim ((0 : Y), R) < gLim ((0 : Y), phiHat) := by
      rw [hgLim_decomp, map_zero, zero_add]
      have hmul := mul_le_mul_of_nonpos_left (le_max_right _ _ : _ ≤ R) hneg.le
      rw [mul_div_cancel₀ _ hneg.ne] at hmul
      linarith
    exact not_le_of_gt hR2 (hlim_ineq ⟨x₀, hx₀_dom, by simp [hx₀_eq], le_max_left _ _⟩)
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_nn fun hα0 ↦ ?_
    have hμ_zero : μ = 0 := by
      have hdir : (affineSpan ℝ {x : E | h x ≠ ⊤}).direction = V :=
        direction_affineSpan ℝ {x : E | h x ≠ ⊤}
      have hnhds := TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx₀_ri
      let A_V : (affineSpan ℝ {x : E | h x ≠ ⊤}).direction →ₗ[ℝ] Y :=
        { toFun := fun v ↦ ⟨A (v : E), ⟨(v : E), hdir ▸ v.property, rfl⟩⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add A _ _)
          map_smul' := fun c _ ↦ Subtype.ext (map_smul A c _) }
      have hA_surj : Function.Surjective A_V := fun ⟨_, v, hv, hAv⟩ ↦
        ⟨⟨v, hdir.symm ▸ hv⟩, Subtype.ext hAv⟩
      obtain ⟨U, hU_sub, hU_open, h0U⟩ := mem_nhds_iff.1 hnhds
      have hAU_nhds : A_V '' U ∈ 𝓝 (0 : Y) :=
        ((LinearMap.isOpenMap_of_finiteDimensional A_V hA_surj) U hU_open).mem_nhds
          ⟨0, h0U, Subtype.ext (map_zero A)⟩
      have hμ_ge : ∀ u ∈ A_V '' U, 0 ≤ μ u := by
        rintro u ⟨v, hvU, rfl⟩
        simpa [hgLim_decomp, ← hα0] using hlim_ineq
          (q := (A_V v, TauCeti.compositeObj f h (x₀ + (v : E))))
          ⟨x₀ + (v : E), hU_sub hvU, by simp [A_V, map_add, hx₀_eq], le_rfl⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hAU_nhds
      ext y
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
        let t : ℝ := r / (2 * ‖y‖)
        have ht : 0 < t := by positivity
        have hball (s : ℝ) (hs : |s| = t) : s • y ∈ A_V '' U := hr_sub (by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hs]
          dsimp only [t]
          rw [show r / (2 * ‖y‖) * ‖y‖ = r / 2 by field_simp]
          linarith)
        have hp := hμ_ge (t • y) (hball t (abs_of_pos ht))
        have hm := hμ_ge ((-t) • y) (hball (-t) (by rw [abs_neg, abs_of_pos ht]))
        rw [map_smul, smul_eq_mul] at hp hm
        simp only [zero_apply]
        nlinarith
    have hv0 : vLim = 0 := Prod.ext ((EmbeddingLike.map_eq_zero_iff (f :=
      InnerProductSpace.toDual ℝ Y)).1 hμ_zero) hα0.symm
    rw [hv0, norm_zero] at hvLim_norm
    norm_num at hvLim_norm
  let yStar : Y := (InnerProductSpace.toDual ℝ Y).symm μ
  let lamStar : F := α⁻¹ • (yStar : F)
  refine ⟨lamStar, le_antisymm (hweak lamStar) ?_⟩
  have hle_all : ∀ x : E, h x ≠ ⊤ →
      phiHat ≤ linearLagrangian (TauCeti.compositeObj f h) A b x lamStar := by
    intro x hx_dom
    let uY : Y := ⟨A x - b, hmemY x hx_dom⟩
    have hle := hlim_ineq (q := (uY, TauCeti.compositeObj f h x)) ⟨x, hx_dom, rfl, le_rfl⟩
    rw [hgLim_decomp, hgLim_decomp, map_zero, zero_add] at hle
    have hdiv := mul_le_mul_of_nonneg_left hle (inv_pos.2 hα_pos).le
    have hl_eq : ⟪lamStar, A x - b⟫ = α⁻¹ * μ uY := by
      calc ⟪lamStar, A x - b⟫ = α⁻¹ * ⟪(yStar : F), (uY : F)⟫ := by
            simp [lamStar, uY, real_inner_smul_left]
        _ = α⁻¹ * ⟪yStar, uY⟫ := rfl
        _ = α⁻¹ * μ uY := by simp [yStar]
    rw [linearLagrangian_def, hl_eq]
    have hα_ne : α ≠ 0 := hα_pos.ne'
    calc phiHat = α⁻¹ * (α * phiHat) := by field_simp
      _ ≤ α⁻¹ * (μ uY + α * TauCeti.compositeObj f h x) := hdiv
      _ = TauCeti.compositeObj f h x + α⁻¹ * μ uY := by field_simp; ring
  obtain ⟨⟨u, hu_dom, hu_eq⟩, _⟩ :=
    exists_isMinOn_linearCompositeDualObj hh hf_cont hdom_bdd A b lamStar
  exact hu_eq ▸ hle_all u hu_dom

end DualProperties

section DualClosestMax

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Continuity of the negated dual objective `lam ↦ -linearCompositeDualObj f h A b lam` on any
finite-dimensional real inner product space `F`. -/
theorem continuous_neg_linearCompositeDualObj {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤}) (A : E →L[ℝ] F) (b : F) :
    Continuous (fun lam : F ↦ -linearCompositeDualObj f h A b lam) := by
  rw [← continuousOn_univ]
  exact (convexOn_neg_linearCompositeDualObj hh hf_cont hdom_bdd A b).continuousOn isOpen_univ

/-- Existence and uniqueness of the closest dual maximizer `lamStar` to a reference multiplier
`lam₀ : F` under Slater's condition and boundedness of `dom h`. -/
theorem existsUnique_closest_linearCompositeDualMax {f : E → ℝ} {h : E → EReal}
    (hh : IsClosedProperConvex h) (hf_conv : ConvexOn ℝ univ f) (hf_cont : Continuous f)
    (hdom_bdd : Bornology.IsBounded {x : E | h x ≠ ⊤}) {A : E →L[ℝ] F} {b : F}
    (hsl : HasLinearCompositeSlater h A b) (lam₀ : F) :
    ∃! lamStar : F,
      linearCompositeDualObj f h A b lamStar = linearCompositePrimalVal f h A b ∧
      ∀ lam : F, linearCompositeDualObj f h A b lam = linearCompositePrimalVal f h A b →
        ‖lam₀ - lamStar‖ ≤ ‖lam₀ - lam‖ := by
  obtain ⟨⟨lam₁, hlam₁⟩, hweak⟩ :=
    exists_linearCompositeDualMax_of_slater hh hf_conv hf_cont hdom_bdd hsl
  let Φ : F → EReal := fun lam ↦ ((-linearCompositeDualObj f h A b lam : ℝ) : EReal)
  have hΦ : IsClosedProperConvex Φ := isClosedProperConvex_coe
    (convexOn_neg_linearCompositeDualObj hh hf_cont hdom_bdd A b)
    (continuous_neg_linearCompositeDualObj hh hf_cont hdom_bdd A b)
  have hiff (lam : F) :
      (∀ z : F, Φ lam ≤ Φ z) ↔
        linearCompositeDualObj f h A b lam = linearCompositePrimalVal f h A b := by
    simp only [Φ, EReal.coe_le_coe_iff]
    exact ⟨fun hle ↦ le_antisymm (hweak lam) (by linarith [hle lam₁]),
      fun heq z ↦ by linarith [hweak z]⟩
  simpa only [hiff] using existsUnique_closest_minimizer hΦ lam₀ ⟨lam₁, (hiff lam₁).2 hlam₁⟩

end DualClosestMax

/-! ### 3. Non-vacuity witness -/

section Witness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Non-vacuity witness on any real inner product space `E`: for the closed unit-ball indicator
`h(x) = if ‖x‖ ≤ 1 then 0 else ⊤` and the quadratic objective `f(x) = ‖x‖ ^ 2 / 2` under the
identity constraint `ContinuousLinearMap.id ℝ E x = 0`, `h` is closed, proper, and convex with
bounded effective domain, `HasLinearCompositeSlater` holds, and both primal and zero-multiplier
dual optimal values equal `0`. -/
theorem hasLinearCompositeSlater_zero_id :
    let h : E → EReal := fun x ↦ if ‖x‖ ≤ 1 then 0 else ⊤
    let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    IsClosedProperConvex h ∧
      Bornology.IsBounded {x : E | h x ≠ ⊤} ∧
      HasLinearCompositeSlater h A 0 ∧
      linearCompositePrimalVal f h A 0 = 0 ∧
      linearCompositeDualObj f h A 0 0 = 0 := by
  dsimp only
  let h : E → EReal := fun x ↦ if ‖x‖ ≤ 1 then 0 else ⊤
  let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  have hdom_iff (x : E) : h x ≠ ⊤ ↔ ‖x‖ ≤ 1 := by
    dsimp only [h]
    split_ifs with hx <;> simp [hx]
  have hdom_eq : {x : E | h x ≠ ⊤} = Metric.closedBall (0 : E) 1 := by
    ext x
    change h x ≠ ⊤ ↔ x ∈ Metric.closedBall (0 : E) 1
    rw [hdom_iff, Metric.mem_closedBall, dist_zero_right]
  have hh_prop : TauCeti.IsProper h :=
    TauCeti.isProper_iff.2 ⟨fun x ↦ by dsimp only [h]; split_ifs <;> simp, 0, by simp [h]⟩
  have hh_lsc : LowerSemicontinuous h := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · have htop : h ⁻¹' Iic ⊤ = univ := eq_univ_of_forall fun x ↦ (le_top : h x ≤ ⊤)
      exact htop ▸ isClosed_univ
    · by_cases hr0 : (0 : EReal) ≤ r
      · have heq : h ⁻¹' Iic r = Metric.closedBall (0 : E) 1 := by
          ext x
          simp only [mem_preimage, mem_Iic, Metric.mem_closedBall, dist_zero_right, h]
          split_ifs with hx <;> simp [hx, hr0, hr_top]
        exact heq ▸ Metric.isClosed_closedBall
      · push Not at hr0
        have heq : h ⁻¹' Iic r = ∅ := by
          ext x
          simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le, h]
          split_ifs
          · exact hr0
          · exact lt_top_iff_ne_top.2 hr_top
        exact heq ▸ isClosed_empty
  have hh_epi : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2} := by
    rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a c ha hc hac
    change h (a • x + c • y) ≤ ((a * r + c * s : ℝ) : EReal)
    change h x ≤ (r : EReal) at hxr
    change h y ≤ (s : EReal) at hys
    by_cases hx : ‖x‖ ≤ 1
    · by_cases hy : ‖y‖ ≤ 1
      · have hnorm : ‖a • x + c • y‖ ≤ 1 := (norm_add_le _ _).trans <| by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
          nlinarith
        simp only [h, hx, hy, hnorm, ↓reduceIte, EReal.coe_nonneg] at hxr hys ⊢
        nlinarith
      · simp only [h, hy, ↓reduceIte, top_le_iff] at hys
        exact absurd hys (EReal.coe_ne_top s)
    · simp only [h, hx, ↓reduceIte, top_le_iff] at hxr
      exact absurd hxr (EReal.coe_ne_top r)
  have hh : IsClosedProperConvex h :=
    isClosedProperConvex_iff.2 ⟨hh_prop, hh_epi, hh_lsc⟩
  have hbdd : Bornology.IsBounded {x : E | h x ≠ ⊤} :=
    hdom_eq ▸ Metric.isBounded_closedBall
  have hsl : HasLinearCompositeSlater h A 0 := by
    refine ⟨0, interior_subset_intrinsicInterior ?_, by simp [A]⟩
    rw [hdom_eq, mem_interior]
    exact ⟨Metric.ball (0 : E) 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
  have h0_dom : h 0 ≠ ⊤ := by simp [h]
  have hcomp0 : TauCeti.compositeObj f h 0 = 0 := by simp [TauCeti.compositeObj_def, f, h]
  have hprimal : linearCompositePrimalVal f h A 0 = 0 := by
    rw [linearCompositePrimalVal_def]
    have hset : {r : ℝ | ∃ x : E, h x ≠ ⊤ ∧ A x = 0 ∧ TauCeti.compositeObj f h x = r} = {0} := by
      ext r
      change (∃ x : E, h x ≠ ⊤ ∧ A x = 0 ∧ TauCeti.compositeObj f h x = r) ↔ r = 0
      simp only [A, ContinuousLinearMap.id_apply]
      exact ⟨fun ⟨x, _, hx0, hxr⟩ ↦ by rw [← hxr, hx0, hcomp0],
        fun hr ↦ ⟨0, h0_dom, rfl, hr ▸ hcomp0⟩⟩
    rw [hset, csInf_singleton]
  have hdual : linearCompositeDualObj f h A 0 0 = 0 := by
    rw [linearCompositeDualObj_def]
    have hnonneg : ∀ r ∈ {r : ℝ | ∃ x : E, h x ≠ ⊤ ∧
        linearLagrangian (TauCeti.compositeObj f h) A 0 x 0 = r}, 0 ≤ r := by
      rintro r ⟨x, hx_dom, rfl⟩
      have hx_le : ‖x‖ ≤ 1 := (hdom_iff x).1 hx_dom
      have hx0 : h x = 0 := by simp [h, hx_le]
      simp only [linearLagrangian_def, TauCeti.compositeObj_def, hx0, EReal.toReal_zero, add_zero,
        inner_zero_left, f]
      positivity
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, hnonneg⟩ ⟨0, h0_dom, by simp [linearLagrangian_def, hcomp0]⟩
    · exact le_csInf ⟨0, 0, h0_dom, by simp [linearLagrangian_def, hcomp0]⟩ hnonneg
  exact ⟨hh, hbdd, hsl, hprimal, hdual⟩

end Witness

end Optimization

end
