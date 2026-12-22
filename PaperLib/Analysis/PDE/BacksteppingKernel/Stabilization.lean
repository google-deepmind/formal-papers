module

public import Mathlib.Basic.Real.Basic
public import PaperLib.Analysis.PDE.BacksteppingKernel.Existence
public import PaperLib.Analysis.IntegralEquation.Volterra.Resolvent
public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Normalized Hyperbolic Backstepping Transform, Stabilization, and Witnesses

This module develops the closed-loop finite-time stabilization and uniqueness theory for the
normalized 1D first-order hyperbolic boundary-value problem
$$
  \partial_t w(\sigma, t)
    = \partial_\sigma w(\sigma, t) + G(\sigma)\,w(0, t)
      + \int_0^\sigma F(\sigma, y)\,w(y, t)\,\mathrm{d}y,
  \qquad
  w(1, t) = \int_0^1 k(1, y)\,w(y, t)\,\mathrm{d}y
$$
under mere continuous ($C^0$) coefficients $(G, F)$, together with explicit zero-feedback and
exponential kernel witnesses.

## Main declarations

* `BacksteppingKernel.IsNormalizedHyperbolicSol`, `BacksteppingKernel.backsteppingFeedbackBdry`,
  `BacksteppingKernel.backsteppingTransform`,
  `BacksteppingKernel.backsteppingTransform_eq_zero_of_one_le_add`,
  `BacksteppingKernel.backsteppingTransform_eq_init_of_add_le_one`,
  `BacksteppingKernel.finiteTimeStabilization_of_isNormalizedHyperbolicSol`,
  `BacksteppingKernel.isNormalizedHyperbolicSol_eqOn_of_eqOn`: normalized 1D hyperbolic PDE
  solutions with boundary feedback, characteristic transport of the backstepping target state under
  mere $C^0$ coefficients $(G, F)$, finite-time stabilization for $t \ge 1$ via second-kind Volterra
  uniqueness, and closed-loop uniqueness.
* `BacksteppingKernel.backsteppingCharKernel_zero_zero`,
  `BacksteppingKernel.backsteppingKernel_zero_zero`,
  `BacksteppingKernel.isNormalizedHyperbolicSol_zero_witness`,
  `BacksteppingKernel.finiteTimeStabilization_zero_witness`,
  `BacksteppingKernel.not_eq_zero_zero_witness_before_one`,
  `BacksteppingKernel.not_isNormalizedHyperbolicSol_feedback_failure`,
  `BacksteppingKernel.backsteppingKernel_exp_zero`: constant zero-feedback and explicit
  exponential kernel witnesses.

## References

* Mohamed Camil Belhadjoudja, *Backstepping Control of First-Order Hyperbolic Equations in
  Arbitrary Dimensions with Non-Trapping Characteristics*, arXiv:2605.25217 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace BacksteppingKernel

open Filter MeasureTheory Set Topology
open scoped Interval NNReal

private def clampUnit (x : ℝ) : ℝ :=
  max 0 (min 1 x)

private lemma continuous_clampUnit : Continuous clampUnit := by
  unfold clampUnit
  fun_prop

private lemma clampUnit_mem (x : ℝ) : clampUnit x ∈ Icc 0 1 := by
  simp only [clampUnit, mem_Icc, le_max_iff, max_le_iff]
  exact ⟨Or.inl le_rfl, zero_le_one, min_le_left _ _⟩

private lemma clampUnit_of_mem {x : ℝ} (hx : x ∈ Icc 0 1) : clampUnit x = x := by
  simp only [clampUnit, min_eq_right hx.2, max_eq_right hx.1]

private def retractCharSimplex (q : ℝ × ℝ) : ℝ × ℝ :=
  let a := max 0 q.1
  let b := max 0 q.2
  let s := max 1 (a + b)
  (a / s, b / s)

private lemma continuous_retractCharSimplex : Continuous retractCharSimplex := by
  unfold retractCharSimplex
  have hden : ∀ q : ℝ × ℝ, max 1 (max 0 q.1 + max 0 q.2) ≠ 0 := fun q ↦
    ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine Continuous.prodMk ?_ ?_ <;> exact Continuous.div (by fun_prop) (by fun_prop) hden

private lemma retractCharSimplex_mem (q : ℝ × ℝ) :
    retractCharSimplex q ∈ backsteppingCharSimplex := by
  simp only [retractCharSimplex, mem_backsteppingCharSimplex]
  have ha : 0 ≤ max 0 q.1 := le_max_left _ _
  have hb : 0 ≤ max 0 q.2 := le_max_left _ _
  have hs : 0 < max 1 (max 0 q.1 + max 0 q.2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨div_nonneg ha hs.le, div_nonneg hb hs.le, ?_⟩
  rw [← add_div]
  exact div_le_one_of_le₀ (le_max_right _ _) hs.le

private lemma retractCharSimplex_of_mem {q : ℝ × ℝ} (hq : q ∈ backsteppingCharSimplex) :
    retractCharSimplex q = q := by
  simp only [mem_backsteppingCharSimplex] at hq
  simp only [retractCharSimplex, max_eq_right hq.1, max_eq_right hq.2.1, max_eq_left hq.2.2,
    div_one]

private def retractTriangle (p : ℝ × ℝ) : ℝ × ℝ :=
  backsteppingCharToTriangle (retractCharSimplex (backsteppingTriangleToChar p))

private lemma continuous_retractTriangle : Continuous retractTriangle :=
  continuous_backsteppingCharToTriangle.comp
    (continuous_retractCharSimplex.comp continuous_backsteppingTriangleToChar)

private lemma retractTriangle_mem (p : ℝ × ℝ) : retractTriangle p ∈ backsteppingTriangle :=
  mapsTo_backsteppingCharToTriangle (retractCharSimplex_mem _)

private lemma retractTriangle_of_mem {p : ℝ × ℝ} (hp : p ∈ backsteppingTriangle) :
    retractTriangle p = p := by
  simp only [retractTriangle, retractCharSimplex_of_mem (mapsTo_backsteppingTriangleToChar hp),
    backsteppingCharToTriangle_backsteppingTriangleToChar]

private def extG (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  G (clampUnit x)

private def extF (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  Function.uncurry F (retractTriangle (x, y))

private def extU (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  u (retractCharSimplex q)

private lemma continuous_extG {G : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 1)) :
    Continuous (extG G) :=
  hG.comp_continuous continuous_clampUnit clampUnit_mem

private lemma continuous_extF {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle) :
    Continuous (Function.uncurry (extF F)) :=
  hF.comp_continuous continuous_retractTriangle retractTriangle_mem

private lemma continuous_extU {u : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u backsteppingCharSimplex) :
    Continuous (extU u) :=
  hu.comp_continuous continuous_retractCharSimplex retractCharSimplex_mem

/-! ### 1. Normalized Hyperbolic Solution, Stabilization, and Closed-Loop Uniqueness -/

section ForwardStabilization

/-- Normalized 1D first-order hyperbolic boundary-value problem solution predicate on
$[0, 1] \times [0, \infty)$:
$w \in C([0, 1] \times [0, \infty)) \cap C^1((0, 1) \times (0, \infty))$ satisfying
$\partial_t w(\sigma, t) = \partial_\sigma w(\sigma, t) + G(\sigma) w(0, t)
+ \int_0^\sigma F(\sigma, y) w(y, t)\,\mathrm{d}y$ on $(0, 1) \times (0, \infty)$,
right boundary trace $w(1, t) = b(t)$ on $[0, \infty)$, and initial datum
$w(\sigma, 0) = w_0(\sigma)$ on $[0, 1]$. -/
@[expose] def IsNormalizedHyperbolicSol (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (w₀ bdry : ℝ → ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry w) (Icc 0 1 ×ˢ Ici 0) ∧
    ContDiffOn ℝ 1 (Function.uncurry w) (Ioo 0 1 ×ˢ Ioi 0) ∧
    (∀ σ ∈ Ioo 0 1, ∀ t ∈ Ioi 0,
      deriv (fun τ ↦ w σ τ) t =
        deriv (fun y ↦ w y t) σ + G σ * w 0 t + ∫ y in (0 : ℝ)..σ, F σ y * w y t) ∧
    (∀ t ∈ Ici 0, w 1 t = bdry t) ∧
    (∀ σ ∈ Icc 0 1, w σ 0 = w₀ σ)

/-- Definitional equation for `IsNormalizedHyperbolicSol`. -/
theorem isNormalizedHyperbolicSol_def (G : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (w₀ bdry : ℝ → ℝ) (w : ℝ → ℝ → ℝ) :
    IsNormalizedHyperbolicSol G F w₀ bdry w =
      (ContinuousOn (Function.uncurry w) (Icc 0 1 ×ˢ Ici 0) ∧
        ContDiffOn ℝ 1 (Function.uncurry w) (Ioo 0 1 ×ˢ Ioi 0) ∧
        (∀ σ ∈ Ioo 0 1, ∀ t ∈ Ioi 0,
          deriv (fun τ ↦ w σ τ) t =
            deriv (fun y ↦ w y t) σ + G σ * w 0 t + ∫ y in (0 : ℝ)..σ, F σ y * w y t) ∧
        (∀ t ∈ Ici 0, w 1 t = bdry t) ∧
        (∀ σ ∈ Icc 0 1, w σ 0 = w₀ σ)) := rfl

/-- Equivalence characterization for `IsNormalizedHyperbolicSol`. -/
@[simp, grind =]
theorem isNormalizedHyperbolicSol_iff {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {w₀ bdry : ℝ → ℝ} {w : ℝ → ℝ → ℝ} :
    IsNormalizedHyperbolicSol G F w₀ bdry w ↔
      ContinuousOn (Function.uncurry w) (Icc 0 1 ×ˢ Ici 0) ∧
        ContDiffOn ℝ 1 (Function.uncurry w) (Ioo 0 1 ×ˢ Ioi 0) ∧
        (∀ σ ∈ Ioo 0 1, ∀ t ∈ Ioi 0,
          deriv (fun τ ↦ w σ τ) t =
            deriv (fun y ↦ w y t) σ + G σ * w 0 t + ∫ y in (0 : ℝ)..σ, F σ y * w y t) ∧
        (∀ t ∈ Ici 0, w 1 t = bdry t) ∧
        (∀ σ ∈ Icc 0 1, w σ 0 = w₀ σ) := Iff.rfl

/-- Backstepping boundary feedback functional
$\mathcal{B}_k(w)(t) = \int_0^1 k(1, y) w(y, t)\,\mathrm{d}y$. -/
@[expose] def backsteppingFeedbackBdry (k : ℝ × ℝ → ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, k (1, y) * w y t

/-- Definitional equation for `backsteppingFeedbackBdry`. -/
theorem backsteppingFeedbackBdry_def (k : ℝ × ℝ → ℝ) (w : ℝ → ℝ → ℝ) :
    backsteppingFeedbackBdry k w = fun t ↦ ∫ y in (0 : ℝ)..1, k (1, y) * w y t := rfl

/-- Evaluation formula for `backsteppingFeedbackBdry`. -/
@[simp, grind =]
theorem backsteppingFeedbackBdry_apply (k : ℝ × ℝ → ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) :
    backsteppingFeedbackBdry k w t = ∫ y in (0 : ℝ)..1, k (1, y) * w y t := rfl

/-- Forward Volterra backstepping transformation
$(\mathcal{T}_k w)(\sigma, t) = w(\sigma, t) - \int_0^\sigma k(\sigma, y) w(y, t)\,\mathrm{d}y$. -/
@[expose] def backsteppingTransform (k : ℝ × ℝ → ℝ) (w : ℝ → ℝ → ℝ) (σ t : ℝ) : ℝ :=
  w σ t - ∫ y in (0 : ℝ)..σ, k (σ, y) * w y t

/-- Definitional equation for `backsteppingTransform`. -/
theorem backsteppingTransform_def (k : ℝ × ℝ → ℝ) (w : ℝ → ℝ → ℝ) :
    backsteppingTransform k w = fun σ t ↦ w σ t - ∫ y in (0 : ℝ)..σ, k (σ, y) * w y t := rfl

/-- Evaluation formula for `backsteppingTransform`. -/
@[simp, grind =]
theorem backsteppingTransform_apply (k : ℝ × ℝ → ℝ) (w : ℝ → ℝ → ℝ) (σ t : ℝ) :
    backsteppingTransform k w σ t = w σ t - ∫ y in (0 : ℝ)..σ, k (σ, y) * w y t := rfl

private def extW (w : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Function.uncurry w (clampUnit p.1, max 0 p.2)

private lemma continuous_extW {w : ℝ → ℝ → ℝ}
    (hw : ContinuousOn (Function.uncurry w) (Icc 0 1 ×ˢ Ici 0)) :
    Continuous (extW w) :=
  hw.comp_continuous
    ((continuous_clampUnit.comp continuous_fst).prodMk (continuous_const.max continuous_snd))
    fun p ↦ ⟨clampUnit_mem p.1, le_max_left 0 p.2⟩

private lemma extW_eq {w : ℝ → ℝ → ℝ} {σ t : ℝ} (hσ : σ ∈ Icc 0 1) (ht : 0 ≤ t) :
    extW w (σ, t) = w σ t := by
  simp [extW, clampUnit_of_mem hσ, max_eq_right ht]

private lemma continuous_parametric_intervalIntegral_both {X : Type*} [TopologicalSpace X]
    {a b : X → ℝ} {Ψ : X → ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hΨ : Continuous Ψ.uncurry) :
    Continuous fun x ↦ ∫ ξ in a x..b x, Ψ x ξ := by
  have hA : Continuous fun x ↦ ∫ ξ in (0 : ℝ)..b x, Ψ x ξ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ hb
  have hB : Continuous fun x ↦ ∫ ξ in (0 : ℝ)..a x, Ψ x ξ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ ha
  have heq : (fun x ↦ ∫ ξ in a x..b x, Ψ x ξ) =
      fun x ↦ (∫ ξ in (0 : ℝ)..b x, Ψ x ξ) - ∫ ξ in (0 : ℝ)..a x, Ψ x ξ := by
    ext x
    have h1 : IntervalIntegrable (Ψ x) volume 0 (a x) :=
      (hΨ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (Ψ x) volume (a x) (b x) :=
      (hΨ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
  exact heq ▸ hA.sub hB

private lemma intervalIntegral_swap_of_integrableOn {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hi : IntegrableOn (Function.uncurry f) (uIoc a b ×ˢ uIoc c d) volume) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  have hint_prod : Integrable (Function.uncurry f)
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, MeasureTheory.integral_smul]
  rw [MeasureTheory.integral_integral_swap hint_prod, smul_comm]

private lemma intervalIntegral_rect_swap {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) {a b c d : ℝ} :
    (∫ x in a..b, ∫ y in c..d, g x y) = ∫ y in c..d, ∫ x in a..b, g x y := by
  have hi : IntegrableOn (Function.uncurry g) (uIoc a b ×ˢ uIoc c d) volume :=
    (hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  exact intervalIntegral_swap_of_integrableOn hi

private lemma intervalIntegral_tri_swap {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, ∫ y in a..x, g x y) = ∫ y in a..b, ∫ x in y..b, g x y := by
  classical
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  have hbase : IntegrableOn (Function.uncurry g) (uIoc a b ×ˢ uIoc a b) volume :=
    (hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  let H : ℝ → ℝ → ℝ := fun x y ↦ if y ≤ x then g x y else 0
  have hHeq : H.uncurry = S.indicator (Function.uncurry g) := by
    ext ⟨x, y⟩; simp [H, S, Set.indicator_apply]
  have hHint : IntegrableOn H.uncurry (uIoc a b ×ˢ uIoc a b) volume :=
    hHeq ▸ hbase.indicator hS
  have hswap := intervalIntegral_swap_of_integrableOn hHint
  have hL : (∫ x in a..b, ∫ y in a..b, H x y) = ∫ x in a..b, ∫ y in a..x, g x y := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [uIoc_of_le hab] at hx
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hx.1.le,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hx.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun y hy ↦ ?_)
    dsimp [H]
    by_cases hyx : y ≤ x
    · simp [hyx, hy.1]
    · simp [hyx]
  have hR : (∫ y in a..b, ∫ x in a..b, H x y) = ∫ y in a..b, ∫ x in y..b, g x y := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ ?_)
    rw [uIoc_of_le hab] at hy
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hy.2,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hy.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (show volume {x : ℝ | ¬ x ≠ y} = 0 by simp)] with x hne hx
    dsimp [H]
    by_cases hyx : y ≤ x
    · simp [hyx, lt_of_le_of_ne hyx (Ne.symm hne), hx.2]
    · simp [hyx, not_lt.mpr (le_of_not_ge hyx)]
  rw [← hL, ← hR, hswap]

private lemma hasDerivAt_char_extW {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {w₀ bdry : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} (hw : IsNormalizedHyperbolicSol G F w₀ bdry w)
    {α c s : ℝ} (hσα : s - α ∈ Ioo 0 1) (hcs : c - s ∈ Ioi 0) :
    HasDerivAt (fun τ ↦ extW w (τ - α, c - τ))
      (-extG G (s - α) * extW w (0, c - s) -
        ∫ z in (0 : ℝ)..(s - α), extF F (s - α) z * extW w (z, c - s)) s := by
  let U : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioi 0
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioi
  have hpt : (s - α, c - s) ∈ U := ⟨hσα, hcs⟩
  have hdiff_w : DifferentiableAt ℝ (Function.uncurry w) (s - α, c - s) :=
    (hw.2.1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hpt)
  let L := fderiv ℝ (Function.uncurry w) (s - α, c - s)
  have hL : HasFDerivAt (Function.uncurry w) L (s - α, c - s) := hdiff_w.hasFDerivAt
  have hγ : HasDerivAt (fun τ : ℝ ↦ (τ - α, c - τ)) (1, -1) s :=
    ((hasDerivAt_id' s).sub_const α).prodMk
      (((hasDerivAt_const s c).fun_sub (hasDerivAt_id' s)).congr_deriv (by ring))
  have hcomp_w : HasDerivAt (fun τ ↦ w (τ - α) (c - τ)) (L (1, -1)) s := by
    have hc := hL.comp s hγ.hasFDerivAt
    exact hc.hasDerivAt.congr_deriv (by simp)
  have hLx : L (1, 0) = deriv (fun y ↦ w y (c - s)) (s - α) := by
    have hc := hL.comp (s - α)
      ((hasDerivAt_id' (s - α)).prodMk (hasDerivAt_const (s - α) (c - s))).hasFDerivAt
    have h1 : HasDerivAt (fun y ↦ w y (c - s)) (L (1, 0)) (s - α) :=
      hc.hasDerivAt.congr_deriv (by simp)
    exact h1.deriv.symm
  have hLt : L (0, 1) = deriv (fun τ ↦ w (s - α) τ) (c - s) := by
    have hc := hL.comp (c - s)
      ((hasDerivAt_const (c - s) (s - α)).prodMk (hasDerivAt_id' (c - s))).hasFDerivAt
    have h2 : HasDerivAt (fun τ ↦ w (s - α) τ) (L (0, 1)) (c - s) :=
      hc.hasDerivAt.congr_deriv (by simp)
    exact h2.deriv.symm
  have hL_eq : L (1, -1) = -extG G (s - α) * extW w (0, c - s) -
      ∫ z in (0 : ℝ)..(s - α), extF F (s - α) z * extW w (z, c - s) := by
    have hlin : L (1, -1) = L (1, 0) - L (0, 1) := by
      rw [← L.map_sub]; congr 1; ext <;> simp
    rw [hlin, hLx, hLt, hw.2.2.1 (s - α) hσα (c - s) hcs]
    have hG_eq : extG G (s - α) = G (s - α) := by
      simp [extG, clampUnit_of_mem ⟨hσα.1.le, hσα.2.le⟩]
    have hw0_eq : extW w (0, c - s) = w 0 (c - s) :=
      extW_eq ⟨le_rfl, zero_le_one⟩ hcs.le
    have hF_eq : (∫ z in (0 : ℝ)..(s - α), extF F (s - α) z * extW w (z, c - s)) =
        ∫ z in (0 : ℝ)..(s - α), F (s - α) z * w z (c - s) := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le hσα.1.le] at hz
      have htri : (s - α, z) ∈ backsteppingTriangle := ⟨hz.1, hz.2, hσα.2.le⟩
      rw [extW_eq ⟨hz.1, hz.2.trans hσα.2.le⟩ hcs.le]
      simp [extF, retractTriangle_of_mem htri]
    rw [hG_eq, hw0_eq, hF_eq]; ring
  have hev : ∀ᶠ τ in 𝓝 s, extW w (τ - α, c - τ) = w (τ - α) (c - τ) := by
    have hcont_γ : Continuous fun τ : ℝ ↦ (τ - α, c - τ) :=
      (continuous_id.sub continuous_const).prodMk (continuous_const.sub continuous_id)
    filter_upwards [hcont_γ.continuousAt.preimage_mem_nhds (hU.mem_nhds hpt)] with τ hτ
    exact extW_eq ⟨hτ.1.1.le, hτ.1.2.le⟩ hτ.2.le
  rw [hL_eq] at hcomp_w
  exact hcomp_w.congr_of_eventuallyEq hev

private lemma d_orig_eq_d_simp {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    (w' : ℝ × ℝ → ℝ) (hw' : Continuous w')
    {c ε s : ℝ} (hε : 0 < ε) (hεs : ε < s) (hs1 : s ≤ 1) :
    let G' := extG G
    let F' := extF F
    let kT' := extU (backsteppingCharKernel G F)
    let Φ_s (α r : ℝ) : ℝ :=
      ((∫ ξ in (r - α)..r, kT' (r - ξ, ξ) * F' ξ (r - α)) - F' r (r - α)) * w' (r - α, c - r) +
        kT' (α, r - α) *
          (-G' (r - α) * w' (0, c - r) -
            ∫ z in (0 : ℝ)..(r - α), F' (r - α) z * w' (z, c - r))
    (-G' s * w' (0, c - s) - ∫ y in (0 : ℝ)..s, F' s y * w' (y, c - s)) -
      (kT' (s - ε, ε) * w' (ε, c - s) + ∫ α in (0 : ℝ)..(s - ε), Φ_s α s) =
    kT' (s, 0) * w' (0, c - s) - kT' (s - ε, ε) * w' (ε, c - s) -
      (∫ y in (0 : ℝ)..ε, F' s y * w' (y, c - s)) -
      w' (0, c - s) * (∫ η in (0 : ℝ)..ε, kT' (s - η, η) * G' η) +
      ∫ z in (0 : ℝ)..ε, (∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z) * w' (z, c - s) := by
  intro G' F' kT' Φ_s
  have hkT'_cont : Continuous kT' := continuous_extU (continuousOn_backsteppingCharKernel hG hF)
  have hF'_cont : Continuous (Function.uncurry F') := continuous_extF hF
  have hG'_cont : Continuous G' := continuous_extG hG
  have hsub_eq : (∫ α in (0 : ℝ)..(s - ε), Φ_s α s) =
      ∫ y in ε..s,
        (((∫ ξ in y..s, kT' (s - ξ, ξ) * F' ξ y) - F' s y) * w' (y, c - s) +
          kT' (s - y, y) *
            (-G' y * w' (0, c - s) - ∫ z in (0 : ℝ)..y, F' y z * w' (z, c - s))) := by
    let ψ : ℝ → ℝ := fun y ↦
      ((∫ ξ in y..s, kT' (s - ξ, ξ) * F' ξ y) - F' s y) * w' (y, c - s) +
        kT' (s - y, y) * (-G' y * w' (0, c - s) - ∫ z in (0 : ℝ)..y, F' y z * w' (z, c - s))
    have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := s - ε) ψ s
    have hsimp : s - (s - ε) = ε := by ring
    have hsimp0 : s - 0 = s := sub_zero s
    rw [hsimp, hsimp0] at hsub
    convert hsub using 2
    ext α; dsimp [Φ_s, ψ]; rw [sub_sub_cancel]
  rw [hsub_eq]
  let A (y : ℝ) : ℝ := (∫ ξ in y..s, kT' (s - ξ, ξ) * F' ξ y) * w' (y, c - s)
  let B (y : ℝ) : ℝ := F' s y * w' (y, c - s)
  let C (y : ℝ) : ℝ := kT' (s - y, y) * (-G' y * w' (0, c - s))
  let D (y : ℝ) : ℝ := kT' (s - y, y) * ∫ z in (0 : ℝ)..y, F' y z * w' (z, c - s)
  have hA_cont : Continuous A := by
    let Ψ : ℝ → ℝ → ℝ := fun y ξ ↦ kT' (s - ξ, ξ) * F' ξ y
    have hΨ : Continuous Ψ.uncurry :=
      (hkT'_cont.comp ((continuous_const.sub continuous_snd).prodMk continuous_snd)).mul
        (hF'_cont.comp (continuous_snd.prodMk continuous_fst))
    exact (continuous_parametric_intervalIntegral_both continuous_id continuous_const hΨ).mul
      (hw'.comp (continuous_id.prodMk continuous_const))
  have hB_cont : Continuous B :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).mul
      (hw'.comp (continuous_id.prodMk continuous_const))
  have hC_cont : Continuous C :=
    (hkT'_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_id)).mul
      ((hG'_cont.neg.mul continuous_const))
  have hD_cont : Continuous D := by
    let Ψ : ℝ → ℝ → ℝ := fun y z ↦ F' y z * w' (z, c - s)
    have hΨ : Continuous Ψ.uncurry :=
      hF'_cont.mul (hw'.comp (continuous_snd.prodMk continuous_const))
    exact (hkT'_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_id)).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ continuous_id)
  have hsplit_int : (∫ y in ε..s,
        (((∫ ξ in y..s, kT' (s - ξ, ξ) * F' ξ y) - F' s y) * w' (y, c - s) +
          kT' (s - y, y) *
            (-G' y * w' (0, c - s) - ∫ z in (0 : ℝ)..y, F' y z * w' (z, c - s)))) =
      (∫ y in ε..s, A y) - (∫ y in ε..s, B y) +
        ((∫ y in ε..s, C y) - ∫ y in ε..s, D y) := by
    have hi : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume ε s :=
      fun hf ↦ hf.intervalIntegrable ε s
    have hfun : (fun y ↦
          ((∫ ξ in y..s, kT' (s - ξ, ξ) * F' ξ y) - F' s y) * w' (y, c - s) +
            kT' (s - y, y) *
              (-G' y * w' (0, c - s) - ∫ z in (0 : ℝ)..y, F' y z * w' (z, c - s))) =
        fun y ↦ (A y - B y) + (C y - D y) := by
      ext y; dsimp [A, B, C, D]; ring
    rw [hfun, intervalIntegral.integral_add ((hi hA_cont).sub (hi hB_cont))
      ((hi hC_cont).sub (hi hD_cont)),
      intervalIntegral.integral_sub (hi hA_cont) (hi hB_cont),
      intervalIntegral.integral_sub (hi hC_cont) (hi hD_cont)]
  rw [hsplit_int]
  have hB_split : (∫ y in (0 : ℝ)..s, B y) - ∫ y in ε..s, B y = ∫ y in (0 : ℝ)..ε, B y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hB_cont.intervalIntegrable 0 ε) (hB_cont.intervalIntegrable ε s)]
    ring
  have hC_eq : (∫ y in ε..s, C y) = -w' (0, c - s) * ∫ η in ε..s, kT' (s - η, η) * G' η := by
    have hCf : C = fun y ↦ -w' (0, c - s) * (kT' (s - y, y) * G' y) := by
      ext y; dsimp [C]; ring
    rw [hCf, intervalIntegral.integral_const_mul]
  have hk_bdry : kT' (s, 0) = (∫ η in (0 : ℝ)..s, kT' (s - η, η) * G' η) - G' s := by
    have hs0 : s ∈ Icc 0 1 := ⟨(hε.trans hεs).le, hs1⟩
    have hk_eq := backsteppingCharKernel_zero_snd hG hF hs0
    have hk_lhs : kT' (s, 0) = backsteppingCharKernel G F (s, 0) := by
      simp [kT', extU, retractCharSimplex_of_mem (show (s, 0) ∈ backsteppingCharSimplex from
        ⟨hs0.1, le_rfl, by linarith [hs0.2]⟩)]
    have hG_s : G' s = G s := by simp [G', extG, clampUnit_of_mem hs0]
    have hint_kG : (∫ η in (0 : ℝ)..s, kT' (s - η, η) * G' η) =
        ∫ η in (0 : ℝ)..s, backsteppingCharKernel G F (s - η, η) * G η := by
      refine intervalIntegral.integral_congr fun η hη ↦ ?_
      rw [uIcc_of_le hs0.1] at hη
      have hsim : (s - η, η) ∈ backsteppingCharSimplex :=
        ⟨sub_nonneg.mpr hη.2, hη.1, by linarith [hs0.2]⟩
      simp [kT', G', extU, extG, retractCharSimplex_of_mem hsim,
        clampUnit_of_mem ⟨hη.1, hη.2.trans hs0.2⟩]
    rw [hk_lhs, hk_eq, hG_s, hint_kG]
  have hk_bdry_split : (∫ η in (0 : ℝ)..s, kT' (s - η, η) * G' η) =
      (∫ η in (0 : ℝ)..ε, kT' (s - η, η) * G' η) + ∫ η in ε..s, kT' (s - η, η) * G' η :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun η ↦ kT' (s - η, η) * G' η).intervalIntegrable 0 ε)
      ((by fun_prop : Continuous fun η ↦ kT' (s - η, η) * G' η).intervalIntegrable ε s)).symm
  have hD_cancel : (∫ y in ε..s, D y) - (∫ y in ε..s, A y) =
      ∫ z in (0 : ℝ)..ε, (∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z) * w' (z, c - s) := by
    let K_fun : ℝ → ℝ → ℝ := fun ξ z ↦ kT' (s - ξ, ξ) * F' ξ z * w' (z, c - s)
    have hK_cont : Continuous (Function.uncurry K_fun) :=
      ((hkT'_cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_fst)).mul
        hF'_cont).mul (hw'.comp (continuous_snd.prodMk continuous_const))
    have hD_eq : (∫ ξ in ε..s, D ξ) =
        (∫ ξ in ε..s, ∫ z in (0 : ℝ)..ε, K_fun ξ z) +
          ∫ ξ in ε..s, ∫ z in ε..ξ, K_fun ξ z := by
      have h_in : ∀ ξ, D ξ = (∫ z in (0 : ℝ)..ε, K_fun ξ z) + ∫ z in ε..ξ, K_fun ξ z := fun ξ ↦ by
        dsimp [D, K_fun]
        have hi1 : IntervalIntegrable (fun z ↦ F' ξ z * w' (z, c - s)) volume 0 ε :=
          ((hF'_cont.comp (continuous_const.prodMk continuous_id)).mul
            (hw'.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 ε
        have hi2 : IntervalIntegrable (fun z ↦ F' ξ z * w' (z, c - s)) volume ε ξ :=
          ((hF'_cont.comp (continuous_const.prodMk continuous_id)).mul
            (hw'.comp (continuous_id.prodMk continuous_const))).intervalIntegrable ε ξ
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, mul_add,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        congr 1 <;> refine intervalIntegral.integral_congr fun z _ ↦ by ring
      have hc1 : Continuous fun ξ ↦ ∫ z in (0 : ℝ)..ε, K_fun ξ z :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          hK_cont continuous_const
      have hc2 : Continuous fun ξ ↦ ∫ z in ε..ξ, K_fun ξ z :=
        continuous_parametric_intervalIntegral_both continuous_const continuous_id hK_cont
      simp_rw [h_in]
      exact intervalIntegral.integral_add (hc1.intervalIntegrable ε s) (hc2.intervalIntegrable ε s)
    have hA_eq : (∫ y in ε..s, A y) = ∫ y in ε..s, ∫ ξ in y..s, K_fun ξ y := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp [A, K_fun]
      rw [← intervalIntegral.integral_mul_const]
    have htri : (∫ ξ in ε..s, ∫ z in ε..ξ, K_fun ξ z) =
        ∫ y in ε..s, ∫ ξ in y..s, K_fun ξ y :=
      intervalIntegral_tri_swap hK_cont hεs.le
    have hrect : (∫ ξ in ε..s, ∫ z in (0 : ℝ)..ε, K_fun ξ z) =
        ∫ z in (0 : ℝ)..ε, (∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z) * w' (z, c - s) := by
      rw [intervalIntegral_rect_swap hK_cont]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      dsimp [K_fun]
      rw [intervalIntegral.integral_mul_const]
    rw [hD_eq, hA_eq, htri, hrect]; ring
  calc (-G' s * w' (0, c - s) - ∫ y in (0 : ℝ)..s, B y) -
        (kT' (s - ε, ε) * w' (ε, c - s) +
          ((∫ y in ε..s, A y) - (∫ y in ε..s, B y) +
            ((∫ y in ε..s, C y) - ∫ y in ε..s, D y)))
      = (-G' s * w' (0, c - s) - ∫ y in ε..s, C y) - kT' (s - ε, ε) * w' (ε, c - s) -
          ((∫ y in (0 : ℝ)..s, B y) - ∫ y in ε..s, B y) +
          ((∫ y in ε..s, D y) - ∫ y in ε..s, A y) := by ring
    _ = (w' (0, c - s) * (-G' s + ∫ η in ε..s, kT' (s - η, η) * G' η)) -
          kT' (s - ε, ε) * w' (ε, c - s) - (∫ y in (0 : ℝ)..ε, B y) +
          ∫ z in (0 : ℝ)..ε, (∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z) * w' (z, c - s) := by
        rw [hC_eq, hB_split, hD_cancel]; ring
    _ = kT' (s, 0) * w' (0, c - s) - kT' (s - ε, ε) * w' (ε, c - s) -
          (∫ y in (0 : ℝ)..ε, B y) - w' (0, c - s) * (∫ η in (0 : ℝ)..ε, kT' (s - η, η) * G' η) +
          ∫ z in (0 : ℝ)..ε, (∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z) * w' (z, c - s) := by
        rw [hk_bdry, hk_bdry_split]; ring

private lemma backsteppingTransform_const_interior {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {w₀ bdry : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsNormalizedHyperbolicSol G F w₀ bdry w)
    {c s₀ s₁ : ℝ} (hs0 : 0 < s₀) (hs01 : s₀ ≤ s₁) (hs1 : s₁ < 1) (hs1c : s₁ < c) :
    backsteppingTransform (backsteppingKernel G F) w s₁ (c - s₁) =
      backsteppingTransform (backsteppingKernel G F) w s₀ (c - s₀) := by
  by_contra hne
  have hgap : 0 < |backsteppingTransform (backsteppingKernel G F) w s₁ (c - s₁) -
      backsteppingTransform (backsteppingKernel G F) w s₀ (c - s₀)| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  set δ_err : ℝ := |backsteppingTransform (backsteppingKernel G F) w s₁ (c - s₁) -
      backsteppingTransform (backsteppingKernel G F) w s₀ (c - s₀)| / 2
  have hδ_pos : 0 < δ_err := half_pos hgap
  let G' := extG G; let F' := extF F
  let kT' := extU (backsteppingCharKernel G F); let w' := extW w
  have hG'_cont : Continuous G' := continuous_extG hG
  have hF'_cont : Continuous (Function.uncurry F') := continuous_extF hF
  have hkT'_cont : Continuous kT' := continuous_extU (continuousOn_backsteppingCharKernel hG hF)
  have hw'_cont : Continuous w' := continuous_extW hw.1
  obtain ⟨K_k, hKk0, hKk⟩ : ∃ K_k ≥ 0, ∀ q, |kT' q| ≤ K_k := by
    obtain ⟨C, hC⟩ := isCompact_backsteppingCharSimplex.exists_bound_of_continuousOn
      (continuousOn_backsteppingCharKernel hG hF)
    refine ⟨max C 0, le_max_right _ _, fun q ↦ ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hC (retractCharSimplex q) (retractCharSimplex_mem q)).trans (le_max_left _ _)
  obtain ⟨K_F, hKF0, hKF⟩ : ∃ K_F ≥ 0, ∀ p, |Function.uncurry F' p| ≤ K_F := by
    obtain ⟨C, hC⟩ := isCompact_backsteppingTriangle.exists_bound_of_continuousOn hF
    refine ⟨max C 0, le_max_right _ _, fun p ↦ ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hC (retractTriangle p) (retractTriangle_mem p)).trans (le_max_left _ _)
  obtain ⟨K_G, hKG0, hKG⟩ : ∃ K_G ≥ 0, ∀ x, |G' x| ≤ K_G := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
    refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hC (clampUnit x) (clampUnit_mem x)).trans (le_max_left _ _)
  obtain ⟨K_w, hKw0, hKw⟩ : ∃ K_w ≥ 0, ∀ s ∈ Icc s₀ s₁, ∀ y ∈ Icc 0 1, |w' (y, c - s)| ≤ K_w := by
    have hbox : ContinuousOn (fun p : ℝ × ℝ ↦ w' (p.2, c - p.1)) (Icc s₀ s₁ ×ˢ Icc 0 1) :=
      (hw'_cont.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst))).continuousOn
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hbox
    refine ⟨max C 0, le_max_right _ _, fun s hs y hy ↦ ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hC (s, y) ⟨hs, hy⟩).trans (le_max_left _ _)
  let ψ : ℝ × ℝ → ℝ := fun p ↦ kT' (p.1 - p.2, p.2) * w' (p.2, c - p.1)
  have hψ_uc : UniformContinuousOn ψ (Icc s₀ s₁ ×ˢ Icc 0 s₀) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (((hkT'_cont.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd)).mul
        (hw'_cont.comp (continuous_snd.prodMk
          (continuous_const.sub continuous_fst)))).continuousOn)
  have hlen : 0 < s₁ - s₀ + 1 := by linarith
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.uniformContinuousOn_iff.mp hψ_uc
    (δ_err / (4 * (s₁ - s₀ + 1))) (by positivity)
  let C_lin : ℝ := 2 * K_k * K_w + (s₁ - s₀ + 1) *
    (K_F * K_w + K_k * K_G * K_w + (s₁ + 1) * K_k * K_F * K_w) + 1
  have hClin_pos : 0 < C_lin := by
    dsimp [C_lin]
    have hs1p : 0 ≤ s₁ + 1 := by linarith [hs0, hs01]
    positivity
  let ε : ℝ := min (s₀ / 2) (min (ε₁ / 2) (δ_err / (4 * C_lin)))
  have hε_pos : 0 < ε := lt_min (half_pos hs0) (lt_min (half_pos hε₁_pos) (by positivity))
  have hε_s₀ : ε < s₀ := (min_le_left _ _).trans_lt (half_lt_self hs0)
  have hε_ε₁ : ε < ε₁ := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hε₁_pos))
  have hε_δ : C_lin * ε ≤ δ_err / 4 := by
    have hle : ε ≤ δ_err / (4 * C_lin) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc C_lin * ε ≤ C_lin * (δ_err / (4 * C_lin)) := mul_le_mul_of_nonneg_left hle hClin_pos.le
      _ = δ_err / 4 := by field_simp [hClin_pos.ne']
  let wBar_ε (s : ℝ) : ℝ :=
    w' (s, c - s) - ∫ α in (0 : ℝ)..(s - ε), kT' (α, s - α) * w' (s - α, c - s)
  have hwBar_diff : ∀ s ∈ Icc s₀ s₁,
      |backsteppingTransform (backsteppingKernel G F) w s (c - s) - wBar_ε s| ≤ K_k * K_w * ε := by
    intro s hs
    have hs_01 : s ∈ Icc 0 1 := ⟨(hs0.trans_le hs.1).le, (hs.2.trans_lt hs1).le⟩
    have hcs_nn : 0 ≤ c - s := sub_nonneg.mpr (hs.2.trans_lt hs1c).le
    have hsub_var : (∫ y in (0 : ℝ)..s, backsteppingKernel G F (s, y) * w y (c - s)) =
        ∫ α in (0 : ℝ)..s, kT' (α, s - α) * w' (s - α, c - s) := by
      have heq_y : (∫ y in (0 : ℝ)..s, backsteppingKernel G F (s, y) * w y (c - s)) =
          ∫ y in (0 : ℝ)..s, kT' (s - y, y) * w' (y, c - s) := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le hs_01.1] at hy
        have hsim : (s - y, y) ∈ backsteppingCharSimplex :=
          ⟨sub_nonneg.mpr hy.2, hy.1, by linarith [hs_01.2]⟩
        rw [backsteppingKernel_apply, ← extW_eq (w := w) ⟨hy.1, hy.2.trans hs_01.2⟩ hcs_nn]
        simp [kT', w', extU, retractCharSimplex_of_mem hsim]
      rw [heq_y]
      have hcomp := intervalIntegral.integral_comp_sub_left (a := 0) (b := s)
        (fun y ↦ kT' (s - y, y) * w' (y, c - s)) s
      simpa [sub_sub_cancel] using hcomp.symm
    have hadj : (∫ α in (0 : ℝ)..s, kT' (α, s - α) * w' (s - α, c - s)) -
        (∫ α in (0 : ℝ)..(s - ε), kT' (α, s - α) * w' (s - α, c - s)) =
        ∫ α in (s - ε)..s, kT' (α, s - α) * w' (s - α, c - s) := by
      have hc : Continuous fun α ↦ kT' (α, s - α) * w' (s - α, c - s) :=
        (hkT'_cont.comp (continuous_id.prodMk (continuous_const.sub continuous_id))).mul
          (hw'_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const))
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (s - ε))
        (hc.intervalIntegrable (s - ε) s)]
      ring
    rw [backsteppingTransform_apply, ← extW_eq (w := w) hs_01 hcs_nn, hsub_var]
    have hrew : (w' (s, c - s) - ∫ α in (0 : ℝ)..s, kT' (α, s - α) * w' (s - α, c - s)) -
        wBar_ε s = -(∫ α in (s - ε)..s, kT' (α, s - α) * w' (s - α, c - s)) := by
      dsimp [wBar_ε]; rw [← hadj]; ring
    rw [hrew, abs_neg, ← Real.norm_eq_abs]
    have hpt : ∀ α ∈ uIoc (s - ε) s, ‖kT' (α, s - α) * w' (s - α, c - s)‖ ≤ K_k * K_w := by
      intro α hα
      rw [uIoc_of_le (by linarith)] at hα
      have hys : s - α ∈ Icc 0 1 := ⟨by linarith [hα.2], by linarith [hα.1, hs.2, hs1]⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hKk _) (hKw s hs (s - α) hys) (abs_nonneg _) hKk0
    simpa [abs_of_pos hε_pos] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := s - ε) (b := s) (C := K_k * K_w) hpt
  let D_simp (s : ℝ) : ℝ :=
    kT' (s, 0) * w' (0, c - s) - kT' (s - ε, ε) * w' (ε, c - s) -
      (∫ y in (0 : ℝ)..ε, F' s y * w' (y, c - s)) -
      w' (0, c - s) * (∫ η in (0 : ℝ)..ε, kT' (s - η, η) * G' η) +
      ∫ z in (0 : ℝ)..ε, (∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z) * w' (z, c - s)
  have hD_cont : Continuous D_simp := by
    have h1 : Continuous fun s ↦ kT' (s, 0) * w' (0, c - s) -
        kT' (s - ε, ε) * w' (ε, c - s) :=
      ((hkT'_cont.comp (continuous_id.prodMk continuous_const)).mul
        (hw'_cont.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))).sub
        ((hkT'_cont.comp ((continuous_id.sub continuous_const).prodMk continuous_const)).mul
          (hw'_cont.comp (continuous_const.prodMk (continuous_const.sub continuous_id))))
    let Ψ_B : ℝ → ℝ → ℝ := fun s y ↦ F' s y * w' (y, c - s)
    have hΨ_B : Continuous Ψ_B.uncurry :=
      hF'_cont.mul (hw'_cont.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst)))
    have hB : Continuous fun s ↦ ∫ y in (0 : ℝ)..ε, F' s y * w' (y, c - s) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ_B continuous_const
    let Ψ_G : ℝ → ℝ → ℝ := fun s η ↦ kT' (s - η, η) * G' η
    have hΨ_G : Continuous Ψ_G.uncurry :=
      (hkT'_cont.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd)).mul
        (hG'_cont.comp continuous_snd)
    have hG_int : Continuous fun s ↦ w' (0, c - s) * ∫ η in (0 : ℝ)..ε, kT' (s - η, η) * G' η :=
      (hw'_cont.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ_G
          continuous_const)
    let Ψ_in : (ℝ × ℝ) → ℝ → ℝ := fun p ξ ↦ kT' (p.1 - ξ, ξ) * F' ξ p.2
    have hΨ_in : Continuous Ψ_in.uncurry :=
      (hkT'_cont.comp (((continuous_fst.comp continuous_fst).sub continuous_snd).prodMk
        continuous_snd)).mul
        (hF'_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    let Ψ_D : ℝ → ℝ → ℝ := fun s z ↦ (∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z) * w' (z, c - s)
    have hΨ_D : Continuous Ψ_D.uncurry :=
      (continuous_parametric_intervalIntegral_both continuous_const continuous_fst hΨ_in).mul
        (hw'_cont.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst)))
    have hD_int : Continuous fun s ↦
        ∫ z in (0 : ℝ)..ε, (∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z) * w' (z, c - s) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ_D continuous_const
    exact (((h1.sub hB).sub hG_int).add hD_int)
  have hD_bound : ∀ s ∈ Icc s₀ s₁, |D_simp s| ≤ δ_err / (2 * (s₁ - s₀ + 1)) := by
    intro s hs
    have hε_1 : ε < 1 := by linarith [hε_s₀, hs01, hs1]
    have hterm1 : |kT' (s, 0) * w' (0, c - s) - kT' (s - ε, ε) * w' (ε, c - s)| ≤
        δ_err / (4 * (s₁ - s₀ + 1)) := by
      have hm0 : (s, (0 : ℝ)) ∈ Icc s₀ s₁ ×ˢ Icc 0 s₀ := ⟨hs, ⟨le_rfl, hs0.le⟩⟩
      have hmε : (s, ε) ∈ Icc s₀ s₁ ×ˢ Icc 0 s₀ := ⟨hs, ⟨hε_pos.le, hε_s₀.le⟩⟩
      have hdist : dist (s, (0 : ℝ)) (s, ε) < ε₁ := by
        rw [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, Real.dist_eq, zero_sub, abs_neg,
          abs_of_pos hε_pos, max_eq_right hε_pos.le]
        exact hε_ε₁
      have hψ := hε₁ (s, 0) hm0 (s, ε) hmε hdist
      rw [Real.dist_eq] at hψ
      simpa [ψ] using hψ.le
    have hterm2 : |∫ y in (0 : ℝ)..ε, F' s y * w' (y, c - s)| ≤ K_F * K_w * ε := by
      rw [← Real.norm_eq_abs]
      have hpt : ∀ y ∈ uIoc 0 ε, ‖F' s y * w' (y, c - s)‖ ≤ K_F * K_w := fun y hy ↦ by
        rw [uIoc_of_le hε_pos.le] at hy
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hKF (s, y)) (hKw s hs y ⟨hy.1.le, hy.2.trans hε_1.le⟩)
          (abs_nonneg _) hKF0
      simpa [abs_of_pos hε_pos] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ε) (C := K_F * K_w) hpt
    have hterm3 : |w' (0, c - s) * ∫ η in (0 : ℝ)..ε, kT' (s - η, η) * G' η| ≤
        K_k * K_G * K_w * ε := by
      rw [abs_mul, ← Real.norm_eq_abs (∫ η in (0 : ℝ)..ε, _)]
      have hpt : ∀ η ∈ uIoc 0 ε, ‖kT' (s - η, η) * G' η‖ ≤ K_k * K_G := fun η _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hKk _) (hKG _) (abs_nonneg _) hKk0
      have hint_bd : ‖∫ η in (0 : ℝ)..ε, kT' (s - η, η) * G' η‖ ≤ K_k * K_G * ε := by
        simpa [abs_of_pos hε_pos] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ε) (C := K_k * K_G) hpt
      calc |w' (0, c - s)| * ‖∫ η in (0 : ℝ)..ε, kT' (s - η, η) * G' η‖
          ≤ K_w * (K_k * K_G * ε) :=
            mul_le_mul (hKw s hs 0 ⟨le_rfl, zero_le_one⟩) hint_bd (norm_nonneg _) hKw0
        _ = K_k * K_G * K_w * ε := by ring
    have hterm4 : |∫ z in (0 : ℝ)..ε, (∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z) * w' (z, c - s)| ≤
        ((s₁ + 1) * K_k * K_F * K_w) * ε := by
      rw [← Real.norm_eq_abs]
      have hpt : ∀ z ∈ uIoc 0 ε,
          ‖(∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z) * w' (z, c - s)‖ ≤
            (s₁ + 1) * K_k * K_F * K_w := fun z hz ↦ by
        rw [uIoc_of_le hε_pos.le] at hz
        have hinner_pt : ∀ ξ ∈ uIoc ε s, ‖kT' (s - ξ, ξ) * F' ξ z‖ ≤ K_k * K_F := fun ξ _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hKk _) (hKF (ξ, z)) (abs_nonneg _) hKk0
        have hinner_bd : |∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z| ≤ K_k * K_F * (s₁ + 1) := by
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := ε) (b := s) (C := K_k * K_F) hinner_pt
          rw [Real.norm_eq_abs] at hb
          have hse : |s - ε| ≤ s₁ + 1 := by
            rw [abs_of_pos (by linarith [hε_s₀, hs.1])]; linarith [hs.2, hε_pos]
          exact hb.trans (mul_le_mul_of_nonneg_left hse (by positivity))
        rw [Real.norm_eq_abs, abs_mul]
        calc |∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z| * |w' (z, c - s)|
            ≤ (K_k * K_F * (s₁ + 1)) * K_w :=
              mul_le_mul hinner_bd (hKw s hs z ⟨hz.1.le, hz.2.trans hε_1.le⟩) (abs_nonneg _)
                (mul_nonneg (mul_nonneg hKk0 hKF0) (by linarith [hs0, hs01]))
          _ = (s₁ + 1) * K_k * K_F * K_w := by ring
      simpa [abs_of_pos hε_pos] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := ε) (C := (s₁ + 1) * K_k * K_F * K_w) hpt
    have htri1 : |D_simp s| ≤ |kT' (s, 0) * w' (0, c - s) - kT' (s - ε, ε) * w' (ε, c - s)| +
        |∫ y in (0 : ℝ)..ε, F' s y * w' (y, c - s)| +
        |w' (0, c - s) * ∫ η in (0 : ℝ)..ε, kT' (s - η, η) * G' η| +
        |∫ z in (0 : ℝ)..ε, (∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z) * w' (z, c - s)| := by
      dsimp [D_simp]
      calc |kT' (s, 0) * w' (0, c - s) - kT' (s - ε, ε) * w' (ε, c - s) -
              (∫ y in (0 : ℝ)..ε, F' s y * w' (y, c - s)) -
              w' (0, c - s) * (∫ η in (0 : ℝ)..ε, kT' (s - η, η) * G' η) +
              ∫ z in (0 : ℝ)..ε, (∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z) * w' (z, c - s)|
          ≤ |kT' (s, 0) * w' (0, c - s) - kT' (s - ε, ε) * w' (ε, c - s) -
              (∫ y in (0 : ℝ)..ε, F' s y * w' (y, c - s)) -
              w' (0, c - s) * (∫ η in (0 : ℝ)..ε, kT' (s - η, η) * G' η)| +
              |∫ z in (0 : ℝ)..ε, (∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z) * w' (z, c - s)| :=
            abs_add_le _ _
        _ ≤ |kT' (s, 0) * w' (0, c - s) - kT' (s - ε, ε) * w' (ε, c - s) -
              (∫ y in (0 : ℝ)..ε, F' s y * w' (y, c - s))| +
              |w' (0, c - s) * (∫ η in (0 : ℝ)..ε, kT' (s - η, η) * G' η)| +
              |∫ z in (0 : ℝ)..ε, (∫ ξ in ε..s, kT' (s - ξ, ξ) * F' ξ z) * w' (z, c - s)| := by
            gcongr; exact abs_sub _ _
        _ ≤ _ := by gcongr; exact abs_sub _ _
    have hε_sum : (K_F * K_w + K_k * K_G * K_w + (s₁ + 1) * K_k * K_F * K_w) * ε ≤
        δ_err / (4 * (s₁ - s₀ + 1)) := by
      have hmul_le : (s₁ - s₀ + 1) * (K_F * K_w + K_k * K_G * K_w +
          (s₁ + 1) * K_k * K_F * K_w) ≤ C_lin := by
        dsimp [C_lin]; linarith [mul_nonneg hKk0 hKw0]
      calc (K_F * K_w + K_k * K_G * K_w + (s₁ + 1) * K_k * K_F * K_w) * ε
          = ((s₁ - s₀ + 1) * (K_F * K_w + K_k * K_G * K_w + (s₁ + 1) * K_k * K_F * K_w) * ε) /
              (s₁ - s₀ + 1) := by field_simp [hlen.ne']
        _ ≤ (C_lin * ε) / (s₁ - s₀ + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmul_le hε_pos.le) hlen.le
        _ ≤ (δ_err / 4) / (s₁ - s₀ + 1) := div_le_div_of_nonneg_right hε_δ hlen.le
        _ = δ_err / (4 * (s₁ - s₀ + 1)) := by field_simp [hlen.ne']
    calc |D_simp s|
        ≤ δ_err / (4 * (s₁ - s₀ + 1)) +
            (K_F * K_w + K_k * K_G * K_w + (s₁ + 1) * K_k * K_F * K_w) * ε := by linarith
      _ ≤ δ_err / (4 * (s₁ - s₀ + 1)) + δ_err / (4 * (s₁ - s₀ + 1)) := by gcongr
      _ = δ_err / (2 * (s₁ - s₀ + 1)) := by field_simp [hlen.ne']; ring
  have hwBar_deriv : ∀ sStar ∈ Icc s₀ s₁, HasDerivAt wBar_ε (D_simp sStar) sStar := by
    intro sStar hsStar
    have hε_sStar : ε < sStar := hε_s₀.trans_le hsStar.1
    have hsStar_1 : sStar < 1 := hsStar.2.trans_lt hs1
    have hsStar_c : sStar < c := hsStar.2.trans_lt hs1c
    let δ : ℝ := min (ε / 4) (min (sStar - ε) (min (1 - sStar) (c - sStar)) / 2)
    have hδ_pos' : 0 < δ := lt_min (by linarith) (half_pos (lt_min (by linarith)
      (lt_min (by linarith) (by linarith))))
    have hδ_ε : δ ≤ ε / 4 := min_le_left _ _
    have hδ_l : δ ≤ (sStar - ε) / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have hδ_1 : δ ≤ (1 - sStar) / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num))
    have hδ_c : δ ≤ (c - sStar) / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right
        ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
    let A : ℝ := 0
    let B : ℝ := sStar + δ - ε
    let Φ : ℝ → ℝ → ℝ := fun α r ↦ kT' (α, r - α) * w' (r - α, c - r)
    let Φ_r : ℝ → ℝ → ℝ := fun α r ↦
      ((∫ ξ in (r - α)..r, kT' (r - ξ, ξ) * F' ξ (r - α)) - F' r (r - α)) * w' (r - α, c - r) +
        kT' (α, r - α) *
          (-G' (r - α) * w' (0, c - r) - ∫ z in (0 : ℝ)..(r - α), F' (r - α) z * w' (z, c - r))
    have hΦ_cont : ContinuousOn Φ.uncurry (Icc A B ×ˢ Icc (sStar - δ) (sStar + δ)) :=
      ((hkT'_cont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_fst))).mul
        (hw'_cont.comp ((continuous_snd.sub continuous_fst).prodMk
          (continuous_const.sub continuous_snd)))).continuousOn
    have hΦr_cont : ContinuousOn Φ_r.uncurry (Icc A B ×ˢ Icc (sStar - δ) (sStar + δ)) := by
      let Ψ_1 : (ℝ × ℝ) → ℝ → ℝ := fun p ξ ↦ kT' (p.2 - ξ, ξ) * F' ξ (p.2 - p.1)
      have hΨ_1 : Continuous Ψ_1.uncurry :=
        (hkT'_cont.comp (((continuous_snd.comp continuous_fst).sub continuous_snd).prodMk
          continuous_snd)).mul
          (hF'_cont.comp (continuous_snd.prodMk
            ((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst))))
      have h1 : Continuous fun p : ℝ × ℝ ↦
          (∫ ξ in (p.2 - p.1)..p.2, kT' (p.2 - ξ, ξ) * F' ξ (p.2 - p.1)) -
            F' p.2 (p.2 - p.1) :=
        (continuous_parametric_intervalIntegral_both (continuous_snd.sub continuous_fst)
          continuous_snd hΨ_1).sub
          (hF'_cont.comp (continuous_snd.prodMk (continuous_snd.sub continuous_fst)))
      have h2 : Continuous fun p : ℝ × ℝ ↦ w' (p.2 - p.1, c - p.2) :=
        hw'_cont.comp ((continuous_snd.sub continuous_fst).prodMk
          (continuous_const.sub continuous_snd))
      have h3 : Continuous fun p : ℝ × ℝ ↦ kT' (p.1, p.2 - p.1) :=
        hkT'_cont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_fst))
      let Ψ_w : (ℝ × ℝ) → ℝ → ℝ := fun p z ↦ F' (p.2 - p.1) z * w' (z, c - p.2)
      have hΨ_w : Continuous Ψ_w.uncurry :=
        (hF'_cont.comp (((continuous_snd.comp continuous_fst).sub
          (continuous_fst.comp continuous_fst)).prodMk continuous_snd)).mul
          (hw'_cont.comp (continuous_snd.prodMk
            (continuous_const.sub (continuous_snd.comp continuous_fst))))
      have h4 : Continuous fun p : ℝ × ℝ ↦ -G' (p.2 - p.1) * w' (0, c - p.2) -
          ∫ z in (0 : ℝ)..(p.2 - p.1), F' (p.2 - p.1) z * w' (z, c - p.2) :=
        ((hG'_cont.comp (continuous_snd.sub continuous_fst)).neg.mul
          (hw'_cont.comp (continuous_const.prodMk (continuous_const.sub continuous_snd)))).sub
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ_w
            (continuous_snd.sub continuous_fst))
      exact ((h1.mul h2).add (h3.mul h4)).continuousOn
    have hderiv_box : ∀ α ∈ Icc A B, ∀ r ∈ Icc (sStar - δ) (sStar + δ),
        HasDerivAt (fun τ ↦ Φ α τ) (Φ_r α r) r := by
      intro α hα r hr
      have hα0 : 0 ≤ α := hα.1
      have hα1 : α < 1 := by linarith [hα.2, hδ_1, hε_pos]
      have hrα_pos : 0 < r - α := by linarith [hr.1, hα.2, hδ_ε]
      have hr_1 : r < 1 := by linarith [hr.2, hδ_1]
      have hrc_pos : 0 < c - r := by linarith [hr.2, hδ_c]
      have hd_k : HasDerivAt (fun τ ↦ kT' (α, τ - α))
          ((∫ ξ in (r - α)..r, kT' (r - ξ, ξ) * F' ξ (r - α)) - F' r (r - α)) r := by
        have hk_w := hasDerivWithinAt_snd_backsteppingCharKernel hG hF ⟨hα0, hα1.le⟩
          ⟨hrα_pos.le, by linarith [hr_1]⟩
        have hIcc_nhds : Icc 0 (1 - α) ∈ 𝓝 (r - α) :=
          Icc_mem_nhds hrα_pos (by linarith [hr_1])
        have hk_at := (hk_w.hasDerivAt hIcc_nhds).comp r ((hasDerivAt_id r).sub_const α)
        have hk_congr : ∀ᶠ τ in 𝓝 r, kT' (α, τ - α) = backsteppingCharKernel G F (α, τ - α) := by
          have hI : Ioo α 1 ∈ 𝓝 r := Ioo_mem_nhds (by linarith [hrα_pos]) hr_1
          filter_upwards [hI] with τ hτ
          have hsim : (α, τ - α) ∈ backsteppingCharSimplex :=
            ⟨hα0, sub_nonneg.mpr hτ.1.le, by linarith [hτ.2]⟩
          simp [kT', extU, retractCharSimplex_of_mem hsim]
        have hderiv_eq : (∫ ξ in (r - α)..(α + (r - α)),
              backsteppingCharKernel G F (α + (r - α) - ξ, ξ) * F ξ (r - α)) -
              F (α + (r - α)) (r - α) =
            (∫ ξ in (r - α)..r, kT' (r - ξ, ξ) * F' ξ (r - α)) - F' r (r - α) := by
          have htri_r : (r, r - α) ∈ backsteppingTriangle := ⟨hrα_pos.le, by linarith, hr_1.le⟩
          have hF_eq : F (α + (r - α)) (r - α) = F' r (r - α) := by
            have : α + (r - α) = r := by ring
            rw [this]
            simp [F', extF, retractTriangle_of_mem htri_r]
          have hin : (∫ ξ in (r - α)..(α + (r - α)),
                backsteppingCharKernel G F (α + (r - α) - ξ, ξ) * F ξ (r - α)) =
              ∫ ξ in (r - α)..r, kT' (r - ξ, ξ) * F' ξ (r - α) := by
            have : α + (r - α) = r := by ring
            rw [this]
            refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
            rw [uIcc_of_le (by linarith [hα0])] at hξ
            have hsim : (r - ξ, ξ) ∈ backsteppingCharSimplex :=
              ⟨sub_nonneg.mpr hξ.2, hrα_pos.le.trans hξ.1, by linarith [hr_1]⟩
            have htri : (ξ, r - α) ∈ backsteppingTriangle :=
              ⟨hrα_pos.le, hξ.1, hξ.2.trans hr_1.le⟩
            simp [kT', F', extU, extF, retractCharSimplex_of_mem hsim, retractTriangle_of_mem htri]
          rw [hin, hF_eq]
        have hk_at' := hk_at.congr_of_eventuallyEq hk_congr
        rw [mul_one, hderiv_eq] at hk_at'
        exact hk_at'
      have hd_w := hasDerivAt_char_extW hw ⟨hrα_pos, by linarith [hr_1, hα0]⟩ hrc_pos
      exact (hd_k.mul hd_w).congr_deriv (by dsimp [Φ_r])
    have hA_mem : A ∈ Icc A B := ⟨le_rfl, by dsimp [B]; linarith [hδ_pos', hδ_l]⟩
    have hs_mem : ∀ᶠ r in 𝓝 sStar, r - ε ∈ Icc A B := by
      filter_upwards [Icc_mem_nhds (by linarith : sStar - δ < sStar)
        (by linarith : sStar < sStar + δ)] with r hr
      exact ⟨by linarith [hr.1, hδ_l], by dsimp [B]; linarith [hr.2]⟩
    have hd_I := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn hδ_pos'
      hΦ_cont hΦr_cont hderiv_box hA_mem hs_mem ((hasDerivAt_id sStar).sub_const ε)
    have hd_w0 := hasDerivAt_char_extW (α := 0) hw
      ⟨by linarith [hs0, hsStar.1], by linarith [hsStar_1]⟩ (sub_pos.mpr hsStar_c)
    have hd_sub := hd_w0.sub (hd_I.congr_deriv (by rw [mul_one]))
    have hderiv_match : (-extG G (sStar - 0) * extW w (0, c - sStar) -
          ∫ z in (0 : ℝ)..(sStar - 0), extF F (sStar - 0) z * extW w (z, c - sStar)) -
        (Φ (sStar - ε) sStar + ∫ α in (0 : ℝ)..(sStar - ε), Φ_r α sStar) = D_simp sStar := by
      simpa [sub_zero, Φ, Φ_r, G', F', kT', w'] using
        d_orig_eq_d_simp hG hF w' hw'_cont hε_pos hε_sStar hsStar_1.le
    have hfun_eq : ((fun τ ↦ extW w (τ - 0, c - τ)) - fun t ↦ ∫ x in A..t - ε, Φ x t) = wBar_ε := by
      ext s
      simp [wBar_ε, w', Φ, A]
    exact hfun_eq ▸ hd_sub.congr_deriv (by rw [hderiv_match])
  have hftc : (∫ s in s₀..s₁, D_simp s) = wBar_ε s₁ - wBar_ε s₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hwBar_deriv s (uIcc_of_le hs01 ▸ hs))
      (hD_cont.intervalIntegrable s₀ s₁)
  have hint_bound : |wBar_ε s₁ - wBar_ε s₀| ≤ δ_err / 2 := by
    rw [← hftc, ← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := s₀) (b := s₁)
      (C := δ_err / (2 * (s₁ - s₀ + 1))) fun s hs ↦ by
        rw [uIoc_of_le hs01] at hs
        rw [Real.norm_eq_abs]
        exact hD_bound s ⟨hs.1.le, hs.2⟩
    have hlen_le : |s₁ - s₀| ≤ s₁ - s₀ + 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs01)]; linarith
    calc ‖∫ s in s₀..s₁, D_simp s‖
        ≤ (δ_err / (2 * (s₁ - s₀ + 1))) * |s₁ - s₀| := hbd
      _ ≤ (δ_err / (2 * (s₁ - s₀ + 1))) * (s₁ - s₀ + 1) :=
          mul_le_mul_of_nonneg_left hlen_le (by positivity)
      _ = δ_err / 2 := by field_simp [hlen.ne']
  have hdiff0 := hwBar_diff s₀ ⟨le_rfl, hs01⟩
  have hdiff1 := hwBar_diff s₁ ⟨hs01, le_rfl⟩
  have hKk_ε : K_k * K_w * ε ≤ δ_err / 4 := by
    have hle : K_k * K_w ≤ C_lin := by
      dsimp [C_lin]
      have h0 : 0 ≤ s₁ - s₀ + 1 := by linarith
      have hs1p : 0 ≤ s₁ + 1 := by linarith [hs0, hs01]
      have h1 : 0 ≤ (s₁ - s₀ + 1) * (K_F * K_w + K_k * K_G * K_w +
          (s₁ + 1) * K_k * K_F * K_w) := mul_nonneg h0 (by positivity)
      linarith [mul_nonneg hKk0 hKw0]
    exact (mul_le_mul_of_nonneg_right hle hε_pos.le).trans hε_δ
  have hfinal : |backsteppingTransform (backsteppingKernel G F) w s₁ (c - s₁) -
      backsteppingTransform (backsteppingKernel G F) w s₀ (c - s₀)| ≤ δ_err := by
    have hcomm : |wBar_ε s₀ - backsteppingTransform (backsteppingKernel G F) w s₀ (c - s₀)| =
        |backsteppingTransform (backsteppingKernel G F) w s₀ (c - s₀) - wBar_ε s₀| :=
      abs_sub_comm _ _
    have htri1 := abs_add_le
      (backsteppingTransform (backsteppingKernel G F) w s₁ (c - s₁) - wBar_ε s₁ +
        (wBar_ε s₁ - wBar_ε s₀))
      (wBar_ε s₀ - backsteppingTransform (backsteppingKernel G F) w s₀ (c - s₀))
    have htri2 := abs_add_le
      (backsteppingTransform (backsteppingKernel G F) w s₁ (c - s₁) - wBar_ε s₁)
      (wBar_ε s₁ - wBar_ε s₀)
    calc |backsteppingTransform (backsteppingKernel G F) w s₁ (c - s₁) -
            backsteppingTransform (backsteppingKernel G F) w s₀ (c - s₀)|
        = |(backsteppingTransform (backsteppingKernel G F) w s₁ (c - s₁) - wBar_ε s₁) +
            (wBar_ε s₁ - wBar_ε s₀) +
            (wBar_ε s₀ - backsteppingTransform (backsteppingKernel G F) w s₀ (c - s₀))| := by
          ring_nf
      _ ≤ |backsteppingTransform (backsteppingKernel G F) w s₁ (c - s₁) - wBar_ε s₁| +
            |wBar_ε s₁ - wBar_ε s₀| +
            |backsteppingTransform (backsteppingKernel G F) w s₀ (c - s₀) - wBar_ε s₀| := by
          linarith [htri1, htri2, hcomm]
      _ ≤ δ_err / 4 + δ_err / 2 + δ_err / 4 := by linarith [hdiff0, hdiff1, hint_bound, hKk_ε]
      _ = δ_err := by ring
  have hδ_eq : δ_err = |backsteppingTransform (backsteppingKernel G F) w s₁ (c - s₁) -
      backsteppingTransform (backsteppingKernel G F) w s₀ (c - s₀)| / 2 := rfl
  linarith

private lemma continuousOn_backsteppingTransform_char {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {w₀ bdry : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsNormalizedHyperbolicSol G F w₀ bdry w) (c : ℝ) (_hc : 0 ≤ c) :
    ContinuousOn (fun s ↦ backsteppingTransform (backsteppingKernel G F) w s (c - s))
      (Icc 0 (min 1 c)) := by
  let k' : ℝ × ℝ → ℝ := fun p ↦ backsteppingKernel G F (retractTriangle p)
  have hk' : Continuous k' :=
    (continuousOn_backsteppingKernel hG hF).comp_continuous continuous_retractTriangle
      retractTriangle_mem
  have hw' := continuous_extW hw.1
  let Ψ : ℝ → ℝ → ℝ := fun s y ↦ k' (s, y) * extW w (y, c - s)
  have hΨ : Continuous Ψ.uncurry :=
    (hk'.comp ((continuous_fst.prodMk continuous_snd))).mul
      (hw'.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst)))
  have hcont : Continuous fun s : ℝ ↦
      extW w (s, c - s) - ∫ y in (0 : ℝ)..s, k' (s, y) * extW w (y, c - s) :=
    (hw'.comp (continuous_id.prodMk (continuous_const.sub continuous_id))).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ continuous_id)
  refine hcont.continuousOn.congr fun s hs ↦ ?_
  have hs01 : s ∈ Icc 0 1 := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hcs0 : 0 ≤ c - s := sub_nonneg.mpr (hs.2.trans (min_le_right _ _))
  rw [backsteppingTransform_apply, ← extW_eq (w := w) hs01 hcs0]
  congr 1
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hs.1] at hy
  rw [← extW_eq (w := w) ⟨hy.1, hy.2.trans hs01.2⟩ hcs0]
  simp [k', retractTriangle_of_mem (show (s, y) ∈ backsteppingTriangle from ⟨hy.1, hy.2, hs01.2⟩)]

private lemma backsteppingTransform_const_on_char {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {w₀ bdry : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsNormalizedHyperbolicSol G F w₀ bdry w)
    {c s : ℝ} (hc : 0 < c) (hs : s ∈ Icc 0 (min 1 c)) :
    backsteppingTransform (backsteppingKernel G F) w s (c - s) =
      backsteppingTransform (backsteppingKernel G F) w (min 1 c) (c - min 1 c) := by
  let g : ℝ → ℝ := fun r ↦ backsteppingTransform (backsteppingKernel G F) w r (c - r)
  have hg_cont : ContinuousOn g (Icc 0 (min 1 c)) :=
    continuousOn_backsteppingTransform_char hG hF hw c hc.le
  have hmin : 0 < min 1 c := lt_min zero_lt_one hc
  let a : ℝ := min 1 c / 2
  have ha0 : 0 < a := half_pos hmin
  have ha1 : a < min 1 c := half_lt_self hmin
  have hg_oo : ∀ r ∈ Ioo 0 (min 1 c), g r = g a := fun r hr ↦ by
    rcases le_total r a with hra | har
    · exact (backsteppingTransform_const_interior hG hF hw hr.1 hra
        (ha1.trans_le (min_le_left _ _)) (ha1.trans_le (min_le_right _ _))).symm
    · exact backsteppingTransform_const_interior hG hF hw ha0 har
        (hr.2.trans_le (min_le_left _ _)) (hr.2.trans_le (min_le_right _ _))
  have hg0 : g 0 = g a := by
    let u : ℕ → ℝ := fun k ↦ a / (k + 1 : ℝ)
    have hu_mem : ∀ k : ℕ, u k ∈ Ioo 0 (min 1 c) := fun k ↦ by
      have hk : (0 : ℝ) < k + 1 := by positivity
      refine ⟨div_pos ha0 hk, ?_⟩
      calc a / (k + 1 : ℝ) ≤ a / 1 := div_le_div_of_nonneg_left ha0.le zero_lt_one (by linarith)
        _ = a := div_one a
        _ < min 1 c := ha1
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhdsWithin 0 (Icc 0 (min 1 c))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun k ↦ ⟨(hu_mem k).1.le, (hu_mem k).2.le⟩⟩
      simpa [u] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have h1 : Filter.Tendsto (g ∘ u) Filter.atTop (𝓝 (g 0)) :=
      (hg_cont 0 ⟨le_rfl, hmin.le⟩).tendsto.comp hu_tendsto
    have h2 : Filter.Tendsto (g ∘ u) Filter.atTop (𝓝 (g a)) :=
      tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ (hg_oo (u k) (hu_mem k)).symm)
    exact tendsto_nhds_unique h1 h2
  have hg1 : g (min 1 c) = g a := by
    let v : ℕ → ℝ := fun k ↦ min 1 c - a / (k + 1 : ℝ)
    have hv_mem : ∀ k : ℕ, v k ∈ Ioo 0 (min 1 c) := fun k ↦ by
      have hk : (0 : ℝ) < k + 1 := by positivity
      have hdiv0 : 0 < a / (k + 1 : ℝ) := div_pos ha0 hk
      have hdiva : a / (k + 1 : ℝ) ≤ a := by
        calc a / (k + 1 : ℝ) ≤ a / 1 := div_le_div_of_nonneg_left ha0.le zero_lt_one (by linarith)
          _ = a := div_one a
      exact ⟨by linarith, by linarith⟩
    have hv_tendsto : Filter.Tendsto v Filter.atTop (nhdsWithin (min 1 c) (Icc 0 (min 1 c))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun k ↦ ⟨(hv_mem k).1.le, (hv_mem k).2.le⟩⟩
      have hsub := (tendsto_const_nhds (x := min 1 c)).sub
        ((tendsto_const_nhds (x := a)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      simpa [v] using hsub
    have h1 : Filter.Tendsto (g ∘ v) Filter.atTop (𝓝 (g (min 1 c))) :=
      (hg_cont (min 1 c) ⟨hmin.le, le_rfl⟩).tendsto.comp hv_tendsto
    have h2 : Filter.Tendsto (g ∘ v) Filter.atTop (𝓝 (g a)) :=
      tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ (hg_oo (v k) (hv_mem k)).symm)
    exact tendsto_nhds_unique h1 h2
  have hg_all : ∀ r ∈ Icc 0 (min 1 c), g r = g a := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · exact hg0
    · rcases eq_or_lt_of_le hr.2 with rfl | hr1
      · exact hg1
      · exact hg_oo r ⟨hr0, hr1⟩
  change g s = g (min 1 c)
  rw [hg_all s hs, hg1]

/-- **Characteristic transport (exit region $\sigma + t \ge 1$):** under mere $C^0$ assumptions on
`(G, F)`, the backstepping target state $\bar{w} = \mathcal{T}_k w$ vanishes identically whenever
$\sigma \in [0, 1]$, $t \ge 0$, and $1 \le \sigma + t$. -/
theorem backsteppingTransform_eq_zero_of_one_le_add {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {w₀ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsNormalizedHyperbolicSol G F w₀ (backsteppingFeedbackBdry (backsteppingKernel G F) w) w)
    {σ t : ℝ} (hσ : σ ∈ Icc 0 1) (_ht : 0 ≤ t) (hsum : 1 ≤ σ + t) :
    backsteppingTransform (backsteppingKernel G F) w σ t = 0 := by
  set c : ℝ := σ + t
  have hc : 0 < c := by linarith
  have hmin : min 1 c = 1 := min_eq_left hsum
  have hconst := backsteppingTransform_const_on_char hG hF hw hc ⟨hσ.1, by simp [c, hmin, hσ.2]⟩
  rw [hmin] at hconst
  have heq : backsteppingTransform (backsteppingKernel G F) w σ t =
      backsteppingTransform (backsteppingKernel G F) w 1 (c - 1) := by
    simpa [c] using hconst
  have hc1 : c - 1 ∈ Ici (0 : ℝ) := by
    change 0 ≤ c - 1
    dsimp [c]; linarith [hsum]
  rw [heq, backsteppingTransform_apply, hw.2.2.2.1 (c - 1) hc1,
    backsteppingFeedbackBdry_apply, sub_self]

/-- **Characteristic transport (initial region $\sigma + t \le 1$):** under mere $C^0$ assumptions
on `(G, F)`, $\bar{w}(\sigma, t) = \bar{w}(\sigma + t, 0)$ whenever $\sigma \in [0, 1]$, $t \ge 0$,
and $\sigma + t \le 1$. -/
theorem backsteppingTransform_eq_init_of_add_le_one {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {w₀ bdry : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsNormalizedHyperbolicSol G F w₀ bdry w)
    {σ t : ℝ} (hσ : σ ∈ Icc 0 1) (ht : 0 ≤ t) (hsum : σ + t ≤ 1) :
    backsteppingTransform (backsteppingKernel G F) w σ t =
      backsteppingTransform (backsteppingKernel G F) w (σ + t) 0 := by
  rcases eq_or_lt_of_le (show 0 ≤ σ + t by linarith [hσ.1]) with hc0 | hc
  · have hσ0 : σ = 0 := by linarith [hσ.1]
    have ht0 : t = 0 := by linarith
    simp [hσ0, ht0]
  · have hmin : min 1 (σ + t) = σ + t := min_eq_right hsum
    have hconst := backsteppingTransform_const_on_char hG hF hw hc
      ⟨hσ.1, by simp [hmin, ht]⟩
    rw [hmin] at hconst
    simpa [sub_self] using hconst

private lemma eq_zero_of_backsteppingTransform_eq_zero {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hzero : ∀ σ ∈ Icc 0 1, u σ - ∫ y in (0 : ℝ)..σ, backsteppingKernel G F (σ, y) * u y = 0) :
    ∀ σ ∈ Icc 0 1, u σ = 0 := by
  let k_ext : ℝ → ℝ → ℝ := fun σ y ↦ backsteppingKernel G F (retractTriangle (σ, y))
  have hk_cont : Continuous (Function.uncurry k_ext) :=
    (continuousOn_backsteppingKernel hG hF).comp_continuous continuous_retractTriangle
      retractTriangle_mem
  let K : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun σ y ↦ k_ext σ y • ContinuousLinearMap.id ℝ ℝ
  have hK : ContinuousOn K.uncurry (Icc 0 1 ×ˢ Icc 0 1) :=
    (hk_cont.smul continuous_const).continuousOn
  have hsol_u : IsVolterraSecondKindSolutionOn K 0 1 0 u := by
    refine ⟨hu, fun σ hσ ↦ ?_⟩
    rw [volterraOp_apply]
    have heq : (∫ y in (0 : ℝ)..σ, K σ y (u y)) =
        ∫ y in (0 : ℝ)..σ, backsteppingKernel G F (σ, y) * u y := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hσ.1] at hy
      simp [K, k_ext, retractTriangle_of_mem (show (σ, y) ∈ backsteppingTriangle from
        ⟨hy.1, hy.2, hσ.2⟩)]
    simpa [heq] using hzero σ hσ
  have hsol_0 : IsVolterraSecondKindSolutionOn K 0 1 0 0 :=
    ⟨continuousOn_const, fun σ _ ↦ by simp [volterraOp_zero_right]⟩
  exact fun σ hσ ↦ hsol_u.eqOn hK hsol_0 hσ

/-- **Finite-time closed-loop stabilization:** under mere $C^0$ assumptions on `(G, F)`, every
normalized hyperbolic solution with backstepping boundary feedback
`backsteppingFeedbackBdry (backsteppingKernel G F) w` satisfies $w(\sigma, t) = 0$ for all
$\sigma \in [0, 1]$ and all $t \ge 1$. -/
theorem finiteTimeStabilization_of_isNormalizedHyperbolicSol {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {w₀ : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw : IsNormalizedHyperbolicSol G F w₀ (backsteppingFeedbackBdry (backsteppingKernel G F) w) w)
    {σ t : ℝ} (hσ : σ ∈ Icc 0 1) (ht : 1 ≤ t) :
    w σ t = 0 := by
  have ht0 : 0 ≤ t := by linarith
  have hu : ContinuousOn (fun y ↦ w y t) (Icc 0 1) :=
    hw.1.comp (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦ ⟨hy, ht0⟩
  exact eq_zero_of_backsteppingTransform_eq_zero hG hF hu
    (fun s hs ↦ backsteppingTransform_eq_zero_of_one_le_add hG hF hw hs ht0 (by linarith [hs.1]))
    σ hσ

private lemma isNormalizedHyperbolicSol_sub {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {w₀₁ w₀₂ : ℝ → ℝ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁ : IsNormalizedHyperbolicSol G F w₀₁
      (backsteppingFeedbackBdry (backsteppingKernel G F) w₁) w₁)
    (hw₂ : IsNormalizedHyperbolicSol G F w₀₂
      (backsteppingFeedbackBdry (backsteppingKernel G F) w₂) w₂)
    (h0 : EqOn w₀₁ w₀₂ (Icc 0 1)) :
    IsNormalizedHyperbolicSol G F 0
      (backsteppingFeedbackBdry (backsteppingKernel G F) (fun σ t ↦ w₁ σ t - w₂ σ t))
      (fun σ t ↦ w₁ σ t - w₂ σ t) := by
  let U : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioi 0
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioi
  refine ⟨hw₁.1.sub hw₂.1, hw₁.2.1.sub hw₂.2.1, ?_, ?_, ?_⟩
  · intro σ hσ t ht
    have hd1 : DifferentiableAt ℝ (Function.uncurry w₁) (σ, t) :=
      (hw₁.2.1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds ⟨hσ, ht⟩)
    have hd2 : DifferentiableAt ℝ (Function.uncurry w₂) (σ, t) :=
      (hw₂.2.1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds ⟨hσ, ht⟩)
    have hdt1 := (hd1.hasFDerivAt.comp t
      ((hasDerivAt_const t σ).prodMk (hasDerivAt_id' t)).hasFDerivAt).differentiableAt
    have hdt2 := (hd2.hasFDerivAt.comp t
      ((hasDerivAt_const t σ).prodMk (hasDerivAt_id' t)).hasFDerivAt).differentiableAt
    have hdx1 := (hd1.hasFDerivAt.comp σ
      ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ t)).hasFDerivAt).differentiableAt
    have hdx2 := (hd2.hasFDerivAt.comp σ
      ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ t)).hasFDerivAt).differentiableAt
    have hint1 : IntervalIntegrable (fun y ↦ F σ y * w₁ y t) volume 0 σ :=
      ((hF.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y (hy : y ∈ Icc 0 σ) ↦ ⟨hy.1, hy.2, hσ.2.le⟩)).mul
        (hw₁.1.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun y (hy : y ∈ Icc 0 σ) ↦ ⟨⟨hy.1, hy.2.trans hσ.2.le⟩, ht.le⟩)))
        |>.intervalIntegrable_of_Icc hσ.1.le
    have hint2 : IntervalIntegrable (fun y ↦ F σ y * w₂ y t) volume 0 σ :=
      ((hF.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y (hy : y ∈ Icc 0 σ) ↦ ⟨hy.1, hy.2, hσ.2.le⟩)).mul
        (hw₂.1.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun y (hy : y ∈ Icc 0 σ) ↦ ⟨⟨hy.1, hy.2.trans hσ.2.le⟩, ht.le⟩)))
        |>.intervalIntegrable_of_Icc hσ.1.le
    have hdt1' : DifferentiableAt ℝ (fun τ ↦ w₁ σ τ) t := hdt1
    have hdt2' : DifferentiableAt ℝ (fun τ ↦ w₂ σ τ) t := hdt2
    have hdx1' : DifferentiableAt ℝ (fun y ↦ w₁ y t) σ := hdx1
    have hdx2' : DifferentiableAt ℝ (fun y ↦ w₂ y t) σ := hdx2
    rw [show (fun τ ↦ w₁ σ τ - w₂ σ τ) = (fun τ ↦ w₁ σ τ) - (fun τ ↦ w₂ σ τ) from rfl,
      deriv_sub hdt1' hdt2',
      show (fun y ↦ w₁ y t - w₂ y t) = (fun y ↦ w₁ y t) - (fun y ↦ w₂ y t) from rfl,
      deriv_sub hdx1' hdx2', hw₁.2.2.1 σ hσ t ht, hw₂.2.2.1 σ hσ t ht]
    have hsub_int : (∫ y in (0 : ℝ)..σ, F σ y * (w₁ y t - w₂ y t)) =
        (∫ y in (0 : ℝ)..σ, F σ y * w₁ y t) - ∫ y in (0 : ℝ)..σ, F σ y * w₂ y t := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [hsub_int]; ring
  · intro t ht
    change w₁ 1 t - w₂ 1 t =
      backsteppingFeedbackBdry (backsteppingKernel G F) (fun σ t ↦ w₁ σ t - w₂ σ t) t
    rw [hw₁.2.2.2.1 t ht, hw₂.2.2.2.1 t ht, backsteppingFeedbackBdry_apply,
      backsteppingFeedbackBdry_apply, backsteppingFeedbackBdry_apply]
    have hk_cont : ContinuousOn (fun y ↦ backsteppingKernel G F (1, y)) (Icc 0 1) :=
      (continuousOn_backsteppingKernel hG hF).comp
        (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hy.1, hy.2, le_rfl⟩
    have hc1 : ContinuousOn (fun y ↦ backsteppingKernel G F (1, y) * w₁ y t) (Icc 0 1) :=
      hk_cont.mul (hw₁.1.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨hy, ht⟩)
    have hc2 : ContinuousOn (fun y ↦ backsteppingKernel G F (1, y) * w₂ y t) (Icc 0 1) :=
      hk_cont.mul (hw₂.1.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨hy, ht⟩)
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc zero_le_one)
      (hc2.intervalIntegrable_of_Icc zero_le_one)]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  · intro σ hσ
    simp [hw₁.2.2.2.2 σ hσ, hw₂.2.2.2.2 σ hσ, h0 hσ]

/-- **Closed-loop uniqueness:** under mere $C^0$ assumptions on `(G, F)`, any two normalized
hyperbolic solutions under backstepping boundary feedback `backsteppingFeedbackBdry` whose initial
data agree on `[0, 1]` coincide on `[0, 1] × [0, ∞)`. -/
theorem isNormalizedHyperbolicSol_eqOn_of_eqOn {G : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hG : ContinuousOn G (Icc 0 1))
    (hF : ContinuousOn (Function.uncurry F) backsteppingTriangle)
    {w₀₁ w₀₂ : ℝ → ℝ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁ : IsNormalizedHyperbolicSol G F w₀₁
      (backsteppingFeedbackBdry (backsteppingKernel G F) w₁) w₁)
    (hw₂ : IsNormalizedHyperbolicSol G F w₀₂
      (backsteppingFeedbackBdry (backsteppingKernel G F) w₂) w₂)
    (h0 : EqOn w₀₁ w₀₂ (Icc 0 1)) :
    EqOn (Function.uncurry w₁) (Function.uncurry w₂) (Icc 0 1 ×ˢ Ici 0) := by
  have hd := isNormalizedHyperbolicSol_sub hG hF hw₁ hw₂ h0
  intro p hp
  have hd0 : ∀ s ∈ Icc 0 1, ∀ t ∈ Ici 0, w₁ s t - w₂ s t = 0 := by
    intro s hs t ht
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    refine eq_zero_of_backsteppingTransform_eq_zero hG hF
      (hd.1.comp (continuous_id.prodMk continuous_const).continuousOn fun y hy ↦ ⟨hy, ht⟩)
      (fun r hr ↦ ?_) s hs
    change backsteppingTransform (backsteppingKernel G F) (fun σ t ↦ w₁ σ t - w₂ σ t) r t = 0
    by_cases hsum : 1 ≤ r + t
    · exact backsteppingTransform_eq_zero_of_one_le_add hG hF hd hr ht0 hsum
    · have hle : r + t ≤ 1 := (not_le.mp hsum).le
      rw [backsteppingTransform_eq_init_of_add_le_one hG hF hd hr ht0 hle,
        backsteppingTransform_apply]
      have h0_sub : ∀ y ∈ uIcc 0 (r + t), w₁ y 0 - w₂ y 0 = 0 := fun y hy ↦ by
        rw [uIcc_of_le (by linarith [hr.1, ht0])] at hy
        exact hd.2.2.2.2 y ⟨hy.1, hy.2.trans hle⟩
      have hzero_fn : EqOn (fun y ↦ backsteppingKernel G F (r + t, y) * (w₁ y 0 - w₂ y 0))
          (fun _ ↦ (0 : ℝ)) (uIcc 0 (r + t)) := fun y hy ↦ by simp [h0_sub y hy]
      have hint0 : (∫ y in (0 : ℝ)..(r + t),
            backsteppingKernel G F (r + t, y) * (w₁ y 0 - w₂ y 0)) = 0 := by
        rw [intervalIntegral.integral_congr hzero_fn, intervalIntegral.integral_zero]
      have hinit := hd.2.2.2.2 (r + t) ⟨by linarith [hr.1, ht0], hle⟩
      simp only [Pi.zero_apply] at hinit
      change w₁ (r + t) 0 - w₂ (r + t) 0 -
        (∫ y in (0 : ℝ)..(r + t), backsteppingKernel G F (r + t, y) * (w₁ y 0 - w₂ y 0)) = 0
      rw [hinit, hint0, sub_zero]
  exact sub_eq_zero.mp (hd0 p.1 hp.1 p.2 hp.2)

end ForwardStabilization

/-! ### 6. Explicit Constant and Exponential Witnesses -/

section Witnesses

/-- For `(G, F) = (0, 0)`, the characteristic backstepping kernel vanishes identically on
`ℝ × ℝ`. -/
theorem backsteppingCharKernel_zero_zero (q : ℝ × ℝ) :
    backsteppingCharKernel 0 0 q = 0 := by
  by_cases hq : q ∈ backsteppingCharSimplex
  · have h0 : IsBacksteppingCharKernelSol 0 0 0 :=
      ⟨continuousOn_const, fun p _ ↦ by simp [backsteppingCharOp_apply]⟩
    exact (isBacksteppingCharKernelSol_backsteppingCharKernel continuousOn_const
      continuousOn_const).eqOn continuousOn_const continuousOn_const h0 hq
  · exact backsteppingCharKernel_eq_zero_of_not_mem 0 0 hq

/-- For `(G, F) = (0, 0)`, the triangular backstepping kernel vanishes identically on `ℝ × ℝ`. -/
@[grind =]
theorem backsteppingKernel_zero_zero (p : ℝ × ℝ) :
    backsteppingKernel 0 0 p = 0 := by
  rw [backsteppingKernel_apply, backsteppingCharKernel_zero_zero]

/-- Explicit stabilized $C^1$ profile $w(\sigma, t) = \max(0, 1 - (\sigma + t))^2$ for the
`(0, 0)`-transport problem with initial datum $w_0(\sigma) = (1 - \sigma)^2$. -/
@[expose] def zeroWitnessSol (σ t : ℝ) : ℝ :=
  (max 0 (1 - (σ + t))) ^ 2

private lemma hasDerivAt_sq_max_zero_one_sub (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max 0 (1 - x)) ^ 2) (-2 * max 0 (1 - u)) u := by
  rcases lt_trichotomy u 1 with hu | rfl | hu
  · have hev : ∀ᶠ x in 𝓝 u, (max 0 (1 - x)) ^ 2 = (1 - x) ^ 2 := by
      filter_upwards [Iio_mem_nhds hu] with x hx
      rw [max_eq_right (sub_nonneg.mpr hx.le)]
    have hd : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - u)) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      simpa [mul_comm] using (h1.fun_pow 2).congr_deriv (by ring)
    simpa [max_eq_right (sub_nonneg.mpr hu.le)] using hd.congr_of_eventuallyEq hev
  · rw [sub_self, max_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds 0 hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hmax : (max 0 (1 - (1 + h))) ^ 2 ≤ |h| ^ 2 := by
      have h1 : max 0 (1 - (1 + h)) ≤ |h| := by
        rw [show 1 - (1 + h) = -h by ring]
        exact max_le (abs_nonneg h) (neg_le_abs h)
      have h2 : 0 ≤ max 0 (1 - (1 + h)) := le_max_left _ _
      nlinarith
    calc ‖(max 0 (1 - (1 + h))) ^ 2 - (max 0 (1 - 1)) ^ 2 - h • (0 : ℝ)‖
        = (max 0 (1 - (1 + h))) ^ 2 := by simp
      _ ≤ |h| * |h| := by simpa [sq] using hmax
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
      _ = c * ‖h‖ := by rw [Real.norm_eq_abs]
  · have hev : ∀ᶠ x in 𝓝 u, (max 0 (1 - x)) ^ 2 = 0 := by
      filter_upwards [Ioi_mem_nhds hu] with x hx
      rw [max_eq_left (sub_nonpos.mpr hx.le), sq_eq_zero_iff]
    simpa [max_eq_left (sub_nonpos.mpr hu.le)] using
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

/-- `zeroWitnessSol` is a normalized hyperbolic solution for `(G, F) = (0, 0)` under backstepping
boundary feedback `backsteppingFeedbackBdry (backsteppingKernel 0 0) zeroWitnessSol` and initial
datum $w_0(\sigma) = (1 - \sigma)^2$. -/
theorem isNormalizedHyperbolicSol_zero_witness :
    IsNormalizedHyperbolicSol 0 0 (fun σ ↦ (1 - σ) ^ 2)
      (backsteppingFeedbackBdry (backsteppingKernel 0 0) zeroWitnessSol) zeroWitnessSol := by
  let ψ : ℝ → ℝ := fun u ↦ (max 0 (1 - u)) ^ 2
  have hψ_diff : ∀ u, HasDerivAt ψ (-2 * max 0 (1 - u)) u := hasDerivAt_sq_max_zero_one_sub
  have hψ_c1 : ContDiff ℝ 1 ψ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun u ↦ (hψ_diff u).differentiableAt, ?_⟩
    have hder : deriv ψ = fun u ↦ -2 * max 0 (1 - u) := funext fun u ↦ (hψ_diff u).deriv
    rw [hder]
    fun_prop
  have hsol_c1 : ContDiff ℝ 1 (Function.uncurry zeroWitnessSol) :=
    hψ_c1.comp (contDiff_fst.add contDiff_snd)
  refine ⟨hsol_c1.continuous.continuousOn, hsol_c1.contDiffOn, ?_, ?_, ?_⟩
  · intro σ _ t _
    have ha1 : HasDerivAt (fun τ : ℝ ↦ σ + τ) 1 t := by
      simpa using (hasDerivAt_const t σ).fun_add (hasDerivAt_id t)
    have ha2 : HasDerivAt (fun y : ℝ ↦ y + t) 1 σ := by
      simpa using (hasDerivAt_id σ).fun_add (hasDerivAt_const σ t)
    have hdt : HasDerivAt (fun τ ↦ zeroWitnessSol σ τ) (-2 * max 0 (1 - (σ + t)) * 1) t :=
      (hψ_diff (σ + t)).comp t ha1
    have hdx0 := (hψ_diff (σ + t)).comp σ ha2
    have hdx : HasDerivAt (fun y ↦ zeroWitnessSol y t) (-2 * max 0 (1 - (σ + t)) * 1) σ := hdx0
    simp [hdt.deriv, hdx.deriv]
  · intro t ht
    have ht0 : (0 : ℝ) ≤ t := Set.mem_Ici.mp ht
    rw [backsteppingFeedbackBdry_apply]
    simp only [zeroWitnessSol, backsteppingKernel_zero_zero, zero_mul,
      intervalIntegral.integral_zero]
    rw [max_eq_left (by linarith)]; ring
  · intro σ hσ
    simp [zeroWitnessSol, max_eq_right (sub_nonneg.mpr hσ.2)]

/-- `zeroWitnessSol` vanishes identically for all $\sigma \in [0, 1]$ and $t \ge 1$. -/
theorem finiteTimeStabilization_zero_witness {σ t : ℝ} (hσ : σ ∈ Icc 0 1) (ht : 1 ≤ t) :
    zeroWitnessSol σ t = 0 :=
  finiteTimeStabilization_of_isNormalizedHyperbolicSol continuousOn_const continuousOn_const
    isNormalizedHyperbolicSol_zero_witness hσ ht

/-- Before unit time ($t = 1/2 < 1$), `zeroWitnessSol` is genuinely nonzero at $\sigma = 0$. -/
theorem not_eq_zero_zero_witness_before_one : zeroWitnessSol 0 (1 / 2) ≠ 0 := by
  simp [zeroWitnessSol]; norm_num

/-- Sharpness witness: dropping the backstepping feedback boundary condition breaks both finite-time
stabilization and uniqueness for `(G, F) = (0, 0)`. -/
theorem not_isNormalizedHyperbolicSol_feedback_failure :
    (IsNormalizedHyperbolicSol 0 0 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ 1) ∧
        ¬ IsNormalizedHyperbolicSol 0 0 (fun _ ↦ 1)
          (backsteppingFeedbackBdry (backsteppingKernel 0 0) (fun _ _ ↦ 1)) (fun _ _ ↦ 1) ∧
        (1 : ℝ) ≠ 0) ∧
      (IsNormalizedHyperbolicSol 0 0 (fun σ ↦ (1 - σ) ^ 2) (fun t ↦ t ^ 2)
          (fun σ t ↦ (1 - (σ + t)) ^ 2) ∧
        (1 - ((1 / 2 : ℝ) + 1)) ^ 2 ≠ zeroWitnessSol (1 / 2) 1) := by
  refine ⟨⟨⟨continuousOn_const, contDiffOn_const, ?_, ?_, ?_⟩, ?_, one_ne_zero⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ t _; simp
  · intro _ _; rfl
  · intro _ _; rfl
  · intro h
    have h1 := h.2.2.2.1 0 le_rfl
    rw [backsteppingFeedbackBdry_apply] at h1
    simp only [backsteppingKernel_zero_zero, zero_mul, intervalIntegral.integral_zero] at h1
    norm_num at h1
  · exact ((continuous_const.sub (continuous_fst.add continuous_snd)).pow 2).continuousOn
  · exact ((contDiff_const.sub (contDiff_fst.add contDiff_snd)).pow 2).contDiffOn
  · intro σ _ t _
    have hi1 : HasDerivAt (fun τ ↦ 1 - (σ + τ)) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub
        ((hasDerivAt_const t σ).fun_add (hasDerivAt_id t))
    have hi2 : HasDerivAt (fun y ↦ 1 - (y + t)) (-1) σ := by
      simpa using (hasDerivAt_const σ (1 : ℝ)).fun_sub
        ((hasDerivAt_id σ).fun_add (hasDerivAt_const σ t))
    have hdt := hi1.fun_pow 2
    have hdx := hi2.fun_pow 2
    simp [hdt.deriv, hdx.deriv]
  · intro t _; ring
  · intro σ _; ring
  · rw [finiteTimeStabilization_zero_witness ⟨by norm_num, by norm_num⟩ le_rfl]; norm_num

/-- **Explicit exponential kernel witness:** for $F \equiv 0$ and $G(y) = \gamma e^{b y}$ with
$\gamma \ne 0$, the triangular backstepping kernel equals
$$
  k(\sigma, y) = -\gamma e^{(b + \gamma)(\sigma - y)}
  \qquad \bigl((\sigma, y) \in \mathcal{T}\bigr).
$$ -/
theorem backsteppingKernel_exp_zero {γ b : ℝ} (hγ : γ ≠ 0) {σ y : ℝ}
    (hp : (σ, y) ∈ backsteppingTriangle) :
    backsteppingKernel (fun s ↦ γ * Real.exp (b * s)) 0 (σ, y) =
      -γ * Real.exp ((b + γ) * (σ - y)) := by
  let G : ℝ → ℝ := fun s ↦ γ * Real.exp (b * s)
  let u : ℝ × ℝ → ℝ := fun q ↦ -γ * Real.exp ((b + γ) * q.1)
  have hG : ContinuousOn G (Icc 0 1) := (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).continuousOn
  have hu_sol : IsBacksteppingCharKernelSol G 0 u := by
    refine ⟨(continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst))).continuousOn, fun q _ ↦ ?_⟩
    rw [backsteppingCharOp_apply]
    have h2 : (∫ s in (0 : ℝ)..q.2,
          ((∫ ξ in s..(q.1 + s), u (q.1 + s - ξ, ξ) * (0 : ℝ → ℝ → ℝ) ξ s) -
            (0 : ℝ → ℝ → ℝ) (q.1 + s) s)) = 0 := by simp
    have hd : ∀ η : ℝ, HasDerivAt (fun t ↦ -Real.exp (-γ * t) / γ) (Real.exp (-γ * η)) η :=
      fun η ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ -γ * t) (-γ) η := by
          simpa using (hasDerivAt_id η).const_mul (-γ)
        refine (((Real.hasDerivAt_exp (-γ * η)).comp η hlin).neg.div_const γ).congr_deriv ?_
        field_simp [hγ]
    have hexp_int : (∫ η in (0 : ℝ)..q.1, Real.exp (-γ * η)) =
        (1 - Real.exp (-γ * q.1)) / γ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun η _ ↦ hd η)
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-γ * t)).intervalIntegrable 0 q.1)]
      simp; ring
    have hint_eq : (∫ η in (0 : ℝ)..q.1, u (q.1 - η, η) * G η) =
        (-γ ^ 2 * Real.exp ((b + γ) * q.1)) * ∫ η in (0 : ℝ)..q.1, Real.exp (-γ * η) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      dsimp [u, G]
      have he : Real.exp ((b + γ) * (q.1 - η)) * Real.exp (b * η) =
          Real.exp ((b + γ) * q.1) * Real.exp (-γ * η) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc (-γ * Real.exp ((b + γ) * (q.1 - η))) * (γ * Real.exp (b * η))
          = -γ ^ 2 * (Real.exp ((b + γ) * (q.1 - η)) * Real.exp (b * η)) := by ring
        _ = (-γ ^ 2 * Real.exp ((b + γ) * q.1)) * Real.exp (-γ * η) := by rw [he]; ring
    have he_add : Real.exp ((b + γ) * q.1) * Real.exp (-γ * q.1) = Real.exp (b * q.1) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2, add_zero, hint_eq, hexp_int]; symm; dsimp [u, G]
    calc (-γ ^ 2 * Real.exp ((b + γ) * q.1)) * ((1 - Real.exp (-γ * q.1)) / γ) -
          γ * Real.exp (b * q.1)
        = -γ * Real.exp ((b + γ) * q.1) +
            γ * (Real.exp ((b + γ) * q.1) * Real.exp (-γ * q.1)) - γ * Real.exp (b * q.1) := by
          field_simp [hγ]; ring
      _ = -γ * Real.exp ((b + γ) * q.1) := by rw [he_add]; ring
  have hchar := (isBacksteppingCharKernelSol_backsteppingCharKernel hG
    continuousOn_const).eqOn hG continuousOn_const hu_sol (mapsTo_backsteppingTriangleToChar hp)
  simpa [backsteppingKernel_apply, backsteppingTriangleToChar_apply, u] using hchar

end Witnesses

end BacksteppingKernel
