/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.RestartedFastGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.FirstOrder.PolyakLojasiewiczGrowth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polyak–Łojasiewicz Inequality, Growth Conditions, and Strong Quasar-Convexity

Coordinate-free first-order theory of the Polyak–Łojasiewicz (PL) gradient-dominance condition,
quadratic functional growth, quadratic gradient growth, and strong quasar-convexity on real inner
product spaces (with completeness assumed only where constructing limit minimizers).

## Main declarations

* `Optimization.SatisfiesPolyakLojasiewiczOn`, `Optimization.satisfiesPolyakLojasiewiczOn_def`,
  `Optimization.satisfiesPolyakLojasiewiczOn_iff`, `Optimization.SatisfiesPolyakLojasiewiczOn.pos`,
  `Optimization.SatisfiesPolyakLojasiewiczOn.bound`,
  `Optimization.SatisfiesPolyakLojasiewiczOn.mono_const`,
  `Optimization.SatisfiesPolyakLojasiewiczOn.mono_set`,
  `Optimization.SatisfiesPolyakLojasiewiczOn.le_of_hasLipschitzGrad`: the Polyak–Łojasiewicz
  condition `f x - fStar ≤ 1 / (2 * μp) * ‖g x‖ ^ 2`, monotonicity, and parameter bound `μp ≤ L`.
* `Optimization.HasQuadraticFunctionalGrowthOn`,
  `Optimization.hasQuadraticFunctionalGrowthOn_def`,
  `Optimization.hasQuadraticFunctionalGrowthOn_iff`,
  `Optimization.HasQuadraticFunctionalGrowthOn.pos`,
  `Optimization.HasQuadraticFunctionalGrowthOn.bound`,
  `Optimization.HasQuadraticFunctionalGrowthOn.mono_const`,
  `Optimization.HasQuadraticFunctionalGrowthOn.mono_set`,
  `Optimization.hasQuadraticFunctionalGrowthOn_of_hasQuadraticGrowthOn`: quadratic functional
  growth `μq / 2 * Metric.infDist x XStar ^ 2 ≤ f x - fStar` and bridge from canonical
  `PaperLib.Optimization.HasQuadraticGrowthOn`.
* `Optimization.HasQuadraticGradientGrowthOn`, `Optimization.hasQuadraticGradientGrowthOn_def`,
  `Optimization.hasQuadraticGradientGrowthOn_iff`,
  `Optimization.HasQuadraticGradientGrowthOn.pos`,
  `Optimization.HasQuadraticGradientGrowthOn.mono_const`,
  `Optimization.HasQuadraticGradientGrowthOn.mono_set`,
  `Optimization.HasQuadraticGradientGrowthOn.satisfiesPolyakLojasiewiczOn`: quadratic gradient
  growth with metric-projection attainment and its implication of the PL inequality with constant
  `μg ^ 2 / L`.
* `Optimization.IsStronglyQuasarConvexOn`, `Optimization.isStronglyQuasarConvexOn_def`,
  `Optimization.isStronglyQuasarConvexOn_iff`, `Optimization.IsStronglyQuasarConvexOn.mono_mu`,
  `Optimization.IsStronglyQuasarConvexOn.mono_set`,
  `Optimization.IsStronglyQuasarConvexOn.of_strongConvexOn`,
  `Optimization.IsStronglyQuasarConvexOn.satisfiesPolyakLojasiewiczOn`: `(γ, μs)`-strong
  quasar-convexity, embedding of `μs`-strong convexity at `γ = 1`, and implication of the PL
  inequality with constant `μs * γ ^ 2`.
* `Optimization.SatisfiesPolyakLojasiewiczOn.gradStep_sub_le`,
  `Optimization.SatisfiesPolyakLojasiewiczOn.hasQuadraticFunctionalGrowthOn`,
  `Optimization.SatisfiesPolyakLojasiewiczOn.nonempty_minimizers`: Polyak's linear descent step
  for `0 < t < 2 / L` and Karimi–Nutini–Schmidt's theorem that PL implies quadratic functional
  growth with the same constant `μp` on sublevel sets in Hilbert spaces.
* `Optimization.exists_nontrivial_satisfiesPolyakLojasiewiczOn_not_convex`,
  `Optimization.exists_quadraticFunctionalGrowth_not_polyakLojasiewicz`: non-convex PL witness on
  every nontrivial real inner product space and strict separation witness showing quadratic
  functional growth does not imply PL.

## References

* Hadi Abbaszadehpeivasti, Etienne de Klerk, Moslem Zamani, *Conditions for linear convergence
  of the gradient method for non-convex optimization*, arXiv:2204.00647 (2022) (source licensed
  under CC0 1.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Optimization

section NormedDefs

variable {E : Type*} [NormedAddCommGroup E]

/-! ### Polyak–Łojasiewicz inequality -/

/-- The Polyak–Łojasiewicz (PL) gradient-dominance condition with constant `μp > 0` on `X` relative
to reference value `fStar`: `f x - fStar ≤ 1 / (2 * μp) * ‖g x‖ ^ 2` for every `x ∈ X`. -/
@[expose] def SatisfiesPolyakLojasiewiczOn (μp : ℝ) (X : Set E) (f : E → ℝ) (g : E → E)
    (fStar : ℝ) : Prop :=
  0 < μp ∧ ∀ x ∈ X, f x - fStar ≤ 1 / (2 * μp) * ‖g x‖ ^ 2

/-- Definitional unfolding of `Optimization.SatisfiesPolyakLojasiewiczOn`. -/
theorem satisfiesPolyakLojasiewiczOn_def (μp : ℝ) (X : Set E) (f : E → ℝ) (g : E → E)
    (fStar : ℝ) :
    SatisfiesPolyakLojasiewiczOn μp X f g fStar =
      (0 < μp ∧ ∀ x ∈ X, f x - fStar ≤ 1 / (2 * μp) * ‖g x‖ ^ 2) := rfl

/-- Characterization of `Optimization.SatisfiesPolyakLojasiewiczOn`. -/
@[simp, grind =]
theorem satisfiesPolyakLojasiewiczOn_iff {μp : ℝ} {X : Set E} {f : E → ℝ} {g : E → E}
    {fStar : ℝ} :
    SatisfiesPolyakLojasiewiczOn μp X f g fStar ↔
      0 < μp ∧ ∀ x ∈ X, f x - fStar ≤ 1 / (2 * μp) * ‖g x‖ ^ 2 := Iff.rfl

namespace SatisfiesPolyakLojasiewiczOn

/-- Positivity of the Polyak–Łojasiewicz constant `μp`. -/
theorem pos {μp : ℝ} {X : Set E} {f : E → ℝ} {g : E → E} {fStar : ℝ}
    (h : SatisfiesPolyakLojasiewiczOn μp X f g fStar) : 0 < μp := h.1

/-- Pointwise gradient-dominance inequality `f x - fStar ≤ 1 / (2 * μp) * ‖g x‖ ^ 2`. -/
theorem bound {μp : ℝ} {X : Set E} {f : E → ℝ} {g : E → E} {fStar : ℝ}
    (h : SatisfiesPolyakLojasiewiczOn μp X f g fStar) {x : E} (hx : x ∈ X) :
    f x - fStar ≤ 1 / (2 * μp) * ‖g x‖ ^ 2 := h.2 x hx

/-- Monotonicity of `SatisfiesPolyakLojasiewiczOn` in the constant `0 < μp' ≤ μp`. -/
theorem mono_const {μp μp' : ℝ} {X : Set E} {f : E → ℝ} {g : E → E} {fStar : ℝ}
    (h : SatisfiesPolyakLojasiewiczOn μp X f g fStar) (hpos : 0 < μp') (hle : μp' ≤ μp) :
    SatisfiesPolyakLojasiewiczOn μp' X f g fStar := by
  refine ⟨hpos, fun x hx ↦ (h.bound hx).trans ?_⟩
  have hdiv : 1 / (2 * μp) ≤ 1 / (2 * μp') :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)

/-- Restriction of `SatisfiesPolyakLojasiewiczOn` to a subset `Y ⊆ X`. -/
theorem mono_set {μp : ℝ} {X Y : Set E} {f : E → ℝ} {g : E → E} {fStar : ℝ}
    (h : SatisfiesPolyakLojasiewiczOn μp X f g fStar) (hYX : Y ⊆ X) :
    SatisfiesPolyakLojasiewiczOn μp Y f g fStar :=
  ⟨h.pos, fun _ hx ↦ h.bound (hYX hx)⟩

end SatisfiesPolyakLojasiewiczOn

/-! ### Quadratic functional growth -/

/-- Quadratic functional growth with constant `μq > 0` on `X` relative to target set `XStar` and
value `fStar`: `μq / 2 * Metric.infDist x XStar ^ 2 ≤ f x - fStar` for every `x ∈ X`. -/
@[expose] def HasQuadraticFunctionalGrowthOn (μq : ℝ) (X XStar : Set E) (f : E → ℝ)
    (fStar : ℝ) : Prop :=
  0 < μq ∧ ∀ x ∈ X, μq / 2 * Metric.infDist x XStar ^ 2 ≤ f x - fStar

/-- Definitional unfolding of `Optimization.HasQuadraticFunctionalGrowthOn`. -/
theorem hasQuadraticFunctionalGrowthOn_def (μq : ℝ) (X XStar : Set E) (f : E → ℝ) (fStar : ℝ) :
    HasQuadraticFunctionalGrowthOn μq X XStar f fStar =
      (0 < μq ∧ ∀ x ∈ X, μq / 2 * Metric.infDist x XStar ^ 2 ≤ f x - fStar) := rfl

/-- Characterization of `Optimization.HasQuadraticFunctionalGrowthOn`. -/
@[simp, grind =]
theorem hasQuadraticFunctionalGrowthOn_iff {μq : ℝ} {X XStar : Set E} {f : E → ℝ} {fStar : ℝ} :
    HasQuadraticFunctionalGrowthOn μq X XStar f fStar ↔
      0 < μq ∧ ∀ x ∈ X, μq / 2 * Metric.infDist x XStar ^ 2 ≤ f x - fStar := Iff.rfl

namespace HasQuadraticFunctionalGrowthOn

/-- Positivity of the quadratic functional growth constant `μq`. -/
theorem pos {μq : ℝ} {X XStar : Set E} {f : E → ℝ} {fStar : ℝ}
    (h : HasQuadraticFunctionalGrowthOn μq X XStar f fStar) : 0 < μq := h.1

/-- Pointwise quadratic growth lower bound `μq / 2 * Metric.infDist x XStar ^ 2 ≤ f x - fStar`. -/
theorem bound {μq : ℝ} {X XStar : Set E} {f : E → ℝ} {fStar : ℝ}
    (h : HasQuadraticFunctionalGrowthOn μq X XStar f fStar) {x : E} (hx : x ∈ X) :
    μq / 2 * Metric.infDist x XStar ^ 2 ≤ f x - fStar := h.2 x hx

/-- Monotonicity of `HasQuadraticFunctionalGrowthOn` in the constant `0 < μq' ≤ μq`. -/
theorem mono_const {μq μq' : ℝ} {X XStar : Set E} {f : E → ℝ} {fStar : ℝ}
    (h : HasQuadraticFunctionalGrowthOn μq X XStar f fStar) (hpos : 0 < μq') (hle : μq' ≤ μq) :
    HasQuadraticFunctionalGrowthOn μq' X XStar f fStar := by
  refine ⟨hpos, fun x hx ↦ le_trans ?_ (h.bound hx)⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Restriction of `HasQuadraticFunctionalGrowthOn` to a subset `Y ⊆ X`. -/
theorem mono_set {μq : ℝ} {X Y XStar : Set E} {f : E → ℝ} {fStar : ℝ}
    (h : HasQuadraticFunctionalGrowthOn μq X XStar f fStar) (hYX : Y ⊆ X) :
    HasQuadraticFunctionalGrowthOn μq Y XStar f fStar :=
  ⟨h.pos, fun _ hx ↦ h.bound (hYX hx)⟩

end HasQuadraticFunctionalGrowthOn

/-- Canonical `PaperLib.Optimization.HasQuadraticGrowthOn f X μ` implies
`Optimization.HasQuadraticFunctionalGrowthOn μ X {z ∈ X | f z = sInf (f '' X)} f (sInf (f '' X))`.
-/
theorem hasQuadraticFunctionalGrowthOn_of_hasQuadraticGrowthOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {X : Set E} {μ : ℝ}
    (h : PaperLib.Optimization.HasQuadraticGrowthOn f X μ) :
    HasQuadraticFunctionalGrowthOn μ X {z ∈ X | f z = sInf (f '' X)} f (sInf (f '' X)) := by
  obtain ⟨x₀, hx₀⟩ := h.nonempty
  obtain ⟨xStar, hxStar_mem, hxStar_min, -⟩ := h.exists_isMinOn hx₀
  have hsInf : sInf (f '' X) = f xStar :=
    IsLeast.csInf_eq ⟨⟨xStar, hxStar_mem, rfl⟩,
      by rintro _ ⟨y, hy, rfl⟩; exact hxStar_min y hy⟩
  refine ⟨h.pos, fun x hx ↦ ?_⟩
  obtain ⟨xBar, hxBar_mem, hxBar_min, hqg⟩ := h.exists_isMinOn hx
  have hf_eq : f xBar = sInf (f '' X) :=
    hsInf.symm ▸ le_antisymm (hxBar_min xStar hxStar_mem) (hxStar_min xBar hxBar_mem)
  have hmem : xBar ∈ {z ∈ X | f z = sInf (f '' X)} := ⟨hxBar_mem, hf_eq⟩
  have hd_le : Metric.infDist x {z ∈ X | f z = sInf (f '' X)} ≤ ‖x - xBar‖ :=
    dist_eq_norm x xBar ▸ Metric.infDist_le_dist_of_mem hmem
  have hsq : Metric.infDist x {z ∈ X | f z = sInf (f '' X)} ^ 2 ≤ ‖x - xBar‖ ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg hd_le 2
  have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg h.pos.le zero_le_two)
  linarith

end NormedDefs

section InnerProductDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any domain containing a non-optimal point (`fStar < f x`), the Polyak–Łojasiewicz
constant `μp` cannot exceed the gradient Lipschitz constant `L`. -/
theorem SatisfiesPolyakLojasiewiczOn.le_of_hasLipschitzGrad {μp L : ℝ} {X : Set E} {f : E → ℝ}
    {g : E → E} {fStar : ℝ} (hpl : SatisfiesPolyakLojasiewiczOn μp X f g fStar)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    (hmin : ∀ x : E, fStar ≤ f x) (hne : ∃ x ∈ X, fStar < f x) :
    μp ≤ L := by
  rcases lt_or_ge 0 L with _ | hL_le
  · obtain ⟨x, hx, hfx⟩ := hne
    have h1 : f x - fStar ≤ 1 / (2 * μp) * ‖g x‖ ^ 2 := hpl.bound hx
    have h2 : ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) :=
      norm_grad_sq_le_two_mul_sub_of_lowerBound hsmooth hmin x
    have hμ : 0 < μp := hpl.pos
    have hmul : 2 * μp * (f x - fStar) ≤ 2 * L * (f x - fStar) := by
      have h1' : 2 * μp * (f x - fStar) ≤ 2 * μp * (1 / (2 * μp) * ‖g x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have hcancel : 2 * μp * (1 / (2 * μp) * ‖g x‖ ^ 2) = ‖g x‖ ^ 2 := by field_simp
      linarith
    have hgap : 0 < 2 * (f x - fStar) := by linarith
    nlinarith
  · exact absurd hL hL_le.not_gt

/-! ### Quadratic gradient growth -/

/-- Quadratic gradient growth with constant `μg > 0` on `X` relative to `XStar`: every `x ∈ X`
admits a nearest point `xStar ∈ XStar` (`dist x xStar = Metric.infDist x XStar`) satisfying
`μg * Metric.infDist x XStar ^ 2 ≤ ⟪g x, x - xStar⟫_ℝ`. -/
@[expose] def HasQuadraticGradientGrowthOn (μg : ℝ) (X XStar : Set E) (g : E → E) : Prop :=
  0 < μg ∧ ∀ x ∈ X, ∃ xStar ∈ XStar,
    dist x xStar = Metric.infDist x XStar ∧ μg * Metric.infDist x XStar ^ 2 ≤ ⟪g x, x - xStar⟫_ℝ

/-- Definitional unfolding of `Optimization.HasQuadraticGradientGrowthOn`. -/
theorem hasQuadraticGradientGrowthOn_def (μg : ℝ) (X XStar : Set E) (g : E → E) :
    HasQuadraticGradientGrowthOn μg X XStar g =
      (0 < μg ∧ ∀ x ∈ X, ∃ xStar ∈ XStar,
        dist x xStar = Metric.infDist x XStar ∧
          μg * Metric.infDist x XStar ^ 2 ≤ ⟪g x, x - xStar⟫_ℝ) := rfl

/-- Characterization of `Optimization.HasQuadraticGradientGrowthOn`. -/
@[simp, grind =]
theorem hasQuadraticGradientGrowthOn_iff {μg : ℝ} {X XStar : Set E} {g : E → E} :
    HasQuadraticGradientGrowthOn μg X XStar g ↔
      0 < μg ∧ ∀ x ∈ X, ∃ xStar ∈ XStar,
        dist x xStar = Metric.infDist x XStar ∧
          μg * Metric.infDist x XStar ^ 2 ≤ ⟪g x, x - xStar⟫_ℝ := Iff.rfl

namespace HasQuadraticGradientGrowthOn

/-- Positivity of the quadratic gradient growth constant `μg`. -/
theorem pos {μg : ℝ} {X XStar : Set E} {g : E → E}
    (h : HasQuadraticGradientGrowthOn μg X XStar g) : 0 < μg := h.1

/-- Monotonicity of `HasQuadraticGradientGrowthOn` in the constant `0 < μg' ≤ μg`. -/
theorem mono_const {μg μg' : ℝ} {X XStar : Set E} {g : E → E}
    (h : HasQuadraticGradientGrowthOn μg X XStar g) (hpos : 0 < μg') (hle : μg' ≤ μg) :
    HasQuadraticGradientGrowthOn μg' X XStar g := by
  refine ⟨hpos, fun x hx ↦ ?_⟩
  obtain ⟨xStar, hxStar, hdist, hbound⟩ := h.2 x hx
  refine ⟨xStar, hxStar, hdist, le_trans ?_ hbound⟩
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Restriction of `HasQuadraticGradientGrowthOn` to a subset `Y ⊆ X`. -/
theorem mono_set {μg : ℝ} {X Y XStar : Set E} {g : E → E}
    (h : HasQuadraticGradientGrowthOn μg X XStar g) (hYX : Y ⊆ X) :
    HasQuadraticGradientGrowthOn μg Y XStar g :=
  ⟨h.pos, fun x hx ↦ h.2 x (hYX hx)⟩

/-- Under `L`-smoothness (`L > 0`), quadratic gradient growth with constant `μg` implies the
Polyak–Łojasiewicz inequality with constant `μg ^ 2 / L`. -/
theorem satisfiesPolyakLojasiewiczOn {μg L : ℝ} {X XStar : Set E} {f : E → ℝ} {g : E → E}
    {fStar : ℝ} (hqg : HasQuadraticGradientGrowthOn μg X XStar g)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    (hmin : ∀ xStar ∈ XStar, IsMinOn f Set.univ xStar ∧ f xStar = fStar) :
    SatisfiesPolyakLojasiewiczOn (μg ^ 2 / L) X f g fStar := by
  have hμg : 0 < μg := hqg.pos
  have hconst : 0 < μg ^ 2 / L := div_pos (sq_pos_of_pos hμg) hL
  refine ⟨hconst, fun x hx ↦ ?_⟩
  obtain ⟨xStar, hxStar, hdist, hbound⟩ := hqg.2 x hx
  have hcs : ⟪g x, x - xStar⟫_ℝ ≤ ‖g x‖ * Metric.infDist x XStar := by
    calc
      ⟪g x, x - xStar⟫_ℝ ≤ ‖g x‖ * ‖x - xStar‖ := real_inner_le_norm (g x) (x - xStar)
      _ = ‖g x‖ * dist x xStar := by rw [dist_eq_norm]
      _ = ‖g x‖ * Metric.infDist x XStar := by rw [hdist]
  have hsub : f x - fStar ≤ L / 2 * Metric.infDist x XStar ^ 2 := by
    have hupper := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin (hmin xStar hxStar).1 x
    rw [(hmin xStar hxStar).2, ← dist_eq_norm, hdist] at hupper
    exact hupper
  rcases (Metric.infDist_nonneg (x := x) (s := XStar)).eq_or_lt with hd0 | hdpos
  · have hzero : Metric.infDist x XStar = 0 := hd0.symm
    rw [hzero, sq, mul_zero, mul_zero] at hsub
    exact hsub.trans (mul_nonneg (one_div_nonneg.2 (by linarith)) (sq_nonneg _))
  · have hlin : μg * Metric.infDist x XStar ≤ ‖g x‖ := by
      have hsq : (μg * Metric.infDist x XStar) * Metric.infDist x XStar ≤
          ‖g x‖ * Metric.infDist x XStar := by
        calc
          (μg * Metric.infDist x XStar) * Metric.infDist x XStar =
              μg * Metric.infDist x XStar ^ 2 := by ring
          _ ≤ ⟪g x, x - xStar⟫_ℝ := hbound
          _ ≤ ‖g x‖ * Metric.infDist x XStar := hcs
      exact le_of_mul_le_mul_right hsq hdpos
    have hsq2 : μg ^ 2 * Metric.infDist x XStar ^ 2 ≤ ‖g x‖ ^ 2 := by
      have hmul := mul_self_le_mul_self (mul_nonneg hμg.le hdpos.le) hlin
      linarith [show (μg * Metric.infDist x XStar) * (μg * Metric.infDist x XStar) =
        μg ^ 2 * Metric.infDist x XStar ^ 2 by ring,
        show ‖g x‖ * ‖g x‖ = ‖g x‖ ^ 2 by ring]
    have hcoeff :
        1 / (2 * (μg ^ 2 / L)) * (μg ^ 2 * Metric.infDist x XStar ^ 2) =
          L / 2 * Metric.infDist x XStar ^ 2 := by
      field_simp
    calc
      f x - fStar ≤ L / 2 * Metric.infDist x XStar ^ 2 := hsub
      _ = 1 / (2 * (μg ^ 2 / L)) * (μg ^ 2 * Metric.infDist x XStar ^ 2) := hcoeff.symm
      _ ≤ 1 / (2 * (μg ^ 2 / L)) * ‖g x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq2 (one_div_nonneg.2 (by linarith))

end HasQuadraticGradientGrowthOn

/-! ### Strong quasar-convexity -/

/-- `(γ, μs)`-strong quasar-convexity of `(f, g)` on `X` relative to `xStar`: `0 < γ ≤ 1`,
`0 ≤ μs`, and `f x + (1 / γ) * ⟪g x, xStar - x⟫_ℝ + (μs / 2) * ‖xStar - x‖ ^ 2 ≤ f xStar` for all
`x ∈ X`. -/
@[expose] def IsStronglyQuasarConvexOn (γ μs : ℝ) (X : Set E) (xStar : E) (f : E → ℝ)
    (g : E → E) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ 0 ≤ μs ∧
    ∀ x ∈ X, f x + (1 / γ) * ⟪g x, xStar - x⟫_ℝ + (μs / 2) * ‖xStar - x‖ ^ 2 ≤ f xStar

/-- Definitional unfolding of `Optimization.IsStronglyQuasarConvexOn`. -/
theorem isStronglyQuasarConvexOn_def (γ μs : ℝ) (X : Set E) (xStar : E) (f : E → ℝ)
    (g : E → E) :
    IsStronglyQuasarConvexOn γ μs X xStar f g =
      (0 < γ ∧ γ ≤ 1 ∧ 0 ≤ μs ∧
        ∀ x ∈ X,
          f x + (1 / γ) * ⟪g x, xStar - x⟫_ℝ + (μs / 2) * ‖xStar - x‖ ^ 2 ≤ f xStar) := rfl

/-- Characterization of `Optimization.IsStronglyQuasarConvexOn`. -/
@[simp, grind =]
theorem isStronglyQuasarConvexOn_iff {γ μs : ℝ} {X : Set E} {xStar : E} {f : E → ℝ}
    {g : E → E} :
    IsStronglyQuasarConvexOn γ μs X xStar f g ↔
      0 < γ ∧ γ ≤ 1 ∧ 0 ≤ μs ∧
        ∀ x ∈ X,
          f x + (1 / γ) * ⟪g x, xStar - x⟫_ℝ + (μs / 2) * ‖xStar - x‖ ^ 2 ≤ f xStar := Iff.rfl

namespace IsStronglyQuasarConvexOn

/-- Monotonicity of `IsStronglyQuasarConvexOn` in the strong-quasar-convexity modulus
`0 ≤ μs' ≤ μs`. -/
theorem mono_mu {γ μs μs' : ℝ} {X : Set E} {xStar : E} {f : E → ℝ} {g : E → E}
    (h : IsStronglyQuasarConvexOn γ μs X xStar f g) (hnonneg : 0 ≤ μs') (hle : μs' ≤ μs) :
    IsStronglyQuasarConvexOn γ μs' X xStar f g := by
  refine ⟨h.1, h.2.1, hnonneg, fun x hx ↦ le_trans ?_ (h.2.2.2 x hx)⟩
  have hterm : μs' / 2 * ‖xStar - x‖ ^ 2 ≤ μs / 2 * ‖xStar - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- Restriction of `IsStronglyQuasarConvexOn` to a subset `Y ⊆ X`. -/
theorem mono_set {γ μs : ℝ} {X Y : Set E} {xStar : E} {f : E → ℝ} {g : E → E}
    (h : IsStronglyQuasarConvexOn γ μs X xStar f g) (hYX : Y ⊆ X) :
    IsStronglyQuasarConvexOn γ μs Y xStar f g :=
  ⟨h.1, h.2.1, h.2.2.1, fun x hx ↦ h.2.2.2 x (hYX hx)⟩

/-- Every differentiable `μs`-strongly convex function (`0 ≤ μs`) is `(1, μs)`-strongly
quasar-convex on any set `X` relative to any point `xStar`. -/
theorem of_strongConvexOn {μs : ℝ} {X : Set E} {xStar : E} {f : E → ℝ} {g : E → E}
    (hμ : 0 ≤ μs) (hf : StrongConvexOn Set.univ μs f)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) :
    IsStronglyQuasarConvexOn 1 μs X xStar f g := by
  refine ⟨zero_lt_one, le_rfl, hμ, fun x _ ↦ ?_⟩
  have htan := hf.add_inner_add_half_le_of_hasFDerivAt (hd x) xStar
  simpa only [div_one, one_mul] using htan

/-- Strongly quasar-convex functions (`0 < μs`) satisfy the Polyak–Łojasiewicz inequality with
constant `μs * γ ^ 2`. -/
theorem satisfiesPolyakLojasiewiczOn {γ μs : ℝ} {X : Set E} {xStar : E} {f : E → ℝ} {g : E → E}
    (hqc : IsStronglyQuasarConvexOn γ μs X xStar f g) (hμ : 0 < μs) :
    SatisfiesPolyakLojasiewiczOn (μs * γ ^ 2) X f g (f xStar) := by
  obtain ⟨hγ0, _, _, hbound⟩ := hqc
  have hconst : 0 < μs * γ ^ 2 := mul_pos hμ (sq_pos_of_pos hγ0)
  refine ⟨hconst, fun x hx ↦ ?_⟩
  have hq := hbound x hx
  have hcs : -⟪g x, xStar - x⟫_ℝ ≤ ‖g x‖ * ‖x - xStar‖ := by
    calc
      -⟪g x, xStar - x⟫_ℝ = ⟪g x, -(xStar - x)⟫_ℝ := (inner_neg_right _ _).symm
      _ = ⟪g x, x - xStar⟫_ℝ := by rw [neg_sub]
      _ ≤ ‖g x‖ * ‖x - xStar‖ := real_inner_le_norm (g x) (x - xStar)
  have hinv_nonneg : 0 ≤ 1 / γ := one_div_nonneg.2 hγ0.le
  have hgap : f x - f xStar ≤ (1 / γ) * ‖g x‖ * ‖x - xStar‖ - (μs / 2) * ‖x - xStar‖ ^ 2 := by
    have hmul : (1 / γ) * (-⟪g x, xStar - x⟫_ℝ) ≤ (1 / γ) * (‖g x‖ * ‖x - xStar‖) :=
      mul_le_mul_of_nonneg_left hcs hinv_nonneg
    rw [norm_sub_rev] at hq
    linarith
  have hsq : 0 ≤ (1 / (2 * μs)) * (‖g x‖ / γ - μs * ‖x - xStar‖) ^ 2 :=
    mul_nonneg (one_div_nonneg.2 (by linarith)) (sq_nonneg _)
  have hid :
      1 / (2 * (μs * γ ^ 2)) * ‖g x‖ ^ 2 -
          ((1 / γ) * ‖g x‖ * ‖x - xStar‖ - (μs / 2) * ‖x - xStar‖ ^ 2) =
        (1 / (2 * μs)) * (‖g x‖ / γ - μs * ‖x - xStar‖) ^ 2 := by
    field_simp
    ring
  linarith

end IsStronglyQuasarConvexOn

end InnerProductDefs

/-! ### Polyak descent and Karimi–Nutini–Schmidt functional growth -/

section DescentAndGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step linear contraction of suboptimality along gradient descent under `L`-smoothness
and the Polyak–Łojasiewicz inequality (`0 < t < 2 / L`). -/
theorem SatisfiesPolyakLojasiewiczOn.gradStep_sub_le {μp L t : ℝ} {X : Set E} {f : E → ℝ}
    {g : E → E} {fStar : ℝ} (hpl : SatisfiesPolyakLojasiewiczOn μp X f g fStar)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    (ht0 : 0 < t) (ht2 : t < 2 / L) {x : E} (hx : x ∈ X) :
    f (x - t • g x) - fStar ≤ (1 - t * L * (2 - t * L) * (μp / L)) * (f x - fStar) := by
  have hsub : (x - t • g x) - x = -(t • g x) := by abel
  have hub := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - t • g x)
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg ht0.le] at hub
  have htL : t * L < 2 := (lt_div_iff₀ hL).1 ht2
  have hstep_pos : 0 < t * (1 - t * L / 2) := mul_pos ht0 (by linarith)
  have hpl_x : 2 * μp * (f x - fStar) ≤ ‖g x‖ ^ 2 := by
    have h1 := hpl.bound hx
    have hμ := hpl.pos
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * μp by linarith)
    have hcancel : 2 * μp * (1 / (2 * μp) * ‖g x‖ ^ 2) = ‖g x‖ ^ 2 := by field_simp
    linarith
  have hdec :
      t * (1 - t * L / 2) * (2 * μp * (f x - fStar)) ≤ t * (1 - t * L / 2) * ‖g x‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hpl_x hstep_pos.le
  have hcoeff :
      t * (1 - t * L / 2) * (2 * μp * (f x - fStar)) =
        t * L * (2 - t * L) * (μp / L) * (f x - fStar) := by
    field_simp
  have hquad : L / 2 * (t * ‖g x‖) ^ 2 = (t ^ 2 * L / 2) * ‖g x‖ ^ 2 := by ring
  linarith

/-- **Karimi–Nutini–Schmidt Theorem 2:** On a real Hilbert space, every `L`-smooth function
(`L > 0`) satisfying the Polyak–Łojasiewicz inequality with constant `μp` on a sublevel set
`{x | f x ≤ c}` satisfies quadratic functional growth on `{x | f x ≤ c}` relative to
`{x | f x = fStar}` with the same constant `μp`. -/
theorem SatisfiesPolyakLojasiewiczOn.hasQuadraticFunctionalGrowthOn [CompleteSpace E]
    {μp L c fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hpl : SatisfiesPolyakLojasiewiczOn μp {x | f x ≤ c} f g fStar)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    (hmin : ∀ x : E, fStar ≤ f x) :
    HasQuadraticFunctionalGrowthOn μp {x | f x ≤ c} {x | f x = fStar} f fStar := by
  rcases lt_or_ge 0 L with _ | hL_le
  · have hμ : 0 < μp := hpl.pos
    have hpl_sub : ∀ z : E, f z ≤ c → fStar ≤ f z ∧ 2 * μp * (f z - fStar) ≤ ‖g z‖ ^ 2 := by
      intro z hz
      refine ⟨hmin z, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left (hpl.bound hz) (show 0 ≤ 2 * μp by linarith)
      have hcancel : 2 * μp * (1 / (2 * μp) * ‖g z‖ ^ 2) = ‖g z‖ ^ 2 := by field_simp [hμ.ne']
      linarith
    exact ⟨hμ, fun x hx ↦
      half_mul_infDist_minimizers_sq_le_on_sublevel hμ hpl_sub hsmooth.hasFDerivAt hx⟩
  · exact absurd hL hL_le.not_gt

/-- Under the hypotheses of `SatisfiesPolyakLojasiewiczOn.hasQuadraticFunctionalGrowthOn`, if the
sublevel set `{x | f x ≤ c}` is nonempty, then the global minimizer set `{x | f x = fStar}` is
nonempty. -/
theorem SatisfiesPolyakLojasiewiczOn.nonempty_minimizers [CompleteSpace E]
    {μp L c fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hpl : SatisfiesPolyakLojasiewiczOn μp {x | f x ≤ c} f g fStar)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    (hmin : ∀ x : E, fStar ≤ f x) (hne : {x | f x ≤ c}.Nonempty) :
    {x | f x = fStar}.Nonempty := by
  rcases lt_or_ge 0 L with _ | hL_le
  · have hμ : 0 < μp := hpl.pos
    have hpl_sub : ∀ z : E, f z ≤ c → fStar ≤ f z ∧ 2 * μp * (f z - fStar) ≤ ‖g z‖ ^ 2 := by
      intro z hz
      refine ⟨hmin z, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left (hpl.bound hz) (show 0 ≤ 2 * μp by linarith)
      have hcancel : 2 * μp * (1 / (2 * μp) * ‖g z‖ ^ 2) = ‖g z‖ ^ 2 := by field_simp [hμ.ne']
      linarith
    exact nonempty_minimizers_sublevel_of_hasFDerivAt hμ hpl_sub hsmooth.hasFDerivAt hne
  · exact absurd hL hL_le.not_gt

end DescentAndGrowth

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private theorem scalar_pl_sin_sq_ineq (t : ℝ) :
    t ^ 2 + 3 * Real.sin t ^ 2 ≤ 4 * (2 * t + 3 * Real.sin (2 * t)) ^ 2 := by
  wlog ht0 : 0 ≤ t generalizing t
  · have h := this (-t) (by linarith)
    have hsin1 : Real.sin (-t) ^ 2 = Real.sin t ^ 2 := by rw [Real.sin_neg]; ring
    have hsin2 : (2 * -t + 3 * Real.sin (2 * -t)) ^ 2 = (2 * t + 3 * Real.sin (2 * t)) ^ 2 := by
      have : 2 * -t = -(2 * t) := by ring
      rw [this, Real.sin_neg]
      ring
    rw [neg_sq, hsin1, hsin2] at h
    exact h
  by_cases ht1 : t ≤ 1
  · have htpi : t ≤ Real.pi / 3 := ht1.trans (by linarith [Real.pi_gt_three])
    have hcos : 1 / 2 ≤ Real.cos t := by
      have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨ht0, htpi.trans (by linarith [Real.pi_gt_three])⟩
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ htpi
      simpa [Real.cos_pi_div_three] using hanti
    have hsin_nonneg : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht0 (htpi.trans (by linarith [Real.pi_gt_three]))
    have hsin2_nonneg : 0 ≤ Real.sin (2 * t) := by
      rw [Real.sin_two_mul]
      nlinarith
    have hsq_split :
        (2 * t) ^ 2 + (3 * Real.sin (2 * t)) ^ 2 ≤ (2 * t + 3 * Real.sin (2 * t)) ^ 2 := by
      nlinarith
    have hsin2_sq :
        9 * Real.sin t ^ 2 ≤ (3 * Real.sin (2 * t)) ^ 2 := by
      rw [Real.sin_two_mul]
      have hcos2 : 1 / 4 ≤ Real.cos t ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.sin t)]
    nlinarith
  push Not at ht1
  by_cases htpi2 : t ≤ Real.pi / 2
  · have hsin2_nonneg : 0 ≤ Real.sin (2 * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hbase : 2 ≤ 2 * t + 3 * Real.sin (2 * t) := by linarith
    have hsin_le : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
    have ht_lt : t ≤ 2 := htpi2.trans (by linarith [Real.pi_lt_four])
    nlinarith
  push Not at htpi2
  by_cases ht2 : t ≤ 2
  · set u : ℝ := 2 * t - Real.pi
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hsin2 : Real.sin (2 * t) = -Real.sin u := by
      have : 2 * t = u + Real.pi := by dsimp only [u]; ring
      rw [this, Real.sin_add_pi]
    have hsinu : Real.sin u ≤ u := Real.sin_le hu0
    have hbase : 1.42 ≤ 2 * t + 3 * Real.sin (2 * t) := by
      have hpi : 3.14 < Real.pi := Real.pi_gt_d2
      dsimp only [u] at hsinu
      linarith
    have hsin_le : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
    nlinarith
  push Not at ht2
  by_cases ht52 : t ≤ 5 / 2
  · set p : ℝ := 3 * Real.pi / 2
    set u : ℝ := p - 2 * t
    have hp_low : 4.71 < p := by
      have := Real.pi_gt_d2
      dsimp only [p]
      linarith
    have hp_high : p < 4.725 := by
      have := Real.pi_lt_d2
      dsimp only [p]
      linarith
    have hu_abs : |u| ≤ 1 := by
      rw [abs_le]
      dsimp only [u]
      constructor <;> linarith
    have hsin2 : Real.sin (2 * t) = -Real.cos u := by
      have h2t : 2 * t = (Real.pi / 2 - u) + Real.pi := by dsimp only [u, p]; ring
      rw [h2t, Real.sin_add_pi, Real.sin_pi_div_two_sub]
    have hcos_b := Real.cos_bound hu_abs
    have hcos_upper : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 * (5 / 96) := by
      linarith [(abs_le.1 hcos_b).2, show |u| ^ 4 = u ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
    have hu4 : u ^ 4 ≤ u ^ 2 := by
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [abs_le.1 hu_abs]
      nlinarith [sq_nonneg u]
    have hbase : 1.5239 ≤ 2 * t + 3 * Real.sin (2 * t) := by
      have h2t_eq : 2 * t = p - u := by dsimp only [u]; ring
      rw [hsin2, h2t_eq]
      nlinarith [sq_nonneg (u - 16 / 43)]
    have hsin_le : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
    nlinarith
  push Not at ht52
  have hsin2_abs : -1 ≤ Real.sin (2 * t) := Real.neg_one_le_sin (2 * t)
  have hsin_le : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
  by_cases ht3 : t ≤ 3
  · have hbase : 2 ≤ 2 * t + 3 * Real.sin (2 * t) := by linarith
    nlinarith
  · push Not at ht3
    have hbase : t ≤ 2 * t + 3 * Real.sin (2 * t) := by linarith
    nlinarith

/-- On every nontrivial real inner product space, there exists a non-convex `8`-smooth function
satisfying the Polyak–Łojasiewicz inequality globally with constant `1 / 8`. -/
theorem exists_nontrivial_satisfiesPolyakLojasiewiczOn_not_convex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → ℝ) (g : E → E),
      TauCeti.HasLipschitzGrad 8 f g ∧
      ¬ ConvexOn ℝ Set.univ f ∧
      SatisfiesPolyakLojasiewiczOn (1 / 8) Set.univ f g 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.2 hv
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_norm.le), inv_mul_cancel₀ hv_norm.ne']
  have hu_inner : ⟪u, u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 + 3 * Real.sin ⟪u, x⟫_ℝ ^ 2
  let g : E → E := fun x ↦ (2 : ℝ) • x + (3 * Real.sin (2 * ⟪u, x⟫_ℝ)) • u
  refine ⟨f, g, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h1 : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) (innerSL ℝ ((2 : ℝ) • x)) x := by
        refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv ?_
        ext w
        simp [innerSL_apply_apply, two_mul]
      have hlin : HasFDerivAt (fun z : E ↦ ⟪u, z⟫_ℝ) (innerSL ℝ u) x :=
        (innerSL ℝ u).hasFDerivAt
      have hscalar : HasDerivAt (fun t : ℝ ↦ 3 * Real.sin t ^ 2)
          (3 * Real.sin (2 * ⟪u, x⟫_ℝ)) ⟪u, x⟫_ℝ := by
        have hs := ((Real.hasDerivAt_sin ⟪u, x⟫_ℝ).pow 2).const_mul 3
        convert hs using 1
        rw [Real.sin_two_mul]
        ring
      have h2 : HasFDerivAt (fun z : E ↦ 3 * Real.sin ⟪u, z⟫_ℝ ^ 2)
          (innerSL ℝ ((3 * Real.sin (2 * ⟪u, x⟫_ℝ)) • u)) x := by
        refine (hscalar.comp_hasFDerivAt x hlin).congr_fderiv ?_
        ext w
        simp [innerSL_apply_apply, mul_comm]
      refine (h1.add h2).congr_fderiv ?_
      ext w
      simp [g, innerSL_apply_apply]
    · have hdiff :
          g x - g y =
            (2 : ℝ) • (x - y) + (3 * (Real.sin (2 * ⟪u, x⟫_ℝ) - Real.sin (2 * ⟪u, y⟫_ℝ))) • u := by
        dsimp only [g]
        module
      have hsin_lip :
          |Real.sin (2 * ⟪u, x⟫_ℝ) - Real.sin (2 * ⟪u, y⟫_ℝ)| ≤ 2 * ‖x - y‖ := by
        calc
          |Real.sin (2 * ⟪u, x⟫_ℝ) - Real.sin (2 * ⟪u, y⟫_ℝ)| ≤
              |2 * ⟪u, x⟫_ℝ - 2 * ⟪u, y⟫_ℝ| := Real.abs_sin_sub_sin_le _ _
          _ = 2 * |⟪u, x - y⟫_ℝ| := by
            rw [← mul_sub, ← inner_sub_right, abs_mul, Nat.abs_ofNat]
          _ ≤ 2 * (‖u‖ * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u (x - y)) zero_le_two
          _ = 2 * ‖x - y‖ := by rw [hu_norm, one_mul]
      calc
        ‖g x - g y‖ ≤
            ‖(2 : ℝ) • (x - y)‖ +
              ‖(3 * (Real.sin (2 * ⟪u, x⟫_ℝ) - Real.sin (2 * ⟪u, y⟫_ℝ))) • u‖ := by
          rw [hdiff]
          exact norm_add_le _ _
        _ = 2 * ‖x - y‖ +
              3 * |Real.sin (2 * ⟪u, x⟫_ℝ) - Real.sin (2 * ⟪u, y⟫_ℝ)| * ‖u‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs,
            abs_mul, Nat.abs_ofNat]
        _ ≤ 2 * ‖x - y‖ + 3 * (2 * ‖x - y‖) * 1 := by
          rw [hu_norm]
          gcongr
        _ = 8 * ‖x - y‖ := by ring
  · intro hconv
    have hmid := hconv.2 (mem_univ (0 : E)) (mem_univ (Real.pi • u))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    have hpt : (1 / 2 : ℝ) • (0 : E) + (1 / 2 : ℝ) • (Real.pi • u) = (Real.pi / 2) • u := by
      rw [smul_zero, zero_add, smul_smul]
      ring_nf
    rw [hpt] at hmid
    have hf0 : f 0 = 0 := by simp [f]
    have hfpi : f (Real.pi • u) = Real.pi ^ 2 := by
      dsimp only [f]
      rw [real_inner_smul_right, hu_inner, mul_one, Real.sin_pi, norm_smul, hu_norm,
        Real.norm_of_nonneg Real.pi_pos.le]
      ring
    have hfhalf : f ((Real.pi / 2) • u) = (Real.pi / 2) ^ 2 + 3 := by
      dsimp only [f]
      rw [real_inner_smul_right, hu_inner, mul_one, Real.sin_pi_div_two, norm_smul, hu_norm,
        Real.norm_of_nonneg (by linarith [Real.pi_pos])]
      ring
    rw [hf0, hfpi, hfhalf] at hmid
    simp only [smul_eq_mul] at hmid
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  · refine ⟨by norm_num, fun x _ ↦ ?_⟩
    set t : ℝ := ⟪u, x⟫_ℝ
    let w : E := x - t • u
    have hw_orth : ⟪u, w⟫_ℝ = 0 := by
      dsimp only [w, t]
      rw [inner_sub_right, real_inner_smul_right, hu_inner, mul_one, sub_self]
    have hw_orth' : ⟪w, u⟫_ℝ = 0 := by
      rw [real_inner_comm, hw_orth]
    have hx_decomp : x = t • u + w := by
      dsimp only [w]
      abel
    have hx_norm : ‖x‖ ^ 2 = t ^ 2 + ‖w‖ ^ 2 := by
      calc
        ‖x‖ ^ 2 = ⟪x, x⟫_ℝ := (real_inner_self_eq_norm_sq x).symm
        _ = ⟪t • u + w, t • u + w⟫_ℝ := by rw [hx_decomp]
        _ = t ^ 2 + ‖w‖ ^ 2 := by
          simp only [inner_add_left, inner_add_right, real_inner_smul_left,
            real_inner_smul_right, hw_orth, hw_orth', real_inner_self_eq_norm_sq,
            norm_smul, Real.norm_eq_abs, hu_norm]
          nlinarith [sq_abs t]
    have hg_decomp : g x = (2 * t + 3 * Real.sin (2 * t)) • u + (2 : ℝ) • w := by
      dsimp only [g, t]
      calc
        (2 : ℝ) • x + (3 * Real.sin (2 * ⟪u, x⟫_ℝ)) • u =
            (2 : ℝ) • (⟪u, x⟫_ℝ • u + w) + (3 * Real.sin (2 * ⟪u, x⟫_ℝ)) • u := by
          rw [← hx_decomp]
        _ = (2 * ⟪u, x⟫_ℝ + 3 * Real.sin (2 * ⟪u, x⟫_ℝ)) • u + (2 : ℝ) • w := by
          module
    have hg_norm : ‖g x‖ ^ 2 = (2 * t + 3 * Real.sin (2 * t)) ^ 2 + 4 * ‖w‖ ^ 2 := by
      set c : ℝ := 2 * t + 3 * Real.sin (2 * t)
      calc
        ‖g x‖ ^ 2 = ⟪g x, g x⟫_ℝ := (real_inner_self_eq_norm_sq (g x)).symm
        _ = ⟪c • u + (2 : ℝ) • w, c • u + (2 : ℝ) • w⟫_ℝ := by
          rw [hg_decomp]
        _ = c ^ 2 + 4 * ‖w‖ ^ 2 := by
          simp only [inner_add_left, inner_add_right, real_inner_smul_left,
            real_inner_smul_right, hw_orth, hw_orth', real_inner_self_eq_norm_sq,
            norm_smul, Real.norm_eq_abs, hu_norm, Nat.abs_ofNat]
          nlinarith [sq_abs c]
    have h1d := scalar_pl_sin_sq_ineq t
    have hcoeff : (1 : ℝ) / (2 * (1 / 8)) = 4 := by norm_num
    dsimp only [f] at *
    rw [sub_zero, hx_norm, hcoeff, hg_norm]
    linarith [sq_nonneg ‖w‖]

/-- Quadratic functional growth does not imply the Polyak–Łojasiewicz inequality, even for smooth
one-dimensional objectives with a unique global minimizer:
`f x = x ^ 2 / 4 + (5 / 16) * Real.sin (2 * x) ^ 2` is `3`-smooth and satisfies quadratic
functional growth with constant `1 / 2` around `{0}`, yet possesses a non-optimal stationary
point in `[π / 4, 3 * π / 8]` and therefore fails the PL inequality for every `μp > 0`. -/
theorem exists_quadraticFunctionalGrowth_not_polyakLojasiewicz :
    ∃ (f : ℝ → ℝ) (g : ℝ → ℝ),
      TauCeti.HasLipschitzGrad 3 f g ∧
      HasQuadraticFunctionalGrowthOn (1 / 2) Set.univ {0} f 0 ∧
      ∀ μp > 0, ¬ SatisfiesPolyakLojasiewiczOn μp Set.univ f g 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 4 + (5 / 16) * Real.sin (2 * x) ^ 2
  let g : ℝ → ℝ := fun x ↦ x / 2 + (5 / 8) * Real.sin (4 * x)
  refine ⟨f, g, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 4) (x / 2) x := by
        convert ((hasDerivAt_pow 2 x).div_const 4) using 1
        ring
      have hd2 : HasDerivAt (fun z : ℝ ↦ (5 / 16) * Real.sin (2 * z) ^ 2)
          ((5 / 8) * Real.sin (4 * x)) x := by
        have hlin : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 x := by
          simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
        have hcomp : HasDerivAt (fun z : ℝ ↦ (5 / 16) * Real.sin (2 * z) ^ 2)
            ((5 / 16) * (2 * Real.sin (2 * x) ^ (2 - 1) * (Real.cos (2 * x) * 2))) x :=
          (((Real.hasDerivAt_sin (2 * x)).comp x hlin).pow 2).const_mul (5 / 16 : ℝ)
        convert hcomp using 1
        have h4x : 4 * x = 2 * (2 * x) := by ring
        rw [h4x, Real.sin_two_mul]
        ring
      refine (hd1.add hd2).hasFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp [g, innerSL_apply_apply]
      ring
    · rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have hsin : |Real.sin (4 * x) - Real.sin (4 * y)| ≤ 4 * |x - y| := by
        calc
          |Real.sin (4 * x) - Real.sin (4 * y)| ≤ |4 * x - 4 * y| :=
            Real.abs_sin_sub_sin_le _ _
          _ = 4 * |x - y| := by rw [← mul_sub, abs_mul, Nat.abs_ofNat]
      calc
        |g x - g y| = |(x - y) / 2 + (5 / 8) * (Real.sin (4 * x) - Real.sin (4 * y))| := by
          dsimp only [g]
          ring_nf
        _ ≤ |(x - y) / 2| + |(5 / 8) * (Real.sin (4 * x) - Real.sin (4 * y))| := abs_add_le _ _
        _ = |x - y| / 2 + (5 / 8) * |Real.sin (4 * x) - Real.sin (4 * y)| := by
          rw [abs_div, abs_mul, Nat.abs_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 8)]
        _ ≤ |x - y| / 2 + (5 / 8) * (4 * |x - y|) := by gcongr
        _ = 3 * |x - y| := by ring
  · refine ⟨by norm_num, fun x _ ↦ ?_⟩
    rw [Metric.infDist_singleton, Real.dist_eq, sub_zero, sq_abs]
    dsimp only [f]
    linarith [sq_nonneg (Real.sin (2 * x))]
  · intro μp hμ hpl
    have hcont : Continuous g := by
      dsimp only [g]
      fun_prop
    set a : ℝ := Real.pi / 4
    set b : ℝ := 3 * Real.pi / 8
    have hab : a ≤ b := by
      dsimp only [a, b]
      linarith [Real.pi_pos]
    have hga : 0 < g a := by
      have h4a : 4 * a = Real.pi := by dsimp only [a]; ring
      dsimp only [g]
      rw [h4a, Real.sin_pi]
      dsimp only [a]
      linarith [Real.pi_pos]
    have hgb : g b < 0 := by
      have h4b : 4 * b = Real.pi / 2 + Real.pi := by dsimp only [b]; ring
      dsimp only [g]
      rw [h4b, Real.sin_add_pi, Real.sin_pi_div_two]
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      dsimp only [b]
      linarith
    obtain ⟨x₀, hx₀, hgx₀⟩ :=
      intermediate_value_Icc' hab hcont.continuousOn ⟨hgb.le, hga.le⟩
    have hbound := hpl.bound (mem_univ x₀)
    rw [sub_zero, hgx₀, norm_zero, sq, mul_zero, mul_zero] at hbound
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (by dsimp only [a]; linarith [Real.pi_pos]) hx₀.1
    have hfx₀ : 0 < f x₀ := by
      dsimp only [f]
      nlinarith [sq_nonneg (Real.sin (2 * x₀))]
    linarith

end Witnesses

end Optimization
