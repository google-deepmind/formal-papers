/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Curvature Bounds and Universal Quadratic Approximations

Coordinate-free theory of Nesterov's Global Curvature Bound (`Optimization.globalCurvatureBound`,
$\hat{\mu}_f$) on a convex subset `D` of a real normed vector space `E`, together with the
integrated curvature characteristic `Optimization.globalCurvatureIntegral` ($\hat{\sigma}_f$),
inexactness offset `Optimization.globalCurvatureDelta` ($\delta_f^+$), and curvature Lipschitz
scale `Optimization.globalCurvatureScale` ($L_f$) used for shifted upper quadratic approximations.

## Main declarations

- **Curvature domain, global curvature bound, and regularity**:
  `Optimization.curvatureDomain`, `Optimization.globalCurvatureSet`,
  `Optimization.globalCurvatureBound`, `Optimization.HasGlobalCurvatureDom`,
  `Optimization.gradOscSet`, `Optimization.gradOsc`,
  `Optimization.globalCurvatureIntegral`, `Optimization.globalCurvatureDelta`,
  `Optimization.globalCurvatureScale`.
- **Elementary properties & gradient-oscillation bound**:
  `Optimization.globalCurvatureBound_nonneg`, `Optimization.globalCurvatureBound_zero`,
  `Optimization.globalCurvatureBound_mono`, `Optimization.globalCurvatureBound_affine`,
  `Optimization.globalCurvatureBound_add_le`, `Optimization.globalCurvatureBound_add_affine_eq`,
  `Optimization.globalCurvatureBound_const_mul`,
  `Optimization.globalCurvatureBound_le_integral_gradOsc`,
  `Optimization.globalCurvatureBound_le_of_holderGrad`.
- **Scaling laws & continuity**:
  `Optimization.globalCurvatureBound_smul_ge`, `Optimization.continuousOn_globalCurvatureBound`,
  `Optimization.globalCurvatureBound_pos_of_pos`,
  `Optimization.globalCurvatureBound_smul_le_of_convexOn`,
  `Optimization.strictMonoOn_globalCurvatureBound_of_convexOn`,
  `Optimization.tendsto_globalCurvatureBound_atTop`.

## References

* Yurii Nesterov, *Universal Complexity Bounds for Universal Gradient Methods in Nonlinear
  Optimization*, arXiv:2509.20902 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace Optimization

section CurvatureDomain

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Natural curvature domain $\Gamma(D)$: `[0, diam D]` when `D` is bounded and `[0, ∞)`
otherwise. -/
def curvatureDomain (D : Set E) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ (Bornology.IsBounded D → t ≤ Metric.diam D)}

/-- Definitional unfolding of `Optimization.curvatureDomain`. -/
theorem curvatureDomain_def (D : Set E) :
    curvatureDomain D = {t : ℝ | 0 ≤ t ∧ (Bornology.IsBounded D → t ≤ Metric.diam D)} := rfl

@[simp, grind =]
theorem mem_curvatureDomain_iff {D : Set E} {t : ℝ} :
    t ∈ curvatureDomain D ↔ 0 ≤ t ∧ (Bornology.IsBounded D → t ≤ Metric.diam D) := Iff.rfl

/-- `0` always belongs to `curvatureDomain D`. -/
theorem zero_mem_curvatureDomain (D : Set E) : (0 : ℝ) ∈ curvatureDomain D :=
  ⟨le_rfl, fun _ ↦ Metric.diam_nonneg⟩

/-- When `D` is unbounded, `curvatureDomain D` equals `[0, ∞)`. -/
theorem curvatureDomain_eq_Ici {D : Set E} (hD : ¬ Bornology.IsBounded D) :
    curvatureDomain D = Ici 0 := by
  ext t; simp [curvatureDomain, hD]

/-- When `D` is bounded, `curvatureDomain D` equals `[0, Metric.diam D]`. -/
theorem curvatureDomain_eq_Icc {D : Set E} (hD : Bornology.IsBounded D) :
    curvatureDomain D = Icc 0 (Metric.diam D) := by
  ext t; simp [curvatureDomain, hD]

/-- Any distance `‖x - y‖` between points `x, y ∈ D` belongs to `curvatureDomain D`. -/
theorem norm_sub_mem_curvatureDomain {D : Set E} {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ‖x - y‖ ∈ curvatureDomain D :=
  ⟨norm_nonneg _, fun hD ↦ dist_eq_norm x y ▸ Metric.dist_le_diam_of_mem hD hx hy⟩

/-- The `curvatureDomain D` is closed under scaling by `β ∈ [0, 1]`. -/
theorem mul_mem_curvatureDomain {D : Set E} {t β : ℝ} (ht : t ∈ curvatureDomain D)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) : β * t ∈ curvatureDomain D := by
  refine ⟨mul_nonneg hβ₀ ht.1, fun hD ↦ ?_⟩
  calc β * t ≤ 1 * t := mul_le_mul_of_nonneg_right hβ₁ ht.1
    _ = t := one_mul t
    _ ≤ Metric.diam D := ht.2 hD

/-- Order-interval closure of `curvatureDomain D`: if `0 ≤ s ≤ t` and `t ∈ curvatureDomain D`,
then `s ∈ curvatureDomain D`. -/
theorem mem_curvatureDomain_of_le {D : Set E} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ∈ curvatureDomain D) : s ∈ curvatureDomain D :=
  ⟨hs, fun hD ↦ hst.trans (ht.2 hD)⟩

/-- Convexity of `curvatureDomain D`. -/
theorem convex_curvatureDomain (D : Set E) : Convex ℝ (curvatureDomain D) := by
  intro x hx y hy a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), fun hD ↦ ?_⟩
  calc a • x + b • y = a * x + b * y := by simp only [smul_eq_mul]
    _ ≤ a * Metric.diam D + b * Metric.diam D :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 hD) ha)
          (mul_le_mul_of_nonneg_left (hy.2 hD) hb)
    _ = (a + b) * Metric.diam D := by ring
    _ = Metric.diam D := by rw [hab, one_mul]

end CurvatureDomain

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Set of secant-midpoint curvature quotients defining `globalCurvatureBound f D t`. -/
def globalCurvatureSet (f : E → ℝ) (D : Set E) (t : ℝ) : Set ℝ :=
  {d : ℝ | ∃ x ∈ D, ∃ y ∈ D, ∃ α ∈ Ioo (0 : ℝ) 1, ‖x - y‖ ≤ t ∧
    d = |α * f x + (1 - α) * f y - f (α • x + (1 - α) • y)| / (α * (1 - α))}

/-- Definitional unfolding of `Optimization.globalCurvatureSet`. -/
theorem globalCurvatureSet_def (f : E → ℝ) (D : Set E) (t : ℝ) :
    globalCurvatureSet f D t =
      {d : ℝ | ∃ x ∈ D, ∃ y ∈ D, ∃ α ∈ Ioo (0 : ℝ) 1, ‖x - y‖ ≤ t ∧
        d = |α * f x + (1 - α) * f y - f (α • x + (1 - α) • y)| / (α * (1 - α))} := rfl

theorem mem_globalCurvatureSet_iff {f : E → ℝ} {D : Set E} {t d : ℝ} :
    d ∈ globalCurvatureSet f D t ↔
      ∃ x ∈ D, ∃ y ∈ D, ∃ α ∈ Ioo (0 : ℝ) 1, ‖x - y‖ ≤ t ∧
        d = |α * f x + (1 - α) * f y - f (α • x + (1 - α) • y)| / (α * (1 - α)) := Iff.rfl

/-- Nesterov's **Global Curvature Bound** $\hat{\mu}_f(D; t)$ of `f : E → ℝ` on `D : Set E` at
scale `t : ℝ`. -/
def globalCurvatureBound (f : E → ℝ) (D : Set E) (t : ℝ) : ℝ :=
  sSup (globalCurvatureSet f D t)

/-- Definitional unfolding of `Optimization.globalCurvatureBound`. -/
theorem globalCurvatureBound_def (f : E → ℝ) (D : Set E) (t : ℝ) :
    globalCurvatureBound f D t = sSup (globalCurvatureSet f D t) := rfl

/-- Regularity condition for the Global Curvature Bound of `f` on `D`: `D` is convex and
nonempty, `globalCurvatureSet f D t` is bounded above for every `t ∈ curvatureDomain D`, and
`globalCurvatureBound f D τ / τ → 0` as `τ → 0⁺`. -/
def HasGlobalCurvatureDom (f : E → ℝ) (D : Set E) : Prop :=
  Convex ℝ D ∧ D.Nonempty ∧
    (∀ t ∈ curvatureDomain D, BddAbove (globalCurvatureSet f D t)) ∧
    Tendsto (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `Optimization.HasGlobalCurvatureDom`. -/
theorem hasGlobalCurvatureDom_def (f : E → ℝ) (D : Set E) :
    HasGlobalCurvatureDom f D =
      (Convex ℝ D ∧ D.Nonempty ∧
        (∀ t ∈ curvatureDomain D, BddAbove (globalCurvatureSet f D t)) ∧
        Tendsto (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ) (𝓝[>] 0) (𝓝 0)) := rfl

theorem hasGlobalCurvatureDom_iff {f : E → ℝ} {D : Set E} :
    HasGlobalCurvatureDom f D ↔
      Convex ℝ D ∧ D.Nonempty ∧
        (∀ t ∈ curvatureDomain D, BddAbove (globalCurvatureSet f D t)) ∧
        Tendsto (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Set of dual-norm gradient differences `‖g x - g y‖` over `x, y ∈ D` with `‖x - y‖ ≤ t`. -/
def gradOscSet (g : E → StrongDual ℝ E) (D : Set E) (t : ℝ) : Set ℝ :=
  {d : ℝ | ∃ x ∈ D, ∃ y ∈ D, ‖x - y‖ ≤ t ∧ d = ‖g x - g y‖}

/-- Definitional unfolding of `Optimization.gradOscSet`. -/
theorem gradOscSet_def (g : E → StrongDual ℝ E) (D : Set E) (t : ℝ) :
    gradOscSet g D t = {d : ℝ | ∃ x ∈ D, ∃ y ∈ D, ‖x - y‖ ≤ t ∧ d = ‖g x - g y‖} := rfl

theorem mem_gradOscSet_iff {g : E → StrongDual ℝ E} {D : Set E} {t d : ℝ} :
    d ∈ gradOscSet g D t ↔ ∃ x ∈ D, ∃ y ∈ D, ‖x - y‖ ≤ t ∧ d = ‖g x - g y‖ := Iff.rfl

/-- Gradient oscillation modulus
$\hat{\mu}_1(t) = \sup\{\|g(x) - g(y)\|_* : x, y \in D, \|x - y\| \le t\}$. -/
def gradOsc (g : E → StrongDual ℝ E) (D : Set E) (t : ℝ) : ℝ :=
  sSup (gradOscSet g D t)

/-- Definitional unfolding of `Optimization.gradOsc`. -/
theorem gradOsc_def (g : E → StrongDual ℝ E) (D : Set E) (t : ℝ) :
    gradOsc g D t = sSup (gradOscSet g D t) := rfl

/-- Integrated curvature characteristic
$\hat{\sigma}_f(D; r) = \int_0^r \hat{\mu}_f(D; \tau) / \tau\,\mathrm{d}\tau$. -/
def globalCurvatureIntegral (f : E → ℝ) (D : Set E) (r : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..r, globalCurvatureBound f D τ / τ

/-- Definitional unfolding of `Optimization.globalCurvatureIntegral`. -/
theorem globalCurvatureIntegral_def (f : E → ℝ) (D : Set E) (r : ℝ) :
    globalCurvatureIntegral f D r =
      ∫ τ in (0 : ℝ)..r, globalCurvatureBound f D τ / τ := rfl

@[simp, grind =]
theorem globalCurvatureIntegral_zero (f : E → ℝ) (D : Set E) :
    globalCurvatureIntegral f D 0 = 0 := intervalIntegral.integral_same

/-- Inexactness offset $\delta_f^+(D; r) = 2 \hat{\sigma}_f(D; r) - \hat{\mu}_f(D; r)$. -/
def globalCurvatureDelta (f : E → ℝ) (D : Set E) (r : ℝ) : ℝ :=
  2 * globalCurvatureIntegral f D r - globalCurvatureBound f D r

/-- Definitional unfolding of `Optimization.globalCurvatureDelta`. -/
theorem globalCurvatureDelta_def (f : E → ℝ) (D : Set E) (r : ℝ) :
    globalCurvatureDelta f D r =
      2 * globalCurvatureIntegral f D r - globalCurvatureBound f D r := rfl

/-- Curvature Lipschitz scale $L_f(D; r) = 2 \hat{\mu}_f(D; r) / r^2$. -/
def globalCurvatureScale (f : E → ℝ) (D : Set E) (r : ℝ) : ℝ :=
  2 * globalCurvatureBound f D r / r ^ 2

/-- Definitional unfolding of `Optimization.globalCurvatureScale`. -/
theorem globalCurvatureScale_def (f : E → ℝ) (D : Set E) (r : ℝ) :
    globalCurvatureScale f D r = 2 * globalCurvatureBound f D r / r ^ 2 := rfl

end Definitions

section Elementary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem HasGlobalCurvatureDom.convex {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D) :
    Convex ℝ D := h.1

theorem HasGlobalCurvatureDom.nonempty {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D) :
    D.Nonempty := h.2.1

theorem HasGlobalCurvatureDom.bddAbove {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D)
    {t : ℝ} (ht : t ∈ curvatureDomain D) : BddAbove (globalCurvatureSet f D t) := h.2.2.1 t ht

theorem HasGlobalCurvatureDom.tendsto_div_zero {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) :
    Tendsto (fun τ : ℝ ↦ globalCurvatureBound f D τ / τ) (𝓝[>] 0) (𝓝 0) := h.2.2.2

/-- Every quotient in `globalCurvatureSet f D t` is nonnegative. -/
theorem globalCurvatureSet_nonneg {f : E → ℝ} {D : Set E} {t d : ℝ}
    (hd : d ∈ globalCurvatureSet f D t) : 0 ≤ d := by
  rcases hd with ⟨x, _, y, _, α, hα, _, rfl⟩
  exact div_nonneg (abs_nonneg _) (mul_pos hα.1 (sub_pos.2 hα.2)).le

/-- `0` lies in `globalCurvatureSet f D t` whenever `D.Nonempty` and `0 ≤ t`. -/
theorem zero_mem_globalCurvatureSet {f : E → ℝ} {D : Set E} (hD : D.Nonempty) {t : ℝ}
    (ht : 0 ≤ t) : (0 : ℝ) ∈ globalCurvatureSet f D t := by
  obtain ⟨x₀, hx₀⟩ := hD
  refine ⟨x₀, hx₀, x₀, hx₀, 1 / 2, ⟨by norm_num, by norm_num⟩, by simpa using ht, ?_⟩
  have hcomb : (1 / 2 : ℝ) • x₀ + (1 - 1 / 2 : ℝ) • x₀ = x₀ := by module
  rw [hcomb]
  have hnum : (1 / 2 : ℝ) * f x₀ + (1 - 1 / 2 : ℝ) * f x₀ - f x₀ = 0 := by ring
  rw [hnum, abs_zero, zero_div]

/-- Nonnegativity of `globalCurvatureBound f D t` for all `t : ℝ`. -/
theorem globalCurvatureBound_nonneg (f : E → ℝ) (D : Set E) (t : ℝ) :
    0 ≤ globalCurvatureBound f D t := by
  rw [globalCurvatureBound_def]
  exact Real.sSup_nonneg fun d hd ↦ globalCurvatureSet_nonneg hd

/-- At `t = 0`, `globalCurvatureBound f D 0 = 0`. -/
@[simp, grind =]
theorem globalCurvatureBound_zero (f : E → ℝ) (D : Set E) :
    globalCurvatureBound f D 0 = 0 := by
  rw [globalCurvatureBound_def]
  refine le_antisymm (Real.sSup_le (fun d hd ↦ ?_) le_rfl)
    (Real.sSup_nonneg fun d hd ↦ globalCurvatureSet_nonneg hd)
  rcases hd with ⟨x, _, y, _, α, _, hxy, rfl⟩
  have heq : x = y := sub_eq_zero.1 (norm_le_zero_iff.1 hxy)
  subst heq
  have hcomb : α • x + (1 - α) • x = x := by module
  rw [hcomb]
  have hnum : α * f x + (1 - α) * f x - f x = 0 := by ring
  rw [hnum, abs_zero, zero_div]

@[simp, grind =]
theorem globalCurvatureDelta_zero (f : E → ℝ) (D : Set E) :
    globalCurvatureDelta f D 0 = 0 := by
  simp [globalCurvatureDelta_def]

/-- If `f` is bounded above in curvature at `t₂`, then
`globalCurvatureBound f D t₁ ≤ globalCurvatureBound f D t₂` whenever `t₁ ≤ t₂`. -/
theorem globalCurvatureBound_mono {f : E → ℝ} {D : Set E} {t₁ t₂ : ℝ}
    (hbdd : BddAbove (globalCurvatureSet f D t₂)) (ht : t₁ ≤ t₂) :
    globalCurvatureBound f D t₁ ≤ globalCurvatureBound f D t₂ := by
  rcases eq_empty_or_nonempty (globalCurvatureSet f D t₁) with he | hne
  · rw [globalCurvatureBound_def, he, Real.sSup_empty]
    exact globalCurvatureBound_nonneg f D t₂
  · rw [globalCurvatureBound_def, globalCurvatureBound_def]
    refine csSup_le_csSup hbdd hne fun d hd ↦ ?_
    rcases hd with ⟨x, hx, y, hy, α, hα, hxy, rfl⟩
    exact ⟨x, hx, y, hy, α, hα, hxy.trans ht, rfl⟩

/-- `HasGlobalCurvatureDom` yields `MonotoneOn (globalCurvatureBound f D) (curvatureDomain D)`. -/
theorem HasGlobalCurvatureDom.monotoneOn {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D) :
    MonotoneOn (globalCurvatureBound f D) (curvatureDomain D) :=
  fun _ _ _ ht₂ hle ↦ globalCurvatureBound_mono (h.bddAbove ht₂) hle

/-- Every admissible pair `(x, y, α)` with `‖x - y‖ ≤ t` bounds `globalCurvatureBound f D t` from
below when `globalCurvatureSet f D t` is bounded above. -/
theorem le_globalCurvatureBound {f : E → ℝ} {D : Set E} {t : ℝ}
    (hbdd : BddAbove (globalCurvatureSet f D t)) {x y : E} (hx : x ∈ D) (hy : y ∈ D)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hxy : ‖x - y‖ ≤ t) :
    |α * f x + (1 - α) * f y - f (α • x + (1 - α) • y)| / (α * (1 - α)) ≤
      globalCurvatureBound f D t :=
  le_csSup hbdd ⟨x, hx, y, hy, α, hα, hxy, rfl⟩

/-- Pointwise secant-midpoint bound in terms of `globalCurvatureBound f D ‖x - y‖`. -/
theorem abs_convex_comb_sub_le_globalCurvatureBound {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) {x y : E} (hx : x ∈ D) (hy : y ∈ D)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    |α * f x + (1 - α) * f y - f (α • x + (1 - α) • y)| ≤
      α * (1 - α) * globalCurvatureBound f D ‖x - y‖ := by
  have hprod : 0 < α * (1 - α) := mul_pos hα.1 (sub_pos.2 hα.2)
  have hle := le_globalCurvatureBound (h.bddAbove (norm_sub_mem_curvatureDomain hx hy)) hx hy hα
    le_rfl
  rwa [div_le_iff₀ hprod, mul_comm _ (α * (1 - α))] at hle

/-- `BddAbove` holds for every `t : ℝ` when `HasGlobalCurvatureDom f D` holds. -/
theorem HasGlobalCurvatureDom.bddAbove_univ {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) (t : ℝ) : BddAbove (globalCurvatureSet f D t) := by
  rcases lt_or_ge t 0 with ht | ht
  · refine ⟨0, fun d hd ↦ ?_⟩
    rcases hd with ⟨x, _, y, _, _, _, hxy, _⟩
    linarith [norm_nonneg (x - y)]
  · by_cases hbd : Bornology.IsBounded D
    · by_cases htd : t ≤ Metric.diam D
      · exact h.bddAbove ⟨ht, fun _ ↦ htd⟩
      · have heq : globalCurvatureSet f D t = globalCurvatureSet f D (Metric.diam D) := by
          ext d; constructor <;> rintro ⟨x, hx, y, hy, α, hα, hxy, rfl⟩
          · exact ⟨x, hx, y, hy, α, hα,
              dist_eq_norm x y ▸ Metric.dist_le_diam_of_mem hbd hx hy, rfl⟩
          · exact ⟨x, hx, y, hy, α, hα, hxy.trans (le_of_not_ge htd), rfl⟩
        rw [heq]
        exact h.bddAbove ⟨Metric.diam_nonneg, fun _ ↦ le_rfl⟩
    · exact h.bddAbove ⟨ht, fun hc ↦ absurd hc hbd⟩

/-- Monotonicity of `globalCurvatureBound f D` on all of `ℝ` under `HasGlobalCurvatureDom f D`. -/
theorem HasGlobalCurvatureDom.mono {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    globalCurvatureBound f D t₁ ≤ globalCurvatureBound f D t₂ :=
  globalCurvatureBound_mono (h.bddAbove_univ t₂) ht

/-- Global Curvature Bound of any continuous affine function `x ↦ ℓ x + c` vanishes identically. -/
@[simp]
theorem globalCurvatureBound_affine (ℓ : E →L[ℝ] ℝ) (c : ℝ) (D : Set E) (t : ℝ) :
    globalCurvatureBound (fun x ↦ ℓ x + c) D t = 0 := by
  rw [globalCurvatureBound_def]
  refine le_antisymm (Real.sSup_le (fun d hd ↦ ?_) le_rfl)
    (Real.sSup_nonneg fun d hd ↦ globalCurvatureSet_nonneg hd)
  rcases hd with ⟨x, _, y, _, α, _, _, rfl⟩
  simp only [map_add, map_smul, smul_eq_mul]
  have hnum : α * (ℓ x + c) + (1 - α) * (ℓ y + c) - (α * ℓ x + (1 - α) * ℓ y + c) = 0 := by
    ring
  rw [hnum, abs_zero, zero_div]

/-- Global Curvature Bound of any continuous linear functional vanishes identically. -/
@[simp]
theorem globalCurvatureBound_clm_eq_zero (ℓ : E →L[ℝ] ℝ) (D : Set E) (t : ℝ) :
    globalCurvatureBound ℓ D t = 0 := by
  simpa using globalCurvatureBound_affine ℓ 0 D t

/-- Triangle inequality for the Global Curvature Bound:
`globalCurvatureBound (f₁ + f₂) D t ≤ globalCurvatureBound f₁ D t + globalCurvatureBound f₂ D t`. -/
theorem globalCurvatureBound_add_le {f₁ f₂ : E → ℝ} {D : Set E} {t : ℝ}
    (hb₁ : BddAbove (globalCurvatureSet f₁ D t))
    (hb₂ : BddAbove (globalCurvatureSet f₂ D t)) :
    globalCurvatureBound (f₁ + f₂) D t ≤
      globalCurvatureBound f₁ D t + globalCurvatureBound f₂ D t := by
  rcases eq_empty_or_nonempty (globalCurvatureSet (f₁ + f₂) D t) with he | hne
  · rw [globalCurvatureBound_def, he, Real.sSup_empty]
    exact add_nonneg (globalCurvatureBound_nonneg f₁ D t) (globalCurvatureBound_nonneg f₂ D t)
  · rw [globalCurvatureBound_def]
    refine csSup_le hne fun d hd ↦ ?_
    rcases hd with ⟨x, hx, y, hy, α, hα, hxy, rfl⟩
    have hprod : 0 < α * (1 - α) := mul_pos hα.1 (sub_pos.2 hα.2)
    have h1 := le_globalCurvatureBound hb₁ hx hy hα hxy
    have h2 := le_globalCurvatureBound hb₂ hx hy hα hxy
    have hcomb :
        α * (f₁ + f₂) x + (1 - α) * (f₁ + f₂) y - (f₁ + f₂) (α • x + (1 - α) • y) =
          (α * f₁ x + (1 - α) * f₁ y - f₁ (α • x + (1 - α) • y)) +
            (α * f₂ x + (1 - α) * f₂ y - f₂ (α • x + (1 - α) • y)) := by
      simp only [Pi.add_apply]; ring
    rw [hcomb]
    calc |(_ + _)| / (α * (1 - α))
        ≤ (|α * f₁ x + (1 - α) * f₁ y - f₁ (α • x + (1 - α) • y)| +
            |α * f₂ x + (1 - α) * f₂ y - f₂ (α • x + (1 - α) • y)|) / (α * (1 - α)) :=
          div_le_div_of_nonneg_right (abs_add_le _ _) hprod.le
      _ = |α * f₁ x + (1 - α) * f₁ y - f₁ (α • x + (1 - α) • y)| / (α * (1 - α)) +
            |α * f₂ x + (1 - α) * f₂ y - f₂ (α • x + (1 - α) • y)| / (α * (1 - α)) := by
          ring
      _ ≤ globalCurvatureBound f₁ D t + globalCurvatureBound f₂ D t := add_le_add h1 h2

/-- Adding a continuous affine function leaves `globalCurvatureBound` unchanged. -/
theorem globalCurvatureBound_add_affine_eq (f : E → ℝ) (ℓ : E →L[ℝ] ℝ) (c : ℝ)
    (D : Set E) (t : ℝ) :
    globalCurvatureBound (fun x ↦ f x + (ℓ x + c)) D t = globalCurvatureBound f D t := by
  have heq : globalCurvatureSet (fun x ↦ f x + (ℓ x + c)) D t = globalCurvatureSet f D t := by
    ext d; constructor <;> rintro ⟨x, hx, y, hy, α, hα, hxy, rfl⟩ <;>
      refine ⟨x, hx, y, hy, α, hα, hxy, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul]; ring_nf
    · simp only [map_add, map_smul, smul_eq_mul]; ring_nf
  rw [globalCurvatureBound_def, globalCurvatureBound_def, heq]

/-- Nonnegative scalar multiplication scales `globalCurvatureBound`. -/
theorem globalCurvatureBound_const_mul {c : ℝ} (hc : 0 ≤ c) (f : E → ℝ) (D : Set E) (t : ℝ) :
    globalCurvatureBound (fun x ↦ c * f x) D t = c * globalCurvatureBound f D t := by
  rw [globalCurvatureBound_def, globalCurvatureBound_def]
  rcases hc.eq_or_lt with rfl | hcpos
  · simp only [zero_mul]
    refine le_antisymm (Real.sSup_le (fun d hd ↦ ?_) le_rfl)
      (Real.sSup_nonneg fun d hd ↦ globalCurvatureSet_nonneg hd)
    rcases hd with ⟨x, _, y, _, α, _, _, rfl⟩
    simp
  · have hset :
        globalCurvatureSet (fun x ↦ c * f x) D t = (c * ·) '' globalCurvatureSet f D t := by
      ext d; constructor
      · rintro ⟨x, hx, y, hy, α, hα, hxy, rfl⟩
        refine ⟨|α * f x + (1 - α) * f y - f (α • x + (1 - α) • y)| / (α * (1 - α)),
          ⟨x, hx, y, hy, α, hα, hxy, rfl⟩, ?_⟩
        have hnum : α * (c * f x) + (1 - α) * (c * f y) - c * f (α • x + (1 - α) • y) =
            c * (α * f x + (1 - α) * f y - f (α • x + (1 - α) • y)) := by ring
        rw [hnum, abs_mul, abs_of_nonneg hcpos.le, mul_div_assoc]
      · rintro ⟨d₀, ⟨x, hx, y, hy, α, hα, hxy, rfl⟩, rfl⟩
        refine ⟨x, hx, y, hy, α, hα, hxy, ?_⟩
        have hnum : α * (c * f x) + (1 - α) * (c * f y) - c * f (α • x + (1 - α) • y) =
            c * (α * f x + (1 - α) * f y - f (α • x + (1 - α) • y)) := by ring
        rw [hnum, abs_mul, abs_of_nonneg hcpos.le, mul_div_assoc]
    rw [hset]
    by_cases hbdd : BddAbove (globalCurvatureSet f D t)
    · rcases eq_empty_or_nonempty (globalCurvatureSet f D t) with he | hne
      · simp [he]
      · refine le_antisymm (csSup_le (hne.image _) ?_) ?_
        · rintro _ ⟨d₀, hd₀, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup hbdd hd₀) hcpos.le
        · have hbdd_im : BddAbove ((c * ·) '' globalCurvatureSet f D t) :=
            (monotone_id.const_mul hcpos.le).map_bddAbove hbdd
          rw [← le_div_iff₀' hcpos]
          refine csSup_le hne fun d₀ hd₀ ↦ ?_
          rw [le_div_iff₀' hcpos]
          exact le_csSup hbdd_im ⟨d₀, hd₀, rfl⟩
    · have hnot : ¬ BddAbove ((c * ·) '' globalCurvatureSet f D t) := by
        rintro ⟨M, hM⟩
        refine hbdd ⟨M / c, fun d₀ hd₀ ↦ ?_⟩
        rw [le_div_iff₀ hcpos, mul_comm]
        exact hM ⟨d₀, hd₀, rfl⟩
      rw [Real.sSup_of_not_bddAbove hnot, Real.sSup_of_not_bddAbove hbdd, mul_zero]

end Elementary

section GradOsc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonnegativity of `gradOsc g D t`. -/
theorem gradOsc_nonneg (g : E → StrongDual ℝ E) (D : Set E) (t : ℝ) : 0 ≤ gradOsc g D t := by
  rw [gradOsc_def]
  exact Real.sSup_nonneg fun d hd ↦ by rcases hd with ⟨_, _, _, _, _, rfl⟩; exact norm_nonneg _

/-- Monotonicity of `gradOsc g D` on bounded intervals. -/
theorem gradOsc_mono {g : E → StrongDual ℝ E} {D : Set E} {t₁ t₂ : ℝ}
    (hbdd : BddAbove (gradOscSet g D t₂)) (ht : t₁ ≤ t₂) : gradOsc g D t₁ ≤ gradOsc g D t₂ := by
  rcases eq_empty_or_nonempty (gradOscSet g D t₁) with he | hne
  · rw [gradOsc_def, he, Real.sSup_empty]
    exact gradOsc_nonneg g D t₂
  · rw [gradOsc_def, gradOsc_def]
    refine csSup_le_csSup hbdd hne fun d hd ↦ ?_
    rcases hd with ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x, hx, y, hy, hxy.trans ht, rfl⟩

/-- Every pair `x, y ∈ D` with `‖x - y‖ ≤ t` satisfies `‖g x - g y‖ ≤ gradOsc g D t` when
`gradOscSet g D t` is bounded above. -/
theorem norm_sub_le_gradOsc {g : E → StrongDual ℝ E} {D : Set E} {t : ℝ}
    (hbdd : BddAbove (gradOscSet g D t)) {x y : E} (hx : x ∈ D) (hy : y ∈ D)
    (hxy : ‖x - y‖ ≤ t) : ‖g x - g y‖ ≤ gradOsc g D t :=
  le_csSup hbdd ⟨x, hx, y, hy, hxy, rfl⟩

private lemma abs_comb_div_le_integral_gradOsc {f : E → ℝ} {g : E → StrongDual ℝ E} {D : Set E}
    (hD_conv : Convex ℝ D) (hf' : ∀ x ∈ D, HasFDerivWithinAt f (g x) D x)
    {t : ℝ} (ht_pos : 0 < t) (hbdd : ∀ τ ∈ Icc (0 : ℝ) t, BddAbove (gradOscSet g D τ))
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hxy : ‖x - y‖ ≤ t) :
    |α * f x + (1 - α) * f y - f (α • x + (1 - α) • y)| / (α * (1 - α)) ≤
      ∫ τ in (0 : ℝ)..t, gradOsc g D τ := by
  have hmono_osc : MonotoneOn (gradOsc g D) (uIcc 0 t) := by
    rw [uIcc_of_le ht_pos.le]
    exact fun _ _ _ hτ₂ hle ↦ gradOsc_mono (hbdd _ hτ₂) hle
  have hint_osc : IntervalIntegrable (gradOsc g D) volume 0 t :=
    hmono_osc.intervalIntegrable
  have hprod : 0 < α * (1 - α) := mul_pos hα.1 (sub_pos.2 hα.2)
  have h1mα : 0 < 1 - α := sub_pos.2 hα.2
  let z : E := α • x + (1 - α) • y
  have hmem_x : ∀ τ ∈ Icc (0 : ℝ) 1, x + (τ * (1 - α)) • (y - x) ∈ D := by
    intro s hs
    have hcomb : (1 - s * (1 - α)) • x + (s * (1 - α)) • y =
        x + (s * (1 - α)) • (y - x) := by module
    rw [← hcomb]
    exact hD_conv hx hy (sub_nonneg.2 (by nlinarith [hs.1, hs.2, h1mα]))
      (mul_nonneg hs.1 h1mα.le) (by ring)
  have hmem_y : ∀ τ ∈ Icc (0 : ℝ) 1, y + (τ * α) • (x - y) ∈ D := by
    intro s hs
    have hcomb : (1 - s * α) • y + (s * α) • x = y + (s * α) • (x - y) := by module
    rw [← hcomb]
    exact hD_conv hy hx (sub_nonneg.2 (by nlinarith [hs.1, hs.2, hα.1, hα.2]))
      (mul_nonneg hs.1 hα.1.le) (by ring)
  have hseg_x : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ f (x + (s * (1 - α)) • (y - x)))
        ((1 - α) * g (x + (τ * (1 - α)) • (y - x)) (y - x)) (Icc 0 1) τ := by
    intro τ hτ
    have hline : HasDerivWithinAt (fun s : ℝ ↦ x + (s * (1 - α)) • (y - x))
        ((1 - α) • (y - x)) (Icc 0 1) τ := by
      have hmul : HasDerivWithinAt (fun s : ℝ ↦ s * (1 - α)) (1 - α) (Icc 0 1) τ := by
        simpa using ((hasDerivWithinAt_id τ (Icc (0 : ℝ) 1)).mul_const (1 - α))
      simpa using (hmul.smul_const (y - x)).const_add x
    have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt τ (hf' _ (hmem_x τ hτ)) hline hmem_x
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using hcomp
  have hseg_y : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ f (y + (s * α) • (x - y)))
        (α * g (y + (τ * α) • (x - y)) (x - y)) (Icc 0 1) τ := by
    intro τ hτ
    have hline : HasDerivWithinAt (fun s : ℝ ↦ y + (s * α) • (x - y))
        (α • (x - y)) (Icc 0 1) τ := by
      have hmul : HasDerivWithinAt (fun s : ℝ ↦ s * α) α (Icc 0 1) τ := by
        simpa using ((hasDerivWithinAt_id τ (Icc (0 : ℝ) 1)).mul_const α)
      simpa using (hmul.smul_const (x - y)).const_add y
    have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt τ (hf' _ (hmem_y τ hτ)) hline hmem_y
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using hcomp
  let p₁ : ℝ → ℝ := fun τ ↦ g (x + (τ * (1 - α)) • (y - x)) (y - x)
  let p₂ : ℝ → ℝ := fun τ ↦ g (y + (τ * α) • (x - y)) (x - y)
  let B₁ : ℝ := (gradOsc g D t + ‖g x‖) * ‖x - y‖
  let B₂ : ℝ := (gradOsc g D t + ‖g y‖) * ‖x - y‖
  have hp₁_bd : ∀ τ ∈ Icc (0 : ℝ) 1, |(1 - α) * p₁ τ| ≤ (1 - α) * B₁ := by
    intro τ hτ
    have hdist : ‖(x + (τ * (1 - α)) • (y - x)) - x‖ ≤ t := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (mul_nonneg hτ.1 h1mα.le)]
      calc τ * (1 - α) * ‖y - x‖ ≤ 1 * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (by nlinarith [hτ.1, hτ.2, h1mα, hα.1]) (norm_nonneg _)
        _ = ‖x - y‖ := by rw [one_mul, norm_sub_rev]
        _ ≤ t := hxy
    have hg_bd : ‖g (x + (τ * (1 - α)) • (y - x))‖ ≤ gradOsc g D t + ‖g x‖ := by
      have hosc := norm_sub_le_gradOsc (hbdd t ⟨ht_pos.le, le_rfl⟩) (hmem_x τ hτ) hx hdist
      calc ‖g (x + (τ * (1 - α)) • (y - x))‖
          = ‖(g (x + (τ * (1 - α)) • (y - x)) - g x) + g x‖ := by congr 1; abel
        _ ≤ ‖g (x + (τ * (1 - α)) • (y - x)) - g x‖ + ‖g x‖ := norm_add_le _ _
        _ ≤ gradOsc g D t + ‖g x‖ := add_le_add hosc le_rfl
    rw [abs_mul, abs_of_nonneg h1mα.le]
    refine mul_le_mul_of_nonneg_left ?_ h1mα.le
    calc |p₁ τ| = ‖g (x + (τ * (1 - α)) • (y - x)) (y - x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g (x + (τ * (1 - α)) • (y - x))‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (gradOsc g D t + ‖g x‖) * ‖x - y‖ := by
          rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hg_bd (norm_nonneg _)
  have hp₂_bd : ∀ τ ∈ Icc (0 : ℝ) 1, |α * p₂ τ| ≤ α * B₂ := by
    intro τ hτ
    have hdist : ‖(y + (τ * α) • (x - y)) - y‖ ≤ t := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (mul_nonneg hτ.1 hα.1.le)]
      calc τ * α * ‖x - y‖ ≤ 1 * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right (by nlinarith [hτ.1, hτ.2, hα.1, hα.2]) (norm_nonneg _)
        _ = ‖x - y‖ := one_mul _
        _ ≤ t := hxy
    have hg_bd : ‖g (y + (τ * α) • (x - y))‖ ≤ gradOsc g D t + ‖g y‖ := by
      have hosc := norm_sub_le_gradOsc (hbdd t ⟨ht_pos.le, le_rfl⟩) (hmem_y τ hτ) hy hdist
      calc ‖g (y + (τ * α) • (x - y))‖
          = ‖(g (y + (τ * α) • (x - y)) - g y) + g y‖ := by congr 1; abel
        _ ≤ ‖g (y + (τ * α) • (x - y)) - g y‖ + ‖g y‖ := norm_add_le _ _
        _ ≤ gradOsc g D t + ‖g y‖ := add_le_add hosc le_rfl
    rw [abs_mul, abs_of_nonneg hα.1.le]
    refine mul_le_mul_of_nonneg_left ?_ hα.1.le
    calc |p₂ τ| = ‖g (y + (τ * α) • (x - y)) (x - y)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g (y + (τ * α) • (x - y))‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (gradOsc g D t + ‖g y‖) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right hg_bd (norm_nonneg _)
  let ψ₁ : ℝ → ℝ := fun s ↦ f (x + (s * (1 - α)) • (y - x))
  let ψ₂ : ℝ → ℝ := fun s ↦ f (y + (s * α) • (x - y))
  have hae₁ : deriv ψ₁ =ᵐ[volume.restrict (uIoc (0 : ℝ) 1)] fun τ ↦ (1 - α) * p₁ τ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    have hne1 : ∀ᵐ τ ∂volume, τ ≠ (1 : ℝ) := ae_iff.2 (by simp)
    filter_upwards [hne1] with τ hτne hτ
    rw [uIoc_of_le zero_le_one] at hτ
    exact ((hseg_x τ (Ioc_subset_Icc_self hτ)).hasDerivAt
      (Icc_mem_nhds hτ.1 (lt_of_le_of_ne hτ.2 hτne))).deriv
  have hae₂ : deriv ψ₂ =ᵐ[volume.restrict (uIoc (0 : ℝ) 1)] fun τ ↦ α * p₂ τ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    have hne1 : ∀ᵐ τ ∂volume, τ ≠ (1 : ℝ) := ae_iff.2 (by simp)
    filter_upwards [hne1] with τ hτne hτ
    rw [uIoc_of_le zero_le_one] at hτ
    exact ((hseg_y τ (Ioc_subset_Icc_self hτ)).hasDerivAt
      (Icc_mem_nhds hτ.1 (lt_of_le_of_ne hτ.2 hτne))).deriv
  have hp₁_int : IntervalIntegrable (fun τ ↦ (1 - α) * p₁ τ) volume 0 1 := by
    refine (intervalIntegrable_const (c := (1 - α) * B₁)).mono_fun
      ((aestronglyMeasurable_deriv ψ₁ _).congr hae₁) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun τ hτ ↦ ?_
    rw [uIoc_of_le zero_le_one] at hτ
    exact (Real.norm_eq_abs _ ▸ hp₁_bd τ (Ioc_subset_Icc_self hτ)).trans (le_abs_self _)
  have hp₂_int : IntervalIntegrable (fun τ ↦ α * p₂ τ) volume 0 1 := by
    refine (intervalIntegrable_const (c := α * B₂)).mono_fun
      ((aestronglyMeasurable_deriv ψ₂ _).congr hae₂) ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun τ hτ ↦ ?_
    rw [uIoc_of_le zero_le_one] at hτ
    exact (Real.norm_eq_abs _ ▸ hp₂_bd τ (Ioc_subset_Icc_self hτ)).trans (le_abs_self _)
  have hftc₁ : ∫ τ in (0 : ℝ)..1, (1 - α) * p₁ τ = f z - f x := by
    have hcont : ContinuousOn ψ₁ (Icc 0 1) := fun τ hτ ↦ (hseg_x τ hτ).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      zero_le_one hcont (fun τ hτ ↦ (hseg_x τ (Ioo_subset_Icc_self hτ)).hasDerivAt
        (Icc_mem_nhds hτ.1 hτ.2)) hp₁_int
    have h0 : ψ₁ 0 = f x := by simp [ψ₁]
    have h1 : ψ₁ 1 = f z := by dsimp only [ψ₁, z]; congr 1; module
    rw [hftc, h1, h0]
  have hftc₂ : ∫ τ in (0 : ℝ)..1, α * p₂ τ = f z - f y := by
    have hcont : ContinuousOn ψ₂ (Icc 0 1) := fun τ hτ ↦ (hseg_y τ hτ).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      zero_le_one hcont (fun τ hτ ↦ (hseg_y τ (Ioo_subset_Icc_self hτ)).hasDerivAt
        (Icc_mem_nhds hτ.1 hτ.2)) hp₂_int
    have h0 : ψ₂ 0 = f y := by simp [ψ₂]
    have h1 : ψ₂ 1 = f z := by dsimp only [ψ₂, z]; congr 1; module
    rw [hftc, h1, h0]
  let q : ℝ → ℝ := fun τ ↦
    (g (x + (τ * (1 - α)) • (y - x)) - g (y + (τ * α) • (x - y))) (x - y)
  have hp₁' : IntervalIntegrable p₁ volume 0 1 := by
    simpa [inv_mul_cancel_left₀ h1mα.ne'] using hp₁_int.const_mul (1 - α)⁻¹
  have hp₂' : IntervalIntegrable p₂ volume 0 1 := by
    simpa [inv_mul_cancel_left₀ hα.1.ne'] using hp₂_int.const_mul α⁻¹
  have hq_eq : ∀ τ : ℝ, q τ = -p₁ τ - p₂ τ := by
    intro τ; dsimp only [q, p₁, p₂]
    simp only [sub_apply, map_neg, ← neg_sub y x]; ring
  have hq_int : IntervalIntegrable q volume 0 1 :=
    (hp₁'.neg.sub hp₂').congr fun τ _ ↦ (hq_eq τ).symm
  have hcomb_eq : α * f x + (1 - α) * f y - f z = α * (1 - α) * ∫ τ in (0 : ℝ)..1, q τ := by
    have hlin : α * (f z - f x) + (1 - α) * (f z - f y) = -(α * f x + (1 - α) * f y - f z) := by
      ring
    have h1 : α * ∫ τ in (0 : ℝ)..1, (1 - α) * p₁ τ =
        α * (1 - α) * ∫ τ in (0 : ℝ)..1, p₁ τ := by
      rw [intervalIntegral.integral_const_mul]; ring
    have h2 : (1 - α) * ∫ τ in (0 : ℝ)..1, α * p₂ τ =
        α * (1 - α) * ∫ τ in (0 : ℝ)..1, p₂ τ := by
      rw [intervalIntegral.integral_const_mul]; ring
    have hsub : ∫ τ in (0 : ℝ)..1, q τ =
        -(∫ τ in (0 : ℝ)..1, p₁ τ) - ∫ τ in (0 : ℝ)..1, p₂ τ := by
      rw [intervalIntegral.integral_congr (fun τ _ ↦ hq_eq τ)]
      change ∫ τ in (0 : ℝ)..1, (-p₁) τ - p₂ τ = _
      rw [intervalIntegral.integral_sub hp₁'.neg hp₂']
      simp only [Pi.neg_apply, intervalIntegral.integral_neg]
    rw [← hftc₁, ← hftc₂, h1, h2] at hlin
    set I₁ : ℝ := ∫ τ in (0 : ℝ)..1, p₁ τ
    set I₂ : ℝ := ∫ τ in (0 : ℝ)..1, p₂ τ
    set Iq : ℝ := ∫ τ in (0 : ℝ)..1, q τ
    change Iq = -I₁ - I₂ at hsub
    change α * (1 - α) * I₁ + α * (1 - α) * I₂ = -(α * f x + (1 - α) * f y - f z) at hlin
    have hmul_sub : α * (1 - α) * Iq = -(α * (1 - α) * I₁ + α * (1 - α) * I₂) := by
      rw [hsub]; ring
    linarith
  rw [hcomb_eq, abs_mul, abs_of_nonneg hprod.le, mul_div_cancel_left₀ _ hprod.ne']
  have hant : AntitoneOn (fun τ : ℝ ↦ gradOsc g D ((1 - τ) * t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    rw [uIcc_of_le ht_pos.le] at hmono_osc
    intro τ₁ hτ₁ τ₂ hτ₂ hle
    exact hmono_osc ⟨mul_nonneg (sub_nonneg.2 hτ₂.2) ht_pos.le,
        mul_le_of_le_one_left ht_pos.le (by linarith [hτ₂.1])⟩
      ⟨mul_nonneg (sub_nonneg.2 hτ₁.2) ht_pos.le,
        mul_le_of_le_one_left ht_pos.le (by linarith [hτ₁.1])⟩
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hle 1) ht_pos.le)
  have hint_rhs : IntervalIntegrable (fun τ : ℝ ↦ t * gradOsc g D ((1 - τ) * t)) volume 0 1 :=
    hant.intervalIntegrable.const_mul t
  have hmono_int : |∫ τ in (0 : ℝ)..1, q τ| ≤
      ∫ τ in (0 : ℝ)..1, t * gradOsc g D ((1 - τ) * t) := by
    calc |∫ τ in (0 : ℝ)..1, q τ|
        ≤ ∫ τ in (0 : ℝ)..1, |q τ| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ τ in (0 : ℝ)..1, t * gradOsc g D ((1 - τ) * t) := by
          refine intervalIntegral.integral_mono_on zero_le_one hq_int.abs hint_rhs fun τ hτ ↦ ?_
          have hdiff : (x + (τ * (1 - α)) • (y - x)) - (y + (τ * α) • (x - y)) =
              (1 - τ) • (x - y) := by module
          have hdist : ‖(x + (τ * (1 - α)) • (y - x)) - (y + (τ * α) • (x - y))‖ ≤
              (1 - τ) * t := by
            rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ.2)]
            exact mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hτ.2)
          have hdom : (1 - τ) * t ∈ Icc (0 : ℝ) t :=
            ⟨mul_nonneg (sub_nonneg.2 hτ.2) ht_pos.le,
              mul_le_of_le_one_left ht_pos.le (by linarith [hτ.1])⟩
          have hg_le := norm_sub_le_gradOsc (hbdd _ hdom) (hmem_x τ hτ) (hmem_y τ hτ) hdist
          calc |q τ| = ‖(g (x + (τ * (1 - α)) • (y - x)) -
                  g (y + (τ * α) • (x - y))) (x - y)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖g (x + (τ * (1 - α)) • (y - x)) -
                  g (y + (τ * α) • (x - y))‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ gradOsc g D ((1 - τ) * t) * t :=
                mul_le_mul hg_le hxy (norm_nonneg _) (gradOsc_nonneg _ _ _)
            _ = t * gradOsc g D ((1 - τ) * t) := mul_comm _ _
  have hsubst : ∫ τ in (0 : ℝ)..1, t * gradOsc g D ((1 - τ) * t) =
      ∫ u in (0 : ℝ)..t, gradOsc g D u := by
    have h1 : ∫ τ in (0 : ℝ)..1, t * gradOsc g D ((1 - τ) * t) =
        (∫ τ in (0 : ℝ)..1, gradOsc g D (t - τ * t)) * t := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [sub_mul, one_mul, mul_comm]
    have h2 : ∫ τ in (0 : ℝ)..1, gradOsc g D (t - τ * t) =
        t⁻¹ * ∫ u in (0 : ℝ)..t, gradOsc g D (t - u) := by
      have hsm := intervalIntegral.integral_comp_mul_right (fun u ↦ gradOsc g D (t - u))
        (a := (0 : ℝ)) (b := 1) ht_pos.ne'
      simpa only [zero_mul, one_mul, smul_eq_mul] using hsm
    rw [h1, h2, mul_comm _ t, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
    simp
  exact hmono_int.trans_eq hsubst

/-- **Gradient-oscillation integral bound**: if `D` is convex and `f` has Fréchet derivative
`g x : StrongDual ℝ E` within `D` at every `x ∈ D`, with `gradOscSet g D t` bounded above on
`curvatureDomain D`, then `globalCurvatureBound f D t ≤ ∫ τ in 0..t, gradOsc g D τ` for every
`t ∈ curvatureDomain D`. -/
theorem globalCurvatureBound_le_integral_gradOsc {f : E → ℝ} {g : E → StrongDual ℝ E}
    {D : Set E} (hD_conv : Convex ℝ D)
    (hf' : ∀ x ∈ D, HasFDerivWithinAt f (g x) D x)
    (hbdd : ∀ t ∈ curvatureDomain D, BddAbove (gradOscSet g D t))
    {t : ℝ} (ht : t ∈ curvatureDomain D) :
    globalCurvatureBound f D t ≤ ∫ τ in (0 : ℝ)..t, gradOsc g D τ := by
  rcases ht.1.eq_or_lt with h0 | ht_pos
  · subst h0; simp
  · rw [globalCurvatureBound_def]
    refine Real.sSup_le (fun d hd ↦ ?_)
      (intervalIntegral.integral_nonneg ht.1 fun τ _ ↦ gradOsc_nonneg g D τ)
    rcases hd with ⟨x, hx, y, hy, α, hα, hxy, rfl⟩
    exact abs_comb_div_le_integral_gradOsc hD_conv hf' ht_pos
      (fun τ hτ ↦ hbdd τ (mem_curvatureDomain_of_le hτ.1 hτ.2 ht)) hx hy hα hxy

private lemma mem_globalCurvatureSet_le_of_holderGrad {f : E → ℝ} {g : E → StrongDual ℝ E}
    {D : Set E}
    (hD_conv : Convex ℝ D) (hf' : ∀ x ∈ D, HasFDerivWithinAt f (g x) D x)
    {ν L : ℝ} (hν₀ : 0 ≤ ν) (hL : 0 ≤ L)
    (hhold : ∀ x ∈ D, ∀ y ∈ D, ‖g x - g y‖ ≤ L * ‖x - y‖ ^ ν)
    {t : ℝ} (ht : 0 ≤ t) {d : ℝ} (hd : d ∈ globalCurvatureSet f D t) :
    d ≤ (L / (1 + ν)) * t ^ (1 + ν) := by
  have h1p_pos : 0 < 1 + ν := by linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rcases hd with ⟨x, _, y, _, α, _, hxy, rfl⟩
    have heq : x = y := sub_eq_zero.1 (norm_le_zero_iff.1 hxy)
    subst heq
    have hc : α • x + (1 - α) • x = x := by module
    have hn : α * f x + (1 - α) * f x - f x = 0 := by ring
    rw [hc, hn, abs_zero, zero_div, Real.zero_rpow h1p_pos.ne', mul_zero]
  · have hbdd_osc : ∀ s : ℝ, 0 ≤ s → BddAbove (gradOscSet g D s) := fun s _ ↦ by
      refine ⟨L * s ^ ν, fun d₀ hd₀ ↦ ?_⟩
      rcases hd₀ with ⟨u, hu, v, hv, huv, rfl⟩
      exact (hhold u hu v hv).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) huv hν₀) hL)
    have hmono_osc : MonotoneOn (gradOsc g D) (uIcc 0 t) := by
      rw [uIcc_of_le ht_pos.le]
      exact fun _ _ _ hτ₂ hle ↦ gradOsc_mono (hbdd_osc _ hτ₂.1) hle
    have hosc_le : ∀ τ ∈ Icc (0 : ℝ) t, gradOsc g D τ ≤ L * τ ^ ν := by
      intro τ hτ
      rw [gradOsc_def]
      refine Real.sSup_le (fun d₀ hd₀ ↦ ?_) (mul_nonneg hL (Real.rpow_nonneg hτ.1 ν))
      rcases hd₀ with ⟨u, hu, v, hv, huv, rfl⟩
      exact (hhold u hu v hv).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) huv hν₀) hL)
    rcases hd with ⟨x, hx, y, hy, α, hα, hxy, rfl⟩
    have hD_sub := abs_comb_div_le_integral_gradOsc hD_conv hf' ht_pos
      (fun τ hτ ↦ hbdd_osc τ hτ.1) hx hy hα hxy
    have hrpow_int : IntervalIntegrable (fun τ : ℝ ↦ L * τ ^ ν) volume 0 t :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ν)).const_mul L
    have hint_le : ∫ τ in (0 : ℝ)..t, gradOsc g D τ ≤ ∫ τ in (0 : ℝ)..t, L * τ ^ ν :=
      intervalIntegral.integral_mono_on ht_pos.le hmono_osc.intervalIntegrable hrpow_int hosc_le
    have hrpow_eval : ∫ τ in (0 : ℝ)..t, L * τ ^ ν = (L / (1 + ν)) * t ^ (1 + ν) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < ν))]
      have h1p : ν + 1 = 1 + ν := by ring
      rw [h1p, Real.zero_rpow h1p_pos.ne', sub_zero]
      ring
    exact hD_sub.trans (hint_le.trans_eq hrpow_eval)

/-- Hölder-gradient specialization of `globalCurvatureBound_le_integral_gradOsc`: if
`‖g x - g y‖ ≤ L * ‖x - y‖ ^ ν` on convex `D` (`0 ≤ ν`, `0 ≤ L`), then
`globalCurvatureBound f D t ≤ (L / (1 + ν)) * t ^ (1 + ν)` for every `t ≥ 0`. -/
theorem globalCurvatureBound_le_of_holderGrad {f : E → ℝ} {g : E → StrongDual ℝ E}
    {D : Set E} (hD_conv : Convex ℝ D)
    (hf' : ∀ x ∈ D, HasFDerivWithinAt f (g x) D x)
    {ν L : ℝ} (hν₀ : 0 ≤ ν) (hL : 0 ≤ L)
    (hhold : ∀ x ∈ D, ∀ y ∈ D, ‖g x - g y‖ ≤ L * ‖x - y‖ ^ ν)
    {t : ℝ} (ht : 0 ≤ t) :
    globalCurvatureBound f D t ≤ (L / (1 + ν)) * t ^ (1 + ν) := by
  have h1p_pos : 0 < 1 + ν := by linarith
  rw [globalCurvatureBound_def]
  exact Real.sSup_le
    (fun _ hd ↦ mem_globalCurvatureSet_le_of_holderGrad hD_conv hf' hν₀ hL hhold ht hd)
    (mul_nonneg (div_nonneg hL h1p_pos.le) (Real.rpow_nonneg ht _))

/-- Every Hölder-gradient function (`0 < ν` or `L = 0`) on a nonempty convex set `D` satisfies
`HasGlobalCurvatureDom f D`. -/
theorem hasGlobalCurvatureDom_of_holderGrad {f : E → ℝ} {g : E → StrongDual ℝ E}
    {D : Set E} (hD_conv : Convex ℝ D) (hD_ne : D.Nonempty)
    (hf' : ∀ x ∈ D, HasFDerivWithinAt f (g x) D x)
    {ν L : ℝ} (hν₀ : 0 ≤ ν) (hL : 0 ≤ L)
    (hhold : ∀ x ∈ D, ∀ y ∈ D, ‖g x - g y‖ ≤ L * ‖x - y‖ ^ ν)
    (hreg : 0 < ν ∨ L = 0) :
    HasGlobalCurvatureDom f D := by
  refine ⟨hD_conv, hD_ne, fun t ht ↦ ?_, ?_⟩
  · exact ⟨(L / (1 + ν)) * t ^ (1 + ν), fun _ hd ↦
      mem_globalCurvatureSet_le_of_holderGrad hD_conv hf' hν₀ hL hhold ht.1 hd⟩
  · have hbound : ∀ τ : ℝ, 0 < τ →
        globalCurvatureBound f D τ / τ ≤ (L / (1 + ν)) * τ ^ ν := by
      intro τ hτ
      have h1 := globalCurvatureBound_le_of_holderGrad hD_conv hf' hν₀ hL hhold hτ.le
      have hrpow : τ ^ (1 + ν) = τ * τ ^ ν := by
        rw [Real.rpow_add hτ, Real.rpow_one]
      rw [div_le_iff₀ hτ]
      calc globalCurvatureBound f D τ
          ≤ (L / (1 + ν)) * τ ^ (1 + ν) := h1
        _ = (L / (1 + ν)) * τ ^ ν * τ := by rw [hrpow]; ring
    have hupper : Tendsto (fun τ : ℝ ↦ (L / (1 + ν)) * τ ^ ν) (𝓝[>] 0) (𝓝 0) := by
      rcases hreg with hν_pos | rfl
      · have hcont : ContinuousAt (fun τ : ℝ ↦ (L / (1 + ν)) * τ ^ ν) 0 :=
          continuousAt_const.mul (Real.continuous_rpow_const hν₀).continuousAt
        have h0 : (L / (1 + ν)) * (0 : ℝ) ^ ν = 0 := by
          rw [Real.zero_rpow hν_pos.ne', mul_zero]
        simpa [h0] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      · simp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (eventually_nhdsWithin_of_forall fun τ hτ ↦
        div_nonneg (globalCurvatureBound_nonneg f D τ) (le_of_lt hτ))
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ hbound τ hτ)

end GradOsc

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Quadratic lower scaling** (without convexity): for any `t ∈ curvatureDomain D` and
`β ∈ [0, 1]`, `β ^ 2 * globalCurvatureBound f D t ≤ globalCurvatureBound f D (β * t)`. -/
theorem globalCurvatureBound_smul_ge {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D)
    {t β : ℝ} (ht : t ∈ curvatureDomain D) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    β ^ 2 * globalCurvatureBound f D t ≤ globalCurvatureBound f D (β * t) := by
  have hstep : ∀ ⦃s η : ℝ⦄, s ∈ curvatureDomain D → 1 / 2 < η → η ≤ 1 →
      η ^ 2 * globalCurvatureBound f D s ≤ globalCurvatureBound f D (η * s) := by
    intro s η hs hη_gt hη_le
    rcases hη_le.eq_or_lt with rfl | hη_lt
    · simp
    · rcases (globalCurvatureBound_nonneg f D s).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero]; exact globalCurvatureBound_nonneg _ _ _
      · have hη_pos : 0 < η := by linarith
        have hη_half : 0 < η - 1 / 2 := by linarith
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        set δ : ℝ := ε * (η - 1 / 2) / (2 * η ^ 2)
        have hδ : 0 < δ := div_pos (mul_pos hε hη_half) (mul_pos two_pos (sq_pos_of_pos hη_pos))
        have hlt : globalCurvatureBound f D s - δ < globalCurvatureBound f D s := by linarith
        have hne : (globalCurvatureSet f D s).Nonempty :=
          ⟨0, zero_mem_globalCurvatureSet h.nonempty hs.1⟩
        obtain ⟨d, hd, hdm⟩ := exists_lt_of_lt_csSup hne hlt
        rcases hd with ⟨u₁, hu₁, u₂, hu₂, α₀, hα₀, hnorm₀, rfl⟩
        have hex : ∃ u₁' ∈ D, ∃ u₂' ∈ D, ∃ α ∈ Ioc (0 : ℝ) (1 / 2), ‖u₁' - u₂'‖ ≤ s ∧
            globalCurvatureBound f D s - δ <
              |α * f u₁' + (1 - α) * f u₂' - f (α • u₁' + (1 - α) • u₂')| /
                (α * (1 - α)) := by
          by_cases hle : α₀ ≤ 1 / 2
          · exact ⟨u₁, hu₁, u₂, hu₂, α₀, ⟨hα₀.1, hle⟩, hnorm₀, hdm⟩
          · refine ⟨u₂, hu₂, u₁, hu₁, 1 - α₀, ⟨sub_pos.2 hα₀.2, by linarith⟩,
              by rwa [norm_sub_rev], ?_⟩
            have h1 : 1 - (1 - α₀) = α₀ := by ring
            have hcomb : (1 - α₀) • u₂ + α₀ • u₁ = α₀ • u₁ + (1 - α₀) • u₂ := add_comm _ _
            have hnum : (1 - α₀) * f u₂ + α₀ * f u₁ - f (α₀ • u₁ + (1 - α₀) • u₂) =
                α₀ * f u₁ + (1 - α₀) * f u₂ - f (α₀ • u₁ + (1 - α₀) • u₂) := by ring
            rw [h1, hcomb, hnum, mul_comm (1 - α₀) α₀]
            exact hdm
        obtain ⟨v₁, hv₁, v₂, hv₂, α, hα, hnorm, hgap⟩ := hex
        have hα_lt : α < η := hα.2.trans_lt hη_gt
        set γ : ℝ := α / η
        have hγ : γ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hα.1 hη_pos, (div_lt_one hη_pos).2 hα_lt⟩
        let vη : E := η • v₁ + (1 - η) • v₂
        let vα : E := α • v₁ + (1 - α) • v₂
        have hvη_mem : vη ∈ D := h.convex hv₁ hv₂ hη_pos.le (sub_nonneg.2 hη_lt.le) (by ring)
        have hnorm_vη : ‖vη - v₂‖ ≤ η * s := by
          have hsub : vη - v₂ = η • (v₁ - v₂) := by dsimp only [vη]; module
          rw [hsub, norm_smul, Real.norm_of_nonneg hη_pos.le]
          exact mul_le_mul_of_nonneg_left hnorm hη_pos.le
        have hvα_eq : γ • vη + (1 - γ) • v₂ = vα := by
          have heq1 : γ * η = α := div_mul_cancel₀ α hη_pos.ne'
          have heq2 : γ * (1 - η) + (1 - γ) = 1 - α := by
            linarith [show γ * (1 - η) + (1 - γ) = 1 - γ * η by ring]
          dsimp only [vη, vα]
          calc γ • (η • v₁ + (1 - η) • v₂) + (1 - γ) • v₂
              = (γ * η) • v₁ + (γ * (1 - η) + (1 - γ)) • v₂ := by module
            _ = α • v₁ + (1 - α) • v₂ := by rw [heq1, heq2]
        have h1 : |η * f v₁ + (1 - η) * f v₂ - f vη| ≤
            η * (1 - η) * globalCurvatureBound f D s := by
          have hmem := le_globalCurvatureBound (h.bddAbove hs) hv₁ hv₂ ⟨hη_pos, hη_lt⟩ hnorm
          rwa [div_le_iff₀ (mul_pos hη_pos (sub_pos.2 hη_lt)), mul_comm _ (η * (1 - η))] at hmem
        have h2 : |γ * f vη + (1 - γ) * f v₂ - f vα| ≤
            γ * (1 - γ) * globalCurvatureBound f D (η * s) := by
          have hηs : η * s ∈ curvatureDomain D := mul_mem_curvatureDomain hs hη_pos.le hη_lt.le
          have hmem := le_globalCurvatureBound (h.bddAbove hηs) hvη_mem hv₂ hγ hnorm_vη
          rw [hvα_eq] at hmem
          rwa [div_le_iff₀ (mul_pos hγ.1 (sub_pos.2 hγ.2)), mul_comm _ (γ * (1 - γ))] at hmem
        have htri : α * (1 - α) * (globalCurvatureBound f D s - δ) <
            γ * |η * f v₁ + (1 - η) * f v₂ - f vη| + |γ * f vη + (1 - γ) * f v₂ - f vα| := by
          have hα1 : 0 < α * (1 - α) := mul_pos hα.1 (by linarith [hα.2])
          have hlt' : α * (1 - α) * (globalCurvatureBound f D s - δ) <
              |α * f v₁ + (1 - α) * f v₂ - f vα| := by
            rwa [lt_div_iff₀ hα1, mul_comm _ (α * (1 - α))] at hgap
          have hsplit : α * f v₁ + (1 - α) * f v₂ - f vα =
              γ * (η * f v₁ + (1 - η) * f v₂ - f vη) + (γ * f vη + (1 - γ) * f v₂ - f vα) := by
            have hγε : γ * η = α := div_mul_cancel₀ α hη_pos.ne'
            have hε2 : γ * (1 - η) + (1 - γ) = 1 - α := by
              linarith [show γ * (1 - η) + (1 - γ) = 1 - γ * η by ring]
            linear_combination -f v₁ * hγε - f v₂ * hε2
          calc α * (1 - α) * (globalCurvatureBound f D s - δ)
              < |γ * (η * f v₁ + (1 - η) * f v₂ - f vη) +
                  (γ * f vη + (1 - γ) * f v₂ - f vα)| := hsplit ▸ hlt'
            _ ≤ |γ * (η * f v₁ + (1 - η) * f v₂ - f vη)| +
                  |γ * f vη + (1 - γ) * f v₂ - f vα| := abs_add_le _ _
            _ = γ * |η * f v₁ + (1 - η) * f v₂ - f vη| +
                  |γ * f vη + (1 - γ) * f v₂ - f vα| := by rw [abs_mul, abs_of_nonneg hγ.1.le]
        have hcomb_bound : α * (1 - α) * (globalCurvatureBound f D s - δ) ≤
            α * (1 - η) * globalCurvatureBound f D s +
              γ * (1 - γ) * globalCurvatureBound f D (η * s) := by
          have h1' := mul_le_mul_of_nonneg_left h1 hγ.1.le
          have hγα : γ * (η * (1 - η)) = α * (1 - η) := by
            dsimp only [γ]; field_simp [hη_pos.ne']
          rw [← mul_assoc, hγα] at h1'
          linarith
        have hrhs_eq : γ * (1 - γ) = α * (η - α) / η ^ 2 := by
          dsimp only [γ]; field_simp [hη_pos.ne']
        rw [hrhs_eq] at hcomb_bound
        have hdiff_pos : 0 < α * (η - α) := mul_pos hα.1 (sub_pos.2 hα_lt)
        have hmul_η : α * (η - α) * (η ^ 2 * globalCurvatureBound f D s) ≤
            α * (η - α) * globalCurvatureBound f D (η * s) + η ^ 2 * (α * (1 - α) * δ) := by
          have h2' := mul_le_mul_of_nonneg_left hcomb_bound (sq_nonneg η)
          have hcancel : η ^ 2 * (α * (η - α) / η ^ 2 * globalCurvatureBound f D (η * s)) =
              α * (η - α) * globalCurvatureBound f D (η * s) := by
            field_simp [hη_pos.ne']
          rw [mul_add, hcancel] at h2'
          nlinarith
        have hdiv_step : η ^ 2 * globalCurvatureBound f D s ≤
            globalCurvatureBound f D (η * s) + η ^ 2 * (1 - α) / (η - α) * δ := by
          rw [← le_div_iff₀' hdiff_pos] at hmul_η
          refine hmul_η.trans_eq ?_
          have hα_ne : α ≠ 0 := hα.1.ne'
          have hsub_ne : η - α ≠ 0 := (sub_pos.2 hα_lt).ne'
          field_simp [hα_ne, hsub_ne]
        have hsep : η ^ 2 * (1 - α) / (η - α) * δ ≤ ε / 2 := by
          have h1mα : 1 - α ≤ 1 := by linarith [hα.1]
          have hden : η - 1 / 2 ≤ η - α := by linarith [hα.2]
          have hfrac : (1 - α) / (η - α) ≤ 1 / (η - 1 / 2) :=
            div_le_div₀ zero_le_one h1mα hη_half hden
          have hmul : η ^ 2 * (1 - α) / (η - α) * δ ≤ η ^ 2 * (1 / (η - 1 / 2)) * δ := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfrac (sq_nonneg η)) hδ.le
          refine hmul.trans_eq ?_
          dsimp only [δ]
          have hη_ne : η ≠ 0 := hη_pos.ne'
          have hhalf_ne : η - 1 / 2 ≠ 0 := hη_half.ne'
          calc η ^ 2 * (1 / (η - 1 / 2)) * (ε * (η - 1 / 2) / (2 * η ^ 2))
              = (η ^ 2 / η ^ 2) * ((η - 1 / 2) / (η - 1 / 2)) * (ε / 2) := by ring
            _ = 1 * 1 * (ε / 2) := by rw [div_self (pow_ne_zero 2 hη_ne), div_self hhalf_ne]
            _ = ε / 2 := by ring
        linarith
  rcases hβ₀.eq_or_lt with rfl | hβ_pos
  · simp
  · rcases lt_or_ge (1 / 2 : ℝ) β with hgt | _
    · exact hstep ht hgt hβ₁
    · have hlim : Tendsto (fun n : ℕ ↦ β ^ ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hcomp : Tendsto (fun n : ℕ ↦ β ^ ((1 : ℝ) / ((n : ℝ) + 1)))
            atTop (𝓝 (β ^ (0 : ℝ))) :=
          (Real.continuousAt_const_rpow hβ_pos.ne').tendsto.comp hinv
        simpa [Real.rpow_zero] using hcomp
      obtain ⟨N, hN⟩ := (hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
      let k : ℕ := N + 1
      let η : ℝ := β ^ (1 / (k : ℝ))
      have hk_pos : 0 < (k : ℝ) := by exact_mod_cast Nat.succ_pos N
      have hη_gt : 1 / 2 < η := by simpa [k, η] using hN
      have hβ_lt1 : β ≤ 1 := hβ₁
      have hη_le : η ≤ 1 := Real.rpow_le_one hβ_pos.le hβ_lt1 (div_nonneg zero_le_one hk_pos.le)
      have hη_pow : η ^ k = β := by
        dsimp only [η]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le, one_div_mul_cancel hk_pos.ne',
          Real.rpow_one]
      have hind : ∀ m : ℕ, ∀ s ∈ curvatureDomain D,
          (η ^ m) ^ 2 * globalCurvatureBound f D s ≤ globalCurvatureBound f D (η ^ m * s) := by
        intro m
        induction m with
        | zero => intro s _; simp
        | succ m ihm =>
          intro s hs
          have hη_nn : 0 ≤ η := by linarith
          have hηm_nn : 0 ≤ η ^ m := pow_nonneg hη_nn m
          have hηm_le : η ^ m ≤ 1 := pow_le_one₀ hη_nn hη_le
          have hs' : η ^ m * s ∈ curvatureDomain D := mul_mem_curvatureDomain hs hηm_nn hηm_le
          have h1 := hstep hs' hη_gt hη_le
          have h2 := ihm s hs
          calc (η ^ (m + 1)) ^ 2 * globalCurvatureBound f D s
              = η ^ 2 * ((η ^ m) ^ 2 * globalCurvatureBound f D s) := by ring
            _ ≤ η ^ 2 * globalCurvatureBound f D (η ^ m * s) :=
                mul_le_mul_of_nonneg_left h2 (sq_nonneg η)
            _ ≤ globalCurvatureBound f D (η * (η ^ m * s)) := h1
            _ = globalCurvatureBound f D (η ^ (m + 1) * s) := by ring_nf
      simpa [hη_pow] using hind k t ht

/-- Continuity of `globalCurvatureBound f D` on `curvatureDomain D` under
`HasGlobalCurvatureDom`. -/
theorem continuousOn_globalCurvatureBound {f : E → ℝ} {D : Set E}
    (h : HasGlobalCurvatureDom f D) :
    ContinuousOn (globalCurvatureBound f D) (curvatureDomain D) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases ht₀.1.eq_or_lt with h0 | ht₀_pos
  · rw [← h0, globalCurvatureBound_zero]
    have htend : Tendsto (fun t : ℝ ↦ globalCurvatureBound f D t) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t * (globalCurvatureBound f D t / t))
          (𝓝[>] 0) (𝓝 (0 * 0)) :=
        (continuousWithinAt_id.tendsto).mul h.tendsto_div_zero
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_ne : t ≠ 0 := ne_of_gt ht
      field_simp [ht_ne]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (htend (Metric.ball_mem_nhds 0 hε))
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (globalCurvatureBound_nonneg f D t)]
    rcases ht.1.eq_or_lt with ht0 | ht_pos
    · simpa [← ht0] using hε
    · have hmem : t ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 :=
        ⟨by simpa [← h0] using hdist, ht_pos⟩
      have hb : globalCurvatureBound f D t ∈ Metric.ball (0 : ℝ) ε := hball hmem
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (globalCurvatureBound_nonneg f D t)] at hb
  · have hμ_nn : 0 ≤ globalCurvatureBound f D t₀ := globalCurvatureBound_nonneg f D t₀
    rcases hμ_nn.eq_or_lt with h0 | hμ_pos
    · refine ⟨t₀ / 2, half_pos ht₀_pos, fun t ht hdist ↦ ?_⟩
      have ht_pos : 0 < t := by
        rw [Real.dist_eq, abs_lt] at hdist
        linarith
      have hle_zero : globalCurvatureBound f D t = 0 := by
        refine le_antisymm ?_ (globalCurvatureBound_nonneg f D t)
        rcases le_total t t₀ with hle | hge
        · exact (h.mono hle).trans_eq h0.symm
        · have hsmul := globalCurvatureBound_smul_ge h ht (div_pos ht₀_pos ht_pos).le
            ((div_le_one ht_pos).2 hge)
          rw [div_mul_cancel₀ _ ht_pos.ne', ← h0] at hsmul
          have hpos_sq : 0 < (t₀ / t) ^ 2 := sq_pos_of_pos (div_pos ht₀_pos ht_pos)
          exact nonpos_of_mul_nonpos_right hsmul hpos_sq
      rw [Real.dist_eq, hle_zero, ← h0, sub_zero, abs_zero]
      exact hε
    · have hcont_left :
          ContinuousAt (fun t : ℝ ↦ (t / t₀) ^ 2 * globalCurvatureBound f D t₀) t₀ :=
        ((continuousAt_id.div_const t₀).pow 2).mul continuousAt_const
      have hval_left :
          (t₀ / t₀) ^ 2 * globalCurvatureBound f D t₀ = globalCurvatureBound f D t₀ := by
        simp [div_self ht₀_pos.ne']
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont_left ε hε
      let δ : ℝ := min (t₀ / 2) δ₁
      have hδ : 0 < δ := lt_min (half_pos ht₀_pos) hδ₁
      refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
      have ht_pos : 0 < t := by
        have h1 : dist t t₀ < t₀ / 2 := hdist.trans_le (min_le_left _ _)
        rw [Real.dist_eq, abs_lt] at h1
        linarith
      have h1 :
          dist ((t / t₀) ^ 2 * globalCurvatureBound f D t₀) (globalCurvatureBound f D t₀) < ε := by
        have hball' := hball₁ (hdist.trans_le (min_le_right _ _))
        rwa [hval_left] at hball'
      rw [Real.dist_eq, abs_lt] at h1 ⊢
      rcases le_total t t₀ with hle | hge
      · have hlow := globalCurvatureBound_smul_ge h ht₀ (div_pos ht_pos ht₀_pos).le
          ((div_le_one ht₀_pos).2 hle)
        rw [div_mul_cancel₀ _ ht₀_pos.ne'] at hlow
        have hup : globalCurvatureBound f D t ≤ globalCurvatureBound f D t₀ := h.mono hle
        constructor <;> linarith
      · have hsmul := globalCurvatureBound_smul_ge h ht (div_pos ht₀_pos ht_pos).le
          ((div_le_one ht_pos).2 hge)
        rw [div_mul_cancel₀ _ ht_pos.ne'] at hsmul
        have hup : globalCurvatureBound f D t ≤ (t / t₀) ^ 2 * globalCurvatureBound f D t₀ := by
          have hpos_sq : 0 < (t₀ / t) ^ 2 := sq_pos_of_pos (div_pos ht₀_pos ht_pos)
          have hinv : ((t / t₀) ^ 2) * ((t₀ / t) ^ 2) = 1 := by
            field_simp [ht₀_pos.ne', ht_pos.ne']
          nlinarith [mul_le_mul_of_nonneg_left hsmul (sq_nonneg (t / t₀))]
        have hlow : globalCurvatureBound f D t₀ ≤ globalCurvatureBound f D t := h.mono hge
        constructor <;> linarith

/-- Positivity dichotomy for `globalCurvatureBound`: if `globalCurvatureBound f D t₀ > 0` for
some `t₀ ∈ curvatureDomain D`, then `globalCurvatureBound f D t > 0` for every `t > 0`. -/
theorem globalCurvatureBound_pos_of_pos {f : E → ℝ} {D : Set E} (h : HasGlobalCurvatureDom f D)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ curvatureDomain D) (hμ₀ : 0 < globalCurvatureBound f D t₀)
    (ht_pos : 0 < t) :
    0 < globalCurvatureBound f D t := by
  rcases le_total t t₀ with hle | hge
  · have ht₀_pos : 0 < t₀ := lt_of_lt_of_le ht_pos hle
    have hlow := globalCurvatureBound_smul_ge h ht₀ (div_pos ht_pos ht₀_pos).le
      ((div_le_one ht₀_pos).2 hle)
    rw [div_mul_cancel₀ _ ht₀_pos.ne'] at hlow
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos (div_pos ht_pos ht₀_pos)) hμ₀) hlow
  · exact hμ₀.trans_le (h.mono hge)

/-- **Convex linear upper scaling**: when `D = Set.univ` and `f` is convex on `E`,
`globalCurvatureBound f Set.univ (β * r) ≤ β * globalCurvatureBound f Set.univ r`
for all `r ≥ 0` and `β ∈ [0, 1]`. -/
theorem globalCurvatureBound_smul_le_of_convexOn {f : E → ℝ} (h : HasGlobalCurvatureDom f univ)
    (hconv : ConvexOn ℝ univ f) {r β : ℝ} (hr : 0 ≤ r) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    globalCurvatureBound f univ (β * r) ≤ β * globalCurvatureBound f univ r := by
  rcases hβ₀.eq_or_lt with rfl | hβ_pos
  · simp
  · rcases hβ₁.eq_or_lt with rfl | hβ_lt
    · simp
    · set γ : ℝ := β⁻¹ - 1
      have hγ_pos : 0 < γ := sub_pos.2 (one_lt_inv₀ hβ_pos |>.2 hβ_lt)
      have h1pγ : 1 + γ = β⁻¹ := by dsimp only [γ]; ring
      have h1pγ_pos : 0 < 1 + γ := by linarith
      let t : ℝ := β * r
      have ht : 0 ≤ t := mul_nonneg hβ_pos.le hr
      have hmain : (1 + γ) * globalCurvatureBound f univ t ≤
          globalCurvatureBound f univ ((1 + γ) * t) := by
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        have hlt : globalCurvatureBound f univ t - ε / (1 + γ) < globalCurvatureBound f univ t := by
          linarith [div_pos hε h1pγ_pos]
        have hne : (globalCurvatureSet f univ t).Nonempty :=
          ⟨0, zero_mem_globalCurvatureSet h.nonempty ht⟩
        obtain ⟨d, hd, hdm⟩ := exists_lt_of_lt_csSup hne hlt
        rcases hd with ⟨u₁, _, u₂, _, α, hα, hnorm, rfl⟩
        let uα : E := α • u₁ + (1 - α) • u₂
        let w₁ : E := u₁ + γ • (u₁ - uα)
        let w₂ : E := u₂ + γ • (u₂ - uα)
        have hw_diff : w₁ - w₂ = (1 + γ) • (u₁ - u₂) := by
          dsimp only [w₁, w₂]; module
        have hw_norm : ‖w₁ - w₂‖ ≤ (1 + γ) * t := by
          rw [hw_diff, norm_smul, Real.norm_of_nonneg h1pγ_pos.le]
          exact mul_le_mul_of_nonneg_left hnorm h1pγ_pos.le
        have hw_comb : α • w₁ + (1 - α) • w₂ = uα := by
          dsimp only [w₁, w₂, uα]; module
        have hconv_i : ∀ i : E, f (i + γ • (i - uα)) ≥ f i + γ * (f i - f uα) := by
          intro i
          have h1p : 1 / (1 + γ) + γ / (1 + γ) = 1 := by field_simp [h1pγ_pos.ne']
          have hs1 : 1 / (1 + γ) + 1 / (1 + γ) * γ = 1 := by field_simp [h1pγ_pos.ne']
          have hs2 : 1 / (1 + γ) * γ = γ / (1 + γ) := by ring
          have heq : i = (1 / (1 + γ)) • (i + γ • (i - uα)) + (γ / (1 + γ)) • uα := by
            calc i = (1 : ℝ) • i := (one_smul ℝ i).symm
              _ = (1 / (1 + γ) + 1 / (1 + γ) * γ) • i +
                    (γ / (1 + γ) - 1 / (1 + γ) * γ) • uα := by
                  rw [hs1, hs2, sub_self, zero_smul, add_zero]
              _ = (1 / (1 + γ)) • (i + γ • (i - uα)) + (γ / (1 + γ)) • uα := by module
          have hc := hconv.2 (mem_univ (i + γ • (i - uα))) (mem_univ uα)
            (div_nonneg zero_le_one h1pγ_pos.le) (div_nonneg hγ_pos.le h1pγ_pos.le) h1p
          rw [← heq] at hc
          simp only [smul_eq_mul] at hc
          have hmul := mul_le_mul_of_nonneg_left hc h1pγ_pos.le
          have hc1 : (1 + γ) * (1 / (1 + γ)) = 1 := by field_simp [h1pγ_pos.ne']
          have hc2 : (1 + γ) * (γ / (1 + γ)) = γ := by field_simp [h1pγ_pos.ne']
          rw [mul_add, ← mul_assoc, ← mul_assoc, hc1, hc2, one_mul] at hmul
          linarith
        have hw_bound : (1 + γ) * (|α * f u₁ + (1 - α) * f u₂ - f uα| / (α * (1 - α))) ≤
            globalCurvatureBound f univ ((1 + γ) * t) := by
          have hprod : 0 < α * (1 - α) := mul_pos hα.1 (sub_pos.2 hα.2)
          have hnn_u : 0 ≤ α * f u₁ + (1 - α) * f u₂ - f uα := by
            have hc := hconv.2 (mem_univ u₁) (mem_univ u₂) hα.1.le (sub_nonneg.2 hα.2.le) (by ring)
            simp only [smul_eq_mul] at hc
            linarith
          have hmem_w := le_globalCurvatureBound (h.bddAbove_univ ((1 + γ) * t)) (mem_univ w₁)
            (mem_univ w₂) hα hw_norm
          rw [hw_comb] at hmem_w
          have hw1 := hconv_i u₁
          have hw2 := hconv_i u₂
          have hnn_w : (1 + γ) * (α * f u₁ + (1 - α) * f u₂ - f uα) ≤
              α * f w₁ + (1 - α) * f w₂ - f uα := by
            nlinarith [mul_le_mul_of_nonneg_left hw1 hα.1.le,
              mul_le_mul_of_nonneg_left hw2 (sub_nonneg.2 hα.2.le)]
          have habs_w : (1 + γ) * |α * f u₁ + (1 - α) * f u₂ - f uα| ≤
              |α * f w₁ + (1 - α) * f w₂ - f uα| := by
            rw [abs_of_nonneg hnn_u]
            exact hnn_w.trans (le_abs_self _)
          have hdiv := div_le_div_of_nonneg_right habs_w hprod.le
          simpa [mul_div_assoc] using hdiv.trans hmem_w
        have hmul_gap : (1 + γ) * (globalCurvatureBound f univ t - ε / (1 + γ)) <
            (1 + γ) * (|α * f u₁ + (1 - α) * f u₂ - f uα| / (α * (1 - α))) :=
          mul_lt_mul_of_pos_left hdm h1pγ_pos
        have heq_eps : (1 + γ) * (globalCurvatureBound f univ t - ε / (1 + γ)) =
            (1 + γ) * globalCurvatureBound f univ t - ε := by
          field_simp [h1pγ_pos.ne']
        linarith
      have heq : (1 + γ) * t = r := by dsimp only [t]; rw [h1pγ, inv_mul_cancel_left₀ hβ_pos.ne']
      rw [heq, h1pγ] at hmain
      calc globalCurvatureBound f univ (β * r)
          = β * (β⁻¹ * globalCurvatureBound f univ t) := by
              dsimp only [t]; rw [← mul_assoc, mul_inv_cancel₀ hβ_pos.ne', one_mul]
        _ ≤ β * globalCurvatureBound f univ r := mul_le_mul_of_nonneg_left hmain hβ_pos.le

private lemma not_isBounded_univ_of_nontrivial [Nontrivial E] :
    ¬ Bornology.IsBounded (univ : Set E) := by
  intro hbd
  rw [Metric.isBounded_iff] at hbd
  obtain ⟨C, hC⟩ := hbd
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hle := hC (mem_univ (((max C 0 + 1) / ‖u‖) • u)) (mem_univ 0)
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hnu.ne'] at hle
  linarith [le_max_left C 0]

/-- If `globalCurvatureBound f Set.univ t₀ > 0` for some `t₀`, then `E` is nontrivial (so
`Set.univ` is unbounded) and every `t ≥ 0` belongs to `curvatureDomain Set.univ`. -/
theorem mem_curvatureDomain_univ_of_pos {f : E → ℝ} {t₀ t : ℝ}
    (hμ₀ : 0 < globalCurvatureBound f univ t₀) (ht : 0 ≤ t) :
    t ∈ curvatureDomain (univ : Set E) := by
  refine ⟨ht, fun hbd ↦ ?_⟩
  exfalso
  rcases subsingleton_or_nontrivial E with _ | _
  · have hzero : globalCurvatureBound f univ t₀ = 0 := by
      rw [globalCurvatureBound_def]
      refine le_antisymm (Real.sSup_le (fun d hd ↦ ?_) le_rfl)
        (Real.sSup_nonneg fun d hd ↦ globalCurvatureSet_nonneg hd)
      rcases hd with ⟨x, _, y, _, α, _, _, rfl⟩
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      have hc : α • x + (1 - α) • x = x := by module
      have hn' : α * f x + (1 - α) * f x - f x = 0 := by ring
      rw [hc, hn', abs_zero, zero_div]
    linarith
  · exact not_isBounded_univ_of_nontrivial hbd

/-- Strict monotonicity on `[0, ∞)` of `globalCurvatureBound f Set.univ` when `f` is convex on `E`
and not affine (i.e. `globalCurvatureBound f Set.univ` is not identically zero). -/
theorem strictMonoOn_globalCurvatureBound_of_convexOn {f : E → ℝ}
    (h : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀) :
    StrictMonoOn (globalCurvatureBound f univ) (Ici 0) := by
  obtain ⟨t₀, hμ₀⟩ := hne
  have ht₀_pos : 0 < t₀ := by
    by_contra hle
    have : globalCurvatureBound f univ t₀ ≤ 0 :=
      (h.mono (not_lt.1 hle)).trans_eq (globalCurvatureBound_zero f univ)
    linarith
  have ht₀_mem : t₀ ∈ curvatureDomain (univ : Set E) :=
    mem_curvatureDomain_univ_of_pos hμ₀ ht₀_pos.le
  intro t₁ ht₁ t₂ ht₂ hlt
  have hpos₂ : 0 < globalCurvatureBound f univ t₂ :=
    globalCurvatureBound_pos_of_pos h ht₀_mem hμ₀ (lt_of_le_of_lt ht₁ hlt)
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · rwa [globalCurvatureBound_zero]
  · have ht₂_pos : 0 < t₂ := ht₁_pos.trans hlt
    have hsmul := globalCurvatureBound_smul_le_of_convexOn h hconv ht₂_pos.le
      (div_pos ht₁_pos ht₂_pos).le ((div_le_one ht₂_pos).2 hlt.le)
    rw [div_mul_cancel₀ _ ht₂_pos.ne'] at hsmul
    have hlt1 : t₁ / t₂ < 1 := (div_lt_one ht₂_pos).2 hlt
    exact hsmul.trans_lt ((mul_lt_iff_lt_one_left hpos₂).2 hlt1)

/-- Divergence to `+∞` as `t → ∞` of `globalCurvatureBound f Set.univ` when `f` is convex on `E`
and not affine. -/
theorem tendsto_globalCurvatureBound_atTop {f : E → ℝ}
    (h : HasGlobalCurvatureDom f univ) (hconv : ConvexOn ℝ univ f)
    (hne : ∃ t₀ : ℝ, 0 < globalCurvatureBound f univ t₀) :
    Tendsto (globalCurvatureBound f univ) atTop atTop := by
  obtain ⟨t₀, hμ₀⟩ := hne
  have ht₀_pos : 0 < t₀ := by
    by_contra hle
    have : globalCurvatureBound f univ t₀ ≤ 0 :=
      (h.mono (not_lt.1 hle)).trans_eq (globalCurvatureBound_zero f univ)
    linarith
  have hslope_pos : 0 < globalCurvatureBound f univ t₀ / t₀ := div_pos hμ₀ ht₀_pos
  have hlin : Tendsto (fun t : ℝ ↦ (globalCurvatureBound f univ t₀ / t₀) * t) atTop atTop :=
    Tendsto.const_mul_atTop hslope_pos tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hlin
  refine eventually_atTop.2 ⟨t₀, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht₀_pos.trans_le ht
  have hsmul := globalCurvatureBound_smul_le_of_convexOn h hconv ht_pos.le
    (div_pos ht₀_pos ht_pos).le ((div_le_one ht_pos).2 ht)
  rw [div_mul_cancel₀ _ ht_pos.ne'] at hsmul
  have hmul := mul_le_mul_of_nonneg_left hsmul (div_pos ht_pos ht₀_pos).le
  have hlhs : (t / t₀) * globalCurvatureBound f univ t₀ =
      globalCurvatureBound f univ t₀ / t₀ * t := by ring
  have hrhs : (t / t₀) * ((t₀ / t) * globalCurvatureBound f univ t) =
      globalCurvatureBound f univ t := by
    field_simp [ht₀_pos.ne', ht_pos.ne']
  dsimp only
  linarith [hmul, hlhs, hrhs]

end Scaling

end Optimization

end
