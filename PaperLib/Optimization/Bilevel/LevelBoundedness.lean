/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local Uniform Level-Boundedness on a Subset and Fiber Attainment

Reusable variational-analysis infrastructure for parametric extended-real functions on real
normed spaces:

1. **Subset local uniform level-boundedness (`IsLevelBoundedLocallyUniformlyOn`)**:
   definitional and norm-radius characterizations, equivalence with
   `VariationalAnalysis.IsLevelBoundedLocallyUniformly` on `Set.univ`, subset monotonicity,
   stability under bounded-below and nonnegative perturbations, and the superlevel dual.
2. **Fiber attainment and quadratic Tikhonov regularization**:
   global minimum attainment under a bounded sublevel set (`exists_isMin_of_bounded_sublevel`),
   finite-dimensional fiber attainment and finiteness of `⨅ y : F, g (x₀, y)`
   (`exists_isMin_of_isLevelBoundedLocallyUniformlyOn`), and quadratic Tikhonov
   regularization (`isLevelBoundedLocallyUniformlyOn_add_quad`).
3. **Concrete witnesses on `ℝ × ℝ`**:
   bounded-below oscillatory perturbation (`cos (x * y) + (1 / 2) * y ^ 2`), bilinear failure
   (`x * y`), and the sharp pointwise-coercive non-locally-uniform Rockafellar–Wets example.

## Main declarations

- `Optimization.Bilevel.IsLevelBoundedLocallyUniformlyOn`,
  `Optimization.Bilevel.isLevelBoundedLocallyUniformlyOn_def`,
  `Optimization.Bilevel.isLevelBoundedLocallyUniformlyOn_iff`,
  `Optimization.Bilevel.isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le`,
  `Optimization.Bilevel.isLevelBoundedLocallyUniformlyOn_univ_iff`,
  `Optimization.Bilevel.IsLevelBoundedLocallyUniformlyOn.mono_set`,
  `Optimization.Bilevel.IsLevelBoundedLocallyUniformlyOn.add_bddBelow`,
  `Optimization.Bilevel.IsLevelBoundedLocallyUniformlyOn.add_nonneg`,
  `Optimization.Bilevel.isLevelBoundedLocallyUniformlyOn_neg_iff`.
- `Optimization.Bilevel.exists_isMin_of_bounded_sublevel`,
  `Optimization.Bilevel.exists_isMin_of_isLevelBoundedLocallyUniformlyOn`,
  `Optimization.Bilevel.iInf_ne_top_of_isLevelBoundedLocallyUniformlyOn`,
  `Optimization.Bilevel.iInf_ne_bot_of_isLevelBoundedLocallyUniformlyOn`,
  `Optimization.Bilevel.isLevelBoundedLocallyUniformlyOn_half_norm_sq`,
  `Optimization.Bilevel.isLevelBoundedLocallyUniformlyOn_add_quad`,
  `Optimization.Bilevel.isLevelBoundedLocallyUniformly_add_quad`.
- `Optimization.Bilevel.isLevelBoundedLocallyUniformlyOn_cos_add_quad_witness`,
  `Optimization.Bilevel.not_isLevelBoundedLocallyUniformlyOn_mul_witness`,
  `Optimization.Bilevel.not_isLevelBoundedLocallyUniformlyOn_pointwise_coercive_witness`.

## References

* Risheng Liu, Xuan Liu, Shangzhi Zeng, Jin Zhang, Yixuan Zhang, *Value-Function-based
  Sequential Minimization for Bi-level Optimization*, arXiv:2110.04974 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Optimization.Bilevel

section LevelBoundedOn

/-- Local uniform level-boundedness of `g : E × F → EReal` in the second variable `y : F`
locally uniformly in `x` restricted to a subset `X : Set E`. -/
def IsLevelBoundedLocallyUniformlyOn {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] (g : E × F → EReal) (X : Set E) : Prop :=
  ∀ x₀ ∈ X, ∀ α : ℝ, ∃ V ∈ 𝓝[X] x₀, ∃ B : Set F, Bornology.IsBounded B ∧
    ∀ x ∈ V, ∀ y : F, g (x, y) ≤ (α : EReal) → y ∈ B

/-- Definitional unfolding of `Optimization.Bilevel.IsLevelBoundedLocallyUniformlyOn`. -/
theorem isLevelBoundedLocallyUniformlyOn_def {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] (g : E × F → EReal) (X : Set E) :
    IsLevelBoundedLocallyUniformlyOn g X =
      (∀ x₀ ∈ X, ∀ α : ℝ, ∃ V ∈ 𝓝[X] x₀, ∃ B : Set F, Bornology.IsBounded B ∧
        ∀ x ∈ V, ∀ y : F, g (x, y) ≤ (α : EReal) → y ∈ B) := rfl

@[simp, grind =]
theorem isLevelBoundedLocallyUniformlyOn_iff {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {g : E × F → EReal} {X : Set E} :
    IsLevelBoundedLocallyUniformlyOn g X ↔
      ∀ x₀ ∈ X, ∀ α : ℝ, ∃ V ∈ 𝓝[X] x₀, ∃ B : Set F, Bornology.IsBounded B ∧
        ∀ x ∈ V, ∀ y : F, g (x, y) ≤ (α : EReal) → y ∈ B := Iff.rfl

/-- Norm-radius characterization of `Optimization.Bilevel.IsLevelBoundedLocallyUniformlyOn`. -/
theorem isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {g : E × F → EReal} {X : Set E} :
    IsLevelBoundedLocallyUniformlyOn g X ↔
      ∀ x₀ ∈ X, ∀ α : ℝ, ∃ V ∈ 𝓝[X] x₀, ∃ R : ℝ,
        ∀ x ∈ V, ∀ y : F, g (x, y) ≤ (α : EReal) → ‖y‖ ≤ R := by
  refine ⟨fun h x₀ hx₀ α ↦ ?_, fun h x₀ hx₀ α ↦ ?_⟩
  · obtain ⟨V, hV, B, hB, hsub⟩ := h x₀ hx₀ α
    obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : F)
    exact ⟨V, hV, R, fun x hx y hy ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (hsub x hx y hy)⟩
  · obtain ⟨V, hV, R, hR⟩ := h x₀ hx₀ α
    exact ⟨V, hV, Metric.closedBall (0 : F) R, Metric.isBounded_closedBall, fun x hx y hy ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR x hx y hy⟩

/-- Bridge between `IsLevelBoundedLocallyUniformlyOn g Set.univ` and
`VariationalAnalysis.IsLevelBoundedLocallyUniformly g`. -/
theorem isLevelBoundedLocallyUniformlyOn_univ_iff {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {g : E × F → EReal} :
    IsLevelBoundedLocallyUniformlyOn g Set.univ ↔
      VariationalAnalysis.IsLevelBoundedLocallyUniformly g := by
  rw [isLevelBoundedLocallyUniformlyOn_def,
    VariationalAnalysis.isLevelBoundedLocallyUniformly_def]
  simp

/-- Monotonicity of `IsLevelBoundedLocallyUniformlyOn` under subset inclusion. -/
theorem IsLevelBoundedLocallyUniformlyOn.mono_set {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {g : E × F → EReal} {X X' : Set E}
    (hg : IsLevelBoundedLocallyUniformlyOn g X) (hsub : X' ⊆ X) :
    IsLevelBoundedLocallyUniformlyOn g X' := fun x₀ hx₀ α ↦ by
  obtain ⟨V, hV, B, hB, hbound⟩ := hg x₀ (hsub hx₀) α
  exact ⟨V, nhdsWithin_mono x₀ hsub hV, B, hB, hbound⟩

/-- Adding a function bounded below on `X ×ˢ Set.univ` preserves
`IsLevelBoundedLocallyUniformlyOn`. -/
theorem IsLevelBoundedLocallyUniformlyOn.add_bddBelow {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {g h : E × F → EReal} {X : Set E}
    (hg : IsLevelBoundedLocallyUniformlyOn g X)
    (hh : ∃ M : ℝ, ∀ x ∈ X, ∀ y : F, (M : EReal) ≤ h (x, y)) :
    IsLevelBoundedLocallyUniformlyOn (fun p ↦ g p + h p) X := by
  obtain ⟨M, hM⟩ := hh
  intro x₀ hx₀ α
  obtain ⟨V, hV, B, hB, hbound⟩ := hg x₀ hx₀ (α - M)
  refine ⟨V ∩ X, Filter.inter_mem hV self_mem_nhdsWithin, B, hB, fun x hx y hxy ↦ ?_⟩
  refine hbound x hx.1 y ?_
  have h1 : g (x, y) + (M : EReal) ≤ (α : EReal) :=
    (add_le_add_right (hM x hx.2 y) (g (x, y))).trans hxy
  induction hgx : g (x, y) with
  | bot => exact bot_le
  | top =>
    rw [hgx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot M)] at h1
    exact False.elim (EReal.coe_ne_top α (top_le_iff.1 h1))
  | coe r =>
    rw [hgx, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [EReal.coe_le_coe_iff]
    linarith

/-- Adding a function nonnegative on `X ×ˢ Set.univ` preserves
`IsLevelBoundedLocallyUniformlyOn`. -/
theorem IsLevelBoundedLocallyUniformlyOn.add_nonneg {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {g h : E × F → EReal} {X : Set E}
    (hg : IsLevelBoundedLocallyUniformlyOn g X)
    (hh : ∀ x ∈ X, ∀ y : F, 0 ≤ h (x, y)) :
    IsLevelBoundedLocallyUniformlyOn (fun p ↦ g p + h p) X :=
  hg.add_bddBelow ⟨0, fun x hx y ↦ by simpa using hh x hx y⟩

/-- Superlevel-set characterization of `IsLevelBoundedLocallyUniformlyOn (fun p ↦ -h p) X`. -/
theorem isLevelBoundedLocallyUniformlyOn_neg_iff {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {h : E × F → EReal} {X : Set E} :
    IsLevelBoundedLocallyUniformlyOn (fun p ↦ -h p) X ↔
      ∀ x₀ ∈ X, ∀ α : ℝ, ∃ V ∈ 𝓝[X] x₀, ∃ B : Set F, Bornology.IsBounded B ∧
        ∀ x ∈ V, ∀ y : F, (α : EReal) ≤ h (x, y) → y ∈ B := by
  refine ⟨fun hh x₀ hx₀ α ↦ ?_, fun hh x₀ hx₀ α ↦ ?_⟩
  · obtain ⟨V, hV, B, hB, hbound⟩ := hh x₀ hx₀ (-α)
    exact ⟨V, hV, B, hB, fun x hx y hy ↦ hbound x hx y (by simpa using EReal.neg_le_neg_iff.2 hy)⟩
  · obtain ⟨V, hV, B, hB, hbound⟩ := hh x₀ hx₀ (-α)
    exact ⟨V, hV, B, hB, fun x hx y hy ↦ hbound x hx y (by simpa using EReal.neg_le_neg_iff.2 hy)⟩

/-- **Global minimum attainment under a bounded sublevel set**: if `f : F → EReal` on a
finite-dimensional real normed space `F` is lower semicontinuous, satisfies `⊥ < f y` everywhere,
attains `f y₁ ≤ (α : EReal)` at some `y₁ : F`, and its sublevel set `{y | f y ≤ α}` is contained
in `closedBall 0 R`, then `⨅ y : F, f y` is finite (`≠ ⊤`, `≠ ⊥`) and attained globally at some
`y₀ : F`. -/
theorem exists_isMin_of_bounded_sublevel {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : F → EReal}
    (hlsc : LowerSemicontinuous f) (hbot : ∀ y : F, ⊥ < f y)
    {α R : ℝ} (hy₁ : ∃ y₁ : F, f y₁ ≤ (α : EReal))
    (hbound : ∀ y : F, f y ≤ (α : EReal) → ‖y‖ ≤ R) :
    ∃ y₀ : F, (∀ y : F, f y₀ ≤ f y) ∧ (⨅ y : F, f y) = f y₀ ∧
      (⨅ y : F, f y) ≠ ⊤ ∧ (⨅ y : F, f y) ≠ ⊥ := by
  obtain ⟨y₁, hy₁_le⟩ := hy₁
  have hy₁_mem : y₁ ∈ Metric.closedBall (0 : F) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hbound y₁ hy₁_le
  obtain ⟨y₀, _, hy₀_min⟩ :=
    (hlsc.lowerSemicontinuousOn (Metric.closedBall (0 : F) R)).exists_isMinOn
      ⟨y₁, hy₁_mem⟩ (isCompact_closedBall (0 : F) R)
  have hglobal : ∀ y : F, f y₀ ≤ f y := fun y ↦ by
    by_cases hy : f y ≤ (α : EReal)
    · refine hy₀_min ?_
      simpa [Metric.mem_closedBall, dist_zero_right] using hbound y hy
    · push Not at hy
      exact (hy₀_min hy₁_mem).trans (hy₁_le.trans hy.le)
  have hinf : (⨅ y : F, f y) = f y₀ := le_antisymm (iInf_le f y₀) (le_iInf hglobal)
  refine ⟨y₀, hglobal, hinf, ?_, ?_⟩
  · rw [hinf]
    exact ne_top_of_le_ne_top (EReal.coe_ne_top α) ((hy₀_min hy₁_mem).trans hy₁_le)
  · rw [hinf]
    exact (hbot y₀).ne'

/-- **Fiber attainment and boundedness below**: if `g : E × F → EReal` is locally uniformly
level-bounded on `X` with `FiniteDimensional ℝ F`, `x₀ ∈ X`, `y ↦ g (x₀, y)` is lower
semicontinuous, `⊥ < g (x₀, y)` for all `y : F`, and `g (x₀, y) < ⊤` for some `y : F`, then
`⨅ y : F, g (x₀, y)` is finite (`≠ ⊤` and `≠ ⊥`) and attained at some `y₀ : F`. -/
theorem exists_isMin_of_isLevelBoundedLocallyUniformlyOn {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E × F → EReal} {X : Set E} {x₀ : E}
    (hg : IsLevelBoundedLocallyUniformlyOn g X) (hx₀ : x₀ ∈ X)
    (hlsc : LowerSemicontinuous (fun y ↦ g (x₀, y)))
    (hbot : ∀ y : F, ⊥ < g (x₀, y)) (htop : ∃ y : F, g (x₀, y) < ⊤) :
    ∃ y₀ : F, (∀ y : F, g (x₀, y₀) ≤ g (x₀, y)) ∧
      (⨅ y : F, g (x₀, y)) = g (x₀, y₀) ∧
      (⨅ y : F, g (x₀, y)) ≠ ⊤ ∧ (⨅ y : F, g (x₀, y)) ≠ ⊥ := by
  obtain ⟨y₁, hy₁_top⟩ := htop
  set α : ℝ := (g (x₀, y₁)).toReal
  have hα : (α : EReal) = g (x₀, y₁) := EReal.coe_toReal hy₁_top.ne (hbot y₁).ne'
  obtain ⟨V, hV, R, hbound⟩ := isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le.1 hg x₀ hx₀ α
  have hx₀V : x₀ ∈ V := mem_of_mem_nhdsWithin hx₀ hV
  exact exists_isMin_of_bounded_sublevel hlsc hbot ⟨y₁, hα.symm.le⟩
    (fun y hy ↦ hbound x₀ hx₀V y hy)

/-- Finiteness from above of the fiber infimum under local uniform level-boundedness. -/
theorem iInf_ne_top_of_isLevelBoundedLocallyUniformlyOn {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E × F → EReal} {X : Set E} {x₀ : E}
    (hg : IsLevelBoundedLocallyUniformlyOn g X) (hx₀ : x₀ ∈ X)
    (hlsc : LowerSemicontinuous (fun y ↦ g (x₀, y)))
    (hbot : ∀ y : F, ⊥ < g (x₀, y)) (htop : ∃ y : F, g (x₀, y) < ⊤) :
    (⨅ y : F, g (x₀, y)) ≠ ⊤ :=
  (exists_isMin_of_isLevelBoundedLocallyUniformlyOn hg hx₀ hlsc hbot htop).choose_spec.2.2.1

/-- Finiteness from below of the fiber infimum under local uniform level-boundedness. -/
theorem iInf_ne_bot_of_isLevelBoundedLocallyUniformlyOn {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E × F → EReal} {X : Set E} {x₀ : E}
    (hg : IsLevelBoundedLocallyUniformlyOn g X) (hx₀ : x₀ ∈ X)
    (hlsc : LowerSemicontinuous (fun y ↦ g (x₀, y)))
    (hbot : ∀ y : F, ⊥ < g (x₀, y)) (htop : ∃ y : F, g (x₀, y) < ⊤) :
    (⨅ y : F, g (x₀, y)) ≠ ⊥ :=
  (exists_isMin_of_isLevelBoundedLocallyUniformlyOn hg hx₀ hlsc hbot htop).choose_spec.2.2.2

/-- Local uniform level-boundedness of the quadratic regularizer `(μ / 2) * ‖y‖ ^ 2` (`0 < μ`). -/
theorem isLevelBoundedLocallyUniformlyOn_half_norm_sq {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] (X : Set E) {μ : ℝ} (hμ : 0 < μ) :
    IsLevelBoundedLocallyUniformlyOn
      (fun p : E × F ↦ (((μ / 2) * ‖p.2‖ ^ 2 : ℝ) : EReal)) X := by
  rw [isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le]
  intro x₀ _ α
  refine ⟨X, self_mem_nhdsWithin, Real.sqrt (2 * max α 0 / μ), fun x _ y hy ↦ ?_⟩
  rw [EReal.coe_le_coe_iff] at hy
  have hsq : ‖y‖ ^ 2 ≤ 2 * max α 0 / μ := by
    rw [le_div_iff₀ hμ]
    linarith [le_max_left α 0]
  calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
    _ ≤ Real.sqrt (2 * max α 0 / μ) := Real.sqrt_le_sqrt hsq

/-- **Quadratic Tikhonov local uniform level-boundedness on a subset**: if `f : E × F → ℝ` is
bounded below on `X ×ˢ Set.univ` and `0 < μ`, then `(x, y) ↦ f (x, y) + (μ / 2) * ‖y‖ ^ 2`
is locally uniformly level-bounded on `X`. -/
theorem isLevelBoundedLocallyUniformlyOn_add_quad {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {f : E × F → ℝ} {X : Set E} {μ : ℝ} (hμ : 0 < μ)
    (hbdd : ∃ M : ℝ, ∀ x ∈ X, ∀ y : F, M ≤ f (x, y)) :
    IsLevelBoundedLocallyUniformlyOn
      (fun p : E × F ↦ ((f p + (μ / 2) * ‖p.2‖ ^ 2 : ℝ) : EReal)) X := by
  obtain ⟨M, hM⟩ := hbdd
  have hsum : (fun p : E × F ↦ ((f p + (μ / 2) * ‖p.2‖ ^ 2 : ℝ) : EReal)) =
      (fun p : E × F ↦ (((μ / 2) * ‖p.2‖ ^ 2 : ℝ) : EReal) + (f p : EReal)) := by
    ext p
    rw [← EReal.coe_add, add_comm]
  rw [hsum]
  exact (isLevelBoundedLocallyUniformlyOn_half_norm_sq X hμ).add_bddBelow
    ⟨M, fun x hx y ↦ EReal.coe_le_coe_iff.2 (hM x hx y)⟩

/-- **Global quadratic Tikhonov local uniform level-boundedness**: if `f : E × F → ℝ` is globally
bounded below and `0 < μ`, then `(x, y) ↦ f (x, y) + (μ / 2) * ‖y‖ ^ 2` satisfies
`VariationalAnalysis.IsLevelBoundedLocallyUniformly`. -/
theorem isLevelBoundedLocallyUniformly_add_quad {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {f : E × F → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hbdd : ∃ M : ℝ, ∀ p : E × F, M ≤ f p) :
    VariationalAnalysis.IsLevelBoundedLocallyUniformly
      (fun p : E × F ↦ ((f p + (μ / 2) * ‖p.2‖ ^ 2 : ℝ) : EReal)) :=
  isLevelBoundedLocallyUniformlyOn_univ_iff.1 <|
    isLevelBoundedLocallyUniformlyOn_add_quad hμ <|
      let ⟨M, hM⟩ := hbdd
      ⟨M, fun x _ y ↦ hM (x, y)⟩

end LevelBoundedOn

section Witnesses

/-- Positive witness for `IsLevelBoundedLocallyUniformlyOn` on `ℝ × ℝ`:
`(x, y) ↦ cos (x * y) + (1 / 2) * y ^ 2` is locally uniformly level-bounded on `Set.univ`. -/
theorem isLevelBoundedLocallyUniformlyOn_cos_add_quad_witness :
    IsLevelBoundedLocallyUniformlyOn
      (fun p : ℝ × ℝ ↦ ((Real.cos (p.1 * p.2) + (1 / 2) * p.2 ^ 2 : ℝ) : EReal)) Set.univ := by
  have h := isLevelBoundedLocallyUniformlyOn_add_quad (E := ℝ) (F := ℝ) (X := Set.univ)
    (f := fun p : ℝ × ℝ ↦ Real.cos (p.1 * p.2)) zero_lt_one
    ⟨-1, fun x _ y ↦ Real.neg_one_le_cos (x * y)⟩
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Negative witness for `IsLevelBoundedLocallyUniformlyOn` on `ℝ × ℝ`:
`(x, y) ↦ x * y` fails local uniform level-boundedness on `Set.univ` (already at `x₀ = 0`). -/
theorem not_isLevelBoundedLocallyUniformlyOn_mul_witness :
    ¬ IsLevelBoundedLocallyUniformlyOn (fun p : ℝ × ℝ ↦ ((p.1 * p.2 : ℝ) : EReal)) Set.univ := by
  rw [isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le]
  push Not
  refine ⟨0, trivial, 0, fun V hV R ↦ ⟨0, mem_of_mem_nhdsWithin trivial hV, R + 1, ?_, ?_⟩⟩
  · simp
  · rw [Real.norm_eq_abs]
    linarith [le_abs_self (R + 1)]

/-- Sharp Rockafellar–Wets witness on `ℝ × ℝ`: the function
`g (x, y) = y ^ 2` (for `x = 0`) and `(1 - x * y) ^ 2` (for `x ≠ 0`) has bounded sublevel sets
on every individual fiber `{x} × Set.univ`, yet fails `IsLevelBoundedLocallyUniformlyOn g Set.univ`
around `x₀ = 0`. -/
theorem not_isLevelBoundedLocallyUniformlyOn_pointwise_coercive_witness :
    let g : ℝ × ℝ → EReal := fun p ↦
      if p.1 = 0 then ((p.2 ^ 2 : ℝ) : EReal) else (((1 - p.1 * p.2) ^ 2 : ℝ) : EReal)
    (∀ x : ℝ, IsLevelBoundedLocallyUniformlyOn g {x}) ∧
      ¬ IsLevelBoundedLocallyUniformlyOn g Set.univ := by
  intro g
  refine ⟨fun x₀ ↦ ?_, fun hglob ↦ ?_⟩
  · rw [isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le]
    intro x hx α
    rw [Set.mem_singleton_iff] at hx
    subst x
    by_cases hx0 : x₀ = 0
    · refine ⟨{x₀}, self_mem_nhdsWithin, Real.sqrt (max α 0), fun z hz y hy ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hz
      subst z
      have hite : g (x₀, y) = ((y ^ 2 : ℝ) : EReal) := ite_eq_left hx0
      rw [hite, EReal.coe_le_coe_iff] at hy
      rw [Real.norm_eq_abs]
      calc |y| = Real.sqrt (y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
        _ ≤ Real.sqrt (max α 0) := Real.sqrt_le_sqrt (hy.trans (le_max_left α 0))
    · refine ⟨{x₀}, self_mem_nhdsWithin, (1 + Real.sqrt (max α 0)) / |x₀|, fun z hz y hy ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hz
      subst z
      have hite : g (x₀, y) = (((1 - x₀ * y) ^ 2 : ℝ) : EReal) := ite_eq_right hx0
      rw [hite, EReal.coe_le_coe_iff] at hy
      rw [Real.norm_eq_abs]
      have habs : |1 - x₀ * y| ≤ Real.sqrt (max α 0) := by
        calc |1 - x₀ * y| = Real.sqrt ((1 - x₀ * y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (max α 0) := Real.sqrt_le_sqrt (hy.trans (le_max_left α 0))
      have hxy : |x₀| * |y| ≤ 1 + Real.sqrt (max α 0) := by
        have htri : |x₀ * y| - |1| ≤ |1 - x₀ * y| := by
          rw [abs_sub_comm]
          exact abs_sub_abs_le_abs_sub (x₀ * y) 1
        norm_num at htri
        linarith
      exact (le_div_iff₀' (abs_pos.2 hx0)).2 hxy
  · rw [isLevelBoundedLocallyUniformlyOn_iff_exists_norm_le] at hglob
    obtain ⟨V, hV, R, hbound⟩ := hglob 0 trivial 0
    rw [nhdsWithin_univ] at hV
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.1 hV
    set t : ℝ := min (δ / 2) (1 / (max R 0 + 1))
    have htpos : 0 < t := lt_min (half_pos hδpos) (by positivity)
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg htpos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδpos)
    have hle : g (t, 1 / t) ≤ (0 : EReal) := by
      have hite : g (t, 1 / t) = (((1 - t * (1 / t)) ^ 2 : ℝ) : EReal) := ite_eq_right htpos.ne'
      rw [hite, mul_one_div_cancel htpos.ne', sub_self, zero_pow two_ne_zero, EReal.coe_zero]
    have hR := hbound t (hδ ht_ball) (1 / t) hle
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.2 htpos)] at hR
    have hlt : R < 1 / t := by
      have ht_le : t ≤ 1 / (max R 0 + 1) := min_le_right _ _
      have h1 : max R 0 + 1 ≤ 1 / t := (le_one_div htpos (by positivity)).1 ht_le
      linarith [le_max_left R 0]
    exact not_lt_of_ge hR hlt

end Witnesses

end Optimization.Bilevel
