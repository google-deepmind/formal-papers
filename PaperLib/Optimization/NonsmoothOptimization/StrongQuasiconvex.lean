/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.MeanInequalities
public import TauCeti.Analysis.Convex.Subgradient.Image

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Quadratic-Modulus Strong Quasiconvexity, Fractional Ratios, and Hilbert Subgradient Bounds

Polyak–Lara quadratic-modulus strong quasiconvexity on real normed spaces, Lara's radial sphere
coercivity and unique-minimizer theorem on `ProperSpace`s, strong quasiconvexity of
convex-over-concave fractional ratios, Hilbert-space convex subdifferential quadratic support and
finite-dimensional boundedness bounds, and Cobb–Douglas geometric mean concavity with witnesses.

## Main declarations

- `NonsmoothOptimization`: `IsStronglyQuasiconvexOn`, `isStronglyQuasiconvexOn_def`,
  `isStronglyQuasiconvexOn_iff`, `IsStronglyQuasiconvex`, `isStronglyQuasiconvex_def`,
  `isStronglyQuasiconvex_iff`, `isStronglyQuasiconvexOn_zero_iff`,
  `IsStronglyQuasiconvexOn.convex`, `IsStronglyQuasiconvexOn.mono`,
  `IsStronglyQuasiconvexOn.quasiconvexOn`, `IsStronglyQuasiconvexOn.mono_set`,
  `IsStronglyQuasiconvex.isStronglyQuasiconvexOn`, `StrongConvexOn.isStronglyQuasiconvexOn`,
  `IsStronglyQuasiconvexOn.smul`, `IsStronglyQuasiconvexOn.add_const`,
  `IsStronglyQuasiconvexOn.midpoint_le`, `IsStronglyQuasiconvexOn.norm_sub_sq_le_of_isMinOn`,
  `IsStronglyQuasiconvexOn.eq_of_isMinOn`, `IsStronglyQuasiconvexOn.le_max_of_norm_sub_ge`,
  `IsStronglyQuasiconvexOn.isBounded_sublevel`, `IsStronglyQuasiconvexOn.existsUnique_isMinOn`,
  `IsStronglyQuasiconvexOn.existsUnique_isMinOn_of_continuousOn`,
  `quasiconvexOn_div_of_convexOn_concaveOn`,
  `isStronglyQuasiconvexOn_div_of_strongConvexOn_concaveOn`,
  `existsUnique_isMinOn_div_of_strongConvexOn_concaveOn`, `cobbDouglasFun`, `cobbDouglasFun_def`,
  `cobbDouglasFun_zero_left`, `cobbDouglasFun_zero_weights`, `cobbDouglasFun_nonneg`,
  `cobbDouglasFun_pos`, `concaveOn_cobbDouglasFun`, `continuousOn_cobbDouglasFun`,
  `fractionalRatioWitness`, `isStronglyQuasiconvexOn_fractionalRatioWitness`,
  `not_convexOn_fractionalRatioWitness`, `existsUnique_isMinOn_fractionalRatioWitness`,
  `not_quasiconvexOn_signedRatioWitness`,
  `isStronglyQuasiconvexOn_zero_exp_and_not_exists_isMinOn`,
  `existsUnique_isMinOn_quad_div_cobbDouglas`.
- `Optimization`: `StrongConvexOn.add_inner_add_quad_le_of_mem_hilbertSubdiff`,
  `StrongConvexOn.mul_norm_sub_sq_le_inner_sub_of_mem_hilbertSubdiff`,
  `ConvexOn.continuous_of_univ`, `ConcaveOn.continuous_of_univ`,
  `ConvexOn.isBounded_image_of_isBounded`, `ConvexOn.exists_abs_le_of_isBounded`,
  `ConcaveOn.isBounded_image_of_isBounded`, `ConcaveOn.exists_abs_le_of_isBounded`,
  `ConvexOn.nonempty_hilbertSubdiff`, `ConvexOn.exists_norm_le_of_mem_hilbertSubdiff_of_isBounded`,
  `ConvexOn.isBounded_biUnion_hilbertSubdiff_of_isBounded`.

## References

* Mootta Prangprakhon, Nimit Nimana, *Subgradient Splitting Methods for Nonsmooth Fractional
  Programming with Fixed-Point Constraints*, arXiv:2509.01151 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators InnerProductSpace Topology

namespace NonsmoothOptimization

/-! ### 1. Polyak–Lara Quadratic-Modulus Strong Quasiconvexity -/

section StrongQuasiconvexBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `φ : E → ℝ` on a real normed space `E` is *`ρ`-strongly quasiconvex on `s`*
(`ρ : ℝ`) if `s` is convex and for all `x, y ∈ s` and `a, b ≥ 0` with `a + b = 1`,
`φ (a • x + b • y) ≤ max (φ x) (φ y) - ρ / 2 * a * b * ‖x - y‖ ^ 2`. -/
def IsStronglyQuasiconvexOn (s : Set E) (ρ : ℝ) (φ : E → ℝ) : Prop :=
  Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    φ (a • x + b • y) ≤ max (φ x) (φ y) - ρ / 2 * a * b * ‖x - y‖ ^ 2

theorem isStronglyQuasiconvexOn_def (s : Set E) (ρ : ℝ) (φ : E → ℝ) :
    IsStronglyQuasiconvexOn s ρ φ =
      (Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        φ (a • x + b • y) ≤ max (φ x) (φ y) - ρ / 2 * a * b * ‖x - y‖ ^ 2) := rfl

@[simp, grind =]
theorem isStronglyQuasiconvexOn_iff {s : Set E} {ρ : ℝ} {φ : E → ℝ} :
    IsStronglyQuasiconvexOn s ρ φ ↔
      Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        φ (a • x + b • y) ≤ max (φ x) (φ y) - ρ / 2 * a * b * ‖x - y‖ ^ 2 := Iff.rfl

/-- A function `φ : E → ℝ` is globally *`ρ`-strongly quasiconvex* if it is `ρ`-strongly
quasiconvex on `Set.univ`. -/
def IsStronglyQuasiconvex (ρ : ℝ) (φ : E → ℝ) : Prop :=
  IsStronglyQuasiconvexOn Set.univ ρ φ

theorem isStronglyQuasiconvex_def (ρ : ℝ) (φ : E → ℝ) :
    IsStronglyQuasiconvex ρ φ = IsStronglyQuasiconvexOn Set.univ ρ φ := rfl

@[simp, grind =]
theorem isStronglyQuasiconvex_iff {ρ : ℝ} {φ : E → ℝ} :
    IsStronglyQuasiconvex ρ φ ↔ IsStronglyQuasiconvexOn Set.univ ρ φ := Iff.rfl

/-- At modulus `ρ = 0`, strong quasiconvexity on `s` coincides with `QuasiconvexOn ℝ s φ`. -/
@[simp high]
theorem isStronglyQuasiconvexOn_zero_iff {s : Set E} {φ : E → ℝ} :
    IsStronglyQuasiconvexOn s 0 φ ↔ QuasiconvexOn ℝ s φ := by
  rw [isStronglyQuasiconvexOn_def, quasiconvexOn_iff_le_max]
  refine and_congr_right fun _ ↦ forall₄_congr fun _ _ _ _ ↦ forall₅_congr fun _ _ _ _ _ ↦ ?_
  simp

/-- The domain of a `ρ`-strongly quasiconvex function is convex. -/
theorem IsStronglyQuasiconvexOn.convex {s : Set E} {ρ : ℝ} {φ : E → ℝ}
    (hφ : IsStronglyQuasiconvexOn s ρ φ) : Convex ℝ s := hφ.1

/-- Monotonicity of strong quasiconvexity in the modulus `ρ`: if `ρ₁ ≤ ρ₂`, every `ρ₂`-strongly
quasiconvex function on `s` is `ρ₁`-strongly quasiconvex on `s`. -/
theorem IsStronglyQuasiconvexOn.mono {s : Set E} {ρ₁ ρ₂ : ℝ} {φ : E → ℝ}
    (hφ : IsStronglyQuasiconvexOn s ρ₂ φ) (hρ : ρ₁ ≤ ρ₂) :
    IsStronglyQuasiconvexOn s ρ₁ φ := by
  refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ (hφ.2 hx hy ha hb hab).trans ?_⟩
  have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
  have hmul : ρ₁ / 2 * (a * b * ‖x - y‖ ^ 2) ≤ ρ₂ / 2 * (a * b * ‖x - y‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hnn
  linarith

/-- Every `ρ`-strongly quasiconvex function with `0 ≤ ρ` is quasiconvex on `s`. -/
theorem IsStronglyQuasiconvexOn.quasiconvexOn {s : Set E} {ρ : ℝ} {φ : E → ℝ}
    (hφ : IsStronglyQuasiconvexOn s ρ φ) (hρ : 0 ≤ ρ) : QuasiconvexOn ℝ s φ :=
  isStronglyQuasiconvexOn_zero_iff.mp (hφ.mono hρ)

/-- Restriction of `ρ`-strong quasiconvexity to a convex subset `s ⊆ t`. -/
theorem IsStronglyQuasiconvexOn.mono_set {s t : Set E} {ρ : ℝ} {φ : E → ℝ}
    (hφ : IsStronglyQuasiconvexOn t ρ φ) (hst : s ⊆ t) (hs : Convex ℝ s) :
    IsStronglyQuasiconvexOn s ρ φ :=
  ⟨hs, fun _ hx _ hy _ _ ha hb hab ↦ hφ.2 (hst hx) (hst hy) ha hb hab⟩

/-- Global `ρ`-strong quasiconvexity restricts to every convex subset `s`. -/
theorem IsStronglyQuasiconvex.isStronglyQuasiconvexOn {s : Set E} {ρ : ℝ} {φ : E → ℝ}
    (hφ : IsStronglyQuasiconvex ρ φ) (hs : Convex ℝ s) :
    IsStronglyQuasiconvexOn s ρ φ :=
  hφ.mono_set (subset_univ s) hs

/-- Every `ρ`-strongly convex function on `s` is `ρ`-strongly quasiconvex on `s`. -/
theorem StrongConvexOn.isStronglyQuasiconvexOn {s : Set E} {ρ : ℝ} {φ : E → ℝ}
    (hφ : StrongConvexOn s ρ φ) : IsStronglyQuasiconvexOn s ρ φ := by
  refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsc := hφ.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hsc
  have hle : a * φ x + b * φ y ≤ max (φ x) (φ y) := by
    calc a * φ x + b * φ y
        ≤ a * max (φ x) (φ y) + b * max (φ x) (φ y) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = (a + b) * max (φ x) (φ y) := by ring
      _ = max (φ x) (φ y) := by rw [hab, one_mul]
  linarith

/-- Nonnegative scalar multiplication scales the strong quasiconvexity modulus by `c`. -/
theorem IsStronglyQuasiconvexOn.smul {s : Set E} {ρ c : ℝ} {φ : E → ℝ}
    (hφ : IsStronglyQuasiconvexOn s ρ φ) (hc : 0 ≤ c) :
    IsStronglyQuasiconvexOn s (c * ρ) (c • φ) := by
  refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left (hφ.2 hx hy ha hb hab) hc
  rw [mul_sub, mul_max_of_nonneg (φ x) (φ y) hc] at hmul
  linarith

/-- Adding a real constant preserves `ρ`-strong quasiconvexity. -/
theorem IsStronglyQuasiconvexOn.add_const {s : Set E} {ρ : ℝ} {φ : E → ℝ}
    (hφ : IsStronglyQuasiconvexOn s ρ φ) (d : ℝ) :
    IsStronglyQuasiconvexOn s ρ (fun x ↦ φ x + d) := by
  refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [max_add_add_right]
  linarith [hφ.2 hx hy ha hb hab]

/-- Midpoint inequality for `ρ`-strongly quasiconvex functions:
`φ ((1 / 2) • (x + y)) ≤ max (φ x) (φ y) - ρ / 8 * ‖x - y‖ ^ 2`. -/
theorem IsStronglyQuasiconvexOn.midpoint_le {s : Set E} {ρ : ℝ} {φ : E → ℝ}
    (hφ : IsStronglyQuasiconvexOn s ρ φ) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    φ ((1 / 2 : ℝ) • (x + y)) ≤ max (φ x) (φ y) - ρ / 8 * ‖x - y‖ ^ 2 := by
  have h := @hφ.2 x hx y hy (1 / 2) (1 / 2) (by positivity) (by positivity) (by norm_num)
  rw [smul_add]
  linarith

/-- Quadratic growth at a minimizer `xstar ∈ s` of a `ρ`-strongly quasiconvex function on `s`:
`ρ / 8 * ‖x - xstar‖ ^ 2 ≤ φ x - φ xstar` for every `x ∈ s`. -/
theorem IsStronglyQuasiconvexOn.norm_sub_sq_le_of_isMinOn {s : Set E} {ρ : ℝ} {φ : E → ℝ}
    (hφ : IsStronglyQuasiconvexOn s ρ φ) {xstar : E} (hxstar : xstar ∈ s)
    (hmin : IsMinOn φ s xstar) {x : E} (hx : x ∈ s) :
    ρ / 8 * ‖x - xstar‖ ^ 2 ≤ φ x - φ xstar := by
  have hm_mem : (1 / 2 : ℝ) • (x + xstar) ∈ s := by
    rw [smul_add]
    exact hφ.1 hx hxstar (by positivity) (by positivity) (by norm_num)
  have hm_ge : φ xstar ≤ φ ((1 / 2 : ℝ) • (x + xstar)) := hmin hm_mem
  have hmax : max (φ x) (φ xstar) = φ x := max_eq_left (hmin hx)
  have hmid := hφ.midpoint_le hx hxstar
  rw [hmax] at hmid
  linarith

/-- Uniqueness of minimizers on `s` for any `ρ`-strongly quasiconvex function with `0 < ρ`. -/
theorem IsStronglyQuasiconvexOn.eq_of_isMinOn {s : Set E} {ρ : ℝ} {φ : E → ℝ}
    (hφ : IsStronglyQuasiconvexOn s ρ φ) (hρ : 0 < ρ) {x₁ x₂ : E}
    (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) (hmin₁ : IsMinOn φ s x₁) (hmin₂ : IsMinOn φ s x₂) :
    x₁ = x₂ := by
  have hgrowth := hφ.norm_sub_sq_le_of_isMinOn hx₂ hmin₂ hx₁
  have hle : φ x₁ ≤ φ x₂ := hmin₁ hx₂
  have hsq_nonpos : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by nlinarith
  have hsq_zero : ‖x₁ - x₂‖ ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

end StrongQuasiconvexBasic

/-! ### 2. Lara's Radial Sphere Coercivity and Existence–Uniqueness of Minimizers -/

section LaraMinimizer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lara's radial sphere lower bound**: if `φ` is `ρ`-strongly quasiconvex on `K`, `x₀ ∈ K`,
`0 < R`, and `mR ≤ φ w` for every `w ∈ K` at distance `R` from `x₀`, then for every `x ∈ K` with
`R ≤ ‖x - x₀‖`, `mR + ρ * R / 2 * (‖x - x₀‖ - R) ≤ max (φ x₀) (φ x)`. -/
theorem IsStronglyQuasiconvexOn.le_max_of_norm_sub_ge {K : Set E} {ρ R mR : ℝ} {φ : E → ℝ}
    (hφ : IsStronglyQuasiconvexOn K ρ φ) {x₀ : E} (hx₀ : x₀ ∈ K) (hR : 0 < R)
    (hmR : ∀ w ∈ K, ‖w - x₀‖ = R → mR ≤ φ w) {x : E} (hx : x ∈ K) (hxR : R ≤ ‖x - x₀‖) :
    mR + ρ * R / 2 * (‖x - x₀‖ - R) ≤ max (φ x₀) (φ x) := by
  set d := ‖x - x₀‖
  have hd_pos : 0 < d := hR.trans_le hxR
  have hd_ne : d ≠ 0 := hd_pos.ne'
  set t := R / d
  have ht0 : 0 ≤ t := div_nonneg hR.le hd_pos.le
  have ht1 : t ≤ 1 := (div_le_one hd_pos).mpr hxR
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  set w := (1 - t) • x₀ + t • x
  have hw_mem : w ∈ K := hφ.1 hx₀ hx h1t ht0 (sub_add_cancel 1 t)
  have hw_sub : w - x₀ = t • (x - x₀) := by
    calc (1 - t) • x₀ + t • x - x₀
        = (1 - t) • x₀ + t • x - ((1 - t) + t) • x₀ := by rw [sub_add_cancel, one_smul]
      _ = t • (x - x₀) := by rw [add_smul, smul_sub]; abel
  have hw_norm : ‖w - x₀‖ = R := by
    rw [hw_sub, norm_smul, Real.norm_of_nonneg ht0]
    exact div_mul_cancel₀ R hd_ne
  have hlow : mR ≤ φ w := hmR w hw_mem hw_norm
  have hsqc := hφ.2 hx₀ hx h1t ht0 (sub_add_cancel 1 t)
  rw [norm_sub_rev x₀ x] at hsqc
  have halg : ρ / 2 * (1 - t) * t * d ^ 2 = ρ * R / 2 * (d - R) := by
    simp only [t]
    field_simp
  linarith

/-- **Sublevel boundedness for strongly quasiconvex functions**: on a `ProperSpace`, if `K` is
closed, `φ` is lower semicontinuous and `ρ`-strongly quasiconvex on `K` with `0 < ρ`, then every
sublevel set `{x ∈ K | φ x ≤ α}` is bounded. -/
theorem IsStronglyQuasiconvexOn.isBounded_sublevel [ProperSpace E] {K : Set E} {ρ : ℝ}
    {φ : E → ℝ} (hφ : IsStronglyQuasiconvexOn K ρ φ) (hK_closed : IsClosed K)
    (hφ_lsc : LowerSemicontinuousOn φ K) (hρ : 0 < ρ) (α : ℝ) :
    Bornology.IsBounded {x ∈ K | φ x ≤ α} := by
  rcases Set.eq_empty_or_nonempty {x ∈ K | φ x ≤ α} with hemp | ⟨x₀, hx₀K, hx₀α⟩
  · rw [hemp]
    exact Bornology.isBounded_empty
  set S₁ : Set E := {w ∈ K | ‖w - x₀‖ = 1}
  rcases Set.eq_empty_or_nonempty S₁ with hS₁_emp | hS₁_ne
  · refine (isBounded_closedBall (x := x₀) (r := 1)).subset fun x ⟨hxK, _⟩ ↦
      mem_closedBall_iff_norm.mpr ?_
    by_contra! hgt
    have hd_pos : 0 < ‖x - x₀‖ := zero_lt_one.trans hgt
    set t := (1 : ℝ) / ‖x - x₀‖
    have ht0 : 0 ≤ t := div_nonneg zero_le_one hd_pos.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hd_pos).mpr hgt.le)
    set w := (1 - t) • x₀ + t • x
    have hwK : w ∈ K := hφ.1 hx₀K hxK ht1 ht0 (sub_add_cancel 1 t)
    have hw_sub : w - x₀ = t • (x - x₀) := by
      calc (1 - t) • x₀ + t • x - x₀
          = (1 - t) • x₀ + t • x - ((1 - t) + t) • x₀ := by rw [sub_add_cancel, one_smul]
        _ = t • (x - x₀) := by rw [add_smul, smul_sub]; abel
    have hw_norm : ‖w - x₀‖ = 1 := by
      rw [hw_sub, norm_smul, Real.norm_of_nonneg ht0]
      exact div_mul_cancel₀ 1 hd_pos.ne'
    have hwS₁ : w ∈ S₁ := ⟨hwK, hw_norm⟩
    rw [hS₁_emp] at hwS₁
    exact hwS₁
  · have hS₁_eq : S₁ = K ∩ sphere x₀ 1 := by
      ext w
      simp [S₁]
    have hS₁_compact : IsCompact S₁ := by
      rw [hS₁_eq]
      exact (isCompact_sphere x₀ 1).inter_left hK_closed
    obtain ⟨w₀, hw₀S₁, hw₀_min⟩ :=
      (hφ_lsc.mono fun _ (hw : _ ∈ S₁) ↦ hw.1).exists_isMinOn hS₁_ne hS₁_compact
    set m₁ := φ w₀
    set B := max 1 (1 + 2 * (α - m₁) / ρ)
    refine (isBounded_closedBall (x := x₀) (r := B)).subset fun x ⟨hxK, hxα⟩ ↦ ?_
    rw [mem_closedBall_iff_norm]
    by_cases hx1 : ‖x - x₀‖ < 1
    · exact hx1.le.trans (le_max_left _ _)
    · push Not at hx1
      have hrad := hφ.le_max_of_norm_sub_ge hx₀K zero_lt_one
        (fun w hwK hwn ↦ hw₀_min ⟨hwK, hwn⟩) hxK hx1
      have hmax : max (φ x₀) (φ x) ≤ α := max_le hx₀α hxα
      have hmul_le : (‖x - x₀‖ - 1) * ρ ≤ 2 * (α - m₁) := by linarith
      have hdiv_le : ‖x - x₀‖ - 1 ≤ 2 * (α - m₁) / ρ := (le_div_iff₀ hρ).mpr hmul_le
      have hbound : ‖x - x₀‖ ≤ 1 + 2 * (α - m₁) / ρ := by linarith
      exact hbound.trans (le_max_right _ _)

/-- **Lara's existence and uniqueness theorem**: on a `ProperSpace`, every lower semicontinuous
`ρ`-strongly quasiconvex function (`0 < ρ`) on a nonempty closed convex set `K` attains a unique
global minimizer on `K`. -/
theorem IsStronglyQuasiconvexOn.existsUnique_isMinOn [ProperSpace E] {K : Set E} {ρ : ℝ}
    {φ : E → ℝ} (hφ : IsStronglyQuasiconvexOn K ρ φ) (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hφ_lsc : LowerSemicontinuousOn φ K) (hρ : 0 < ρ) :
    ∃! xstar, xstar ∈ K ∧ IsMinOn φ K xstar := by
  obtain ⟨x₀, hx₀K⟩ := hK_ne
  have hbd := hφ.isBounded_sublevel hK_closed hφ_lsc hρ (φ x₀)
  obtain ⟨r, hr_sub⟩ := hbd.subset_closedBall x₀
  set R := max r 0
  set C := K ∩ closedBall x₀ R
  have hx₀C : x₀ ∈ C := ⟨hx₀K, mem_closedBall_self (le_max_right r 0)⟩
  have hC_compact : IsCompact C := (isCompact_closedBall x₀ R).inter_left hK_closed
  obtain ⟨xstar, hxstarC, hminC⟩ :=
    (hφ_lsc.mono inter_subset_left).exists_isMinOn ⟨x₀, hx₀C⟩ hC_compact
  have hminK : IsMinOn φ K xstar := by
    intro x hxK
    by_cases hxR : x ∈ closedBall x₀ R
    · exact hminC ⟨hxK, hxR⟩
    · have hx_not_sub : ¬ φ x ≤ φ x₀ := fun hle ↦
        hxR (closedBall_subset_closedBall (le_max_left r 0) (hr_sub ⟨hxK, hle⟩))
      push Not at hx_not_sub
      exact (hminC hx₀C).trans hx_not_sub.le
  exact ⟨xstar, ⟨hxstarC.1, hminK⟩, fun y ⟨hyK, hminy⟩ ↦
    hφ.eq_of_isMinOn hρ hyK hxstarC.1 hminy hminK⟩

/-- Continuous specialization of `IsStronglyQuasiconvexOn.existsUnique_isMinOn`. -/
theorem IsStronglyQuasiconvexOn.existsUnique_isMinOn_of_continuousOn [ProperSpace E] {K : Set E}
    {ρ : ℝ} {φ : E → ℝ} (hφ : IsStronglyQuasiconvexOn K ρ φ) (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hφ_cont : ContinuousOn φ K) (hρ : 0 < ρ) :
    ∃! xstar, xstar ∈ K ∧ IsMinOn φ K xstar :=
  hφ.existsUnique_isMinOn hK_ne hK_closed hφ_cont.lowerSemicontinuousOn hρ

end LaraMinimizer

/-! ### 3. Fractional Convex-Over-Concave Ratios -/

section FractionalRatio

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` is convex and nonnegative on `s` and `g` is concave and strictly positive on `s`, then
the ratio `x ↦ f x / g x` is quasiconvex on `s`. -/
theorem quasiconvexOn_div_of_convexOn_concaveOn {s : Set E} {f g : E → ℝ}
    (hf : ConvexOn ℝ s f) (hf_nonneg : ∀ x ∈ s, 0 ≤ f x)
    (hg : ConcaveOn ℝ s g) (hg_pos : ∀ x ∈ s, 0 < g x) :
    QuasiconvexOn ℝ s (fun x ↦ f x / g x) := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hz : z ∈ s := hf.1 hx hy ha hb hab
  set μ := max (f x / g x) (f y / g y)
  have hμ_nonneg : 0 ≤ μ :=
    (div_nonneg (hf_nonneg x hx) (hg_pos x hx).le).trans (le_max_left _ _)
  have hfx : f x ≤ μ * g x := (div_le_iff₀ (hg_pos x hx)).mp (le_max_left _ _)
  have hfy : f y ≤ μ * g y := (div_le_iff₀ (hg_pos y hy)).mp (le_max_right _ _)
  have hfz := hf.2 hx hy ha hb hab
  have hgz := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hfz hgz
  rw [div_le_iff₀ (hg_pos z hz)]
  calc f z ≤ a * f x + b * f y := hfz
    _ ≤ a * (μ * g x) + b * (μ * g y) :=
      add_le_add (mul_le_mul_of_nonneg_left hfx ha) (mul_le_mul_of_nonneg_left hfy hb)
    _ = μ * (a * g x + b * g y) := by ring
    _ ≤ μ * g z := mul_le_mul_of_nonneg_left hgz hμ_nonneg

/-- **Iusem–Lara–Marcavillaca–Yen fractional strong quasiconvexity theorem**: if `f` is
`σ`-strongly convex (`0 ≤ σ`) and nonnegative on `s`, and `g` is concave on `s` with
`0 < g x ≤ M` on `s`, then `x ↦ f x / g x` is `(σ / M)`-strongly quasiconvex on `s`. -/
theorem isStronglyQuasiconvexOn_div_of_strongConvexOn_concaveOn {s : Set E} {σ M : ℝ}
    {f g : E → ℝ} (hf : StrongConvexOn s σ f) (hσ : 0 ≤ σ) (hf_nonneg : ∀ x ∈ s, 0 ≤ f x)
    (hg : ConcaveOn ℝ s g) (hg_pos : ∀ x ∈ s, 0 < g x) (hg_le : ∀ x ∈ s, g x ≤ M) :
    IsStronglyQuasiconvexOn s (σ / M) (fun x ↦ f x / g x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hz : z ∈ s := hf.1 hx hy ha hb hab
  have hgz_pos : 0 < g z := hg_pos z hz
  have hgz_le : g z ≤ M := hg_le z hz
  set μ := max (f x / g x) (f y / g y)
  have hμ_nonneg : 0 ≤ μ :=
    (div_nonneg (hf_nonneg x hx) (hg_pos x hx).le).trans (le_max_left _ _)
  have hfx : f x ≤ μ * g x := (div_le_iff₀ (hg_pos x hx)).mp (le_max_left _ _)
  have hfy : f y ≤ μ * g y := (div_le_iff₀ (hg_pos y hy)).mp (le_max_right _ _)
  have hfz := hf.2 hx hy ha hb hab
  have hgz := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hfz hgz
  set N := σ / 2 * a * b * ‖x - y‖ ^ 2
  have hN_nonneg : 0 ≤ N := by positivity
  have hf_bound : f z ≤ μ * g z - N := by
    have hlin : a * f x + b * f y ≤ μ * g z := by
      calc a * f x + b * f y
          ≤ a * (μ * g x) + b * (μ * g y) :=
            add_le_add (mul_le_mul_of_nonneg_left hfx ha) (mul_le_mul_of_nonneg_left hfy hb)
        _ = μ * (a * g x + b * g y) := by ring
        _ ≤ μ * g z := mul_le_mul_of_nonneg_left hgz hμ_nonneg
    have hN_eq : a * b * (σ / 2 * ‖x - y‖ ^ 2) = N := by simp only [N]; ring
    linarith
  have hdiv : f z / g z ≤ μ - N / g z := by
    rw [div_le_iff₀ hgz_pos, sub_mul, div_mul_cancel₀ _ hgz_pos.ne']
    exact hf_bound
  have hM_div : N / M ≤ N / g z := div_le_div_of_nonneg_left hN_nonneg hgz_pos hgz_le
  have hNM : N / M = (σ / M) / 2 * a * b * ‖x - y‖ ^ 2 := by simp only [N]; ring
  linarith

/-- On a `ProperSpace`, if `K` is nonempty and closed, `f` is `σ`-strongly convex (`0 < σ`),
continuous, and nonnegative on `K`, and `g` is concave and continuous on `K` with `0 < g x ≤ M`
on `K`, then `x ↦ f x / g x` attains a unique global minimizer on `K`. -/
theorem existsUnique_isMinOn_div_of_strongConvexOn_concaveOn [ProperSpace E] {K : Set E}
    {σ M : ℝ} {f g : E → ℝ} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hf : StrongConvexOn K σ f) (hσ : 0 < σ) (hf_cont : ContinuousOn f K)
    (hf_nonneg : ∀ x ∈ K, 0 ≤ f x) (hg : ConcaveOn ℝ K g) (hg_cont : ContinuousOn g K)
    (hg_pos : ∀ x ∈ K, 0 < g x) (hg_le : ∀ x ∈ K, g x ≤ M) :
    ∃! xstar, xstar ∈ K ∧ IsMinOn (fun x ↦ f x / g x) K xstar := by
  obtain ⟨x₀, hx₀⟩ := hK_ne
  have hM_pos : 0 < M := (hg_pos x₀ hx₀).trans_le (hg_le x₀ hx₀)
  have hsqc := isStronglyQuasiconvexOn_div_of_strongConvexOn_concaveOn
    hf hσ.le hf_nonneg hg hg_pos hg_le
  have hcont : ContinuousOn (fun x ↦ f x / g x) K :=
    hf_cont.div hg_cont fun x hx ↦ (hg_pos x hx).ne'
  exact hsqc.existsUnique_isMinOn_of_continuousOn ⟨x₀, hx₀⟩ hK_closed hcont (div_pos hσ hM_pos)

end FractionalRatio

end NonsmoothOptimization

/-! ### 4. Hilbert Subdifferential Strong Convexity and Finite-Dimensional Boundedness -/

namespace Optimization

section HilbertSubdiffStrong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Quadratic subgradient support for strongly convex functions**: if `f : E → ℝ` is globally
`σ`-strongly convex (`σ : ℝ`) and `vx ∈ hilbertSubdiff f x`, then
`f x + ⟪vx, y - x⟫_ℝ + σ / 2 * ‖y - x‖ ^ 2 ≤ f y` for all `y : E`. -/
theorem StrongConvexOn.add_inner_add_quad_le_of_mem_hilbertSubdiff {σ : ℝ} {f : E → ℝ} {x vx : E}
    (hf : StrongConvexOn Set.univ σ f) (hvx : vx ∈ hilbertSubdiff f x) (y : E) :
    f x + ⟪vx, y - x⟫_ℝ + σ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      f x + ⟪vx, y - x⟫_ℝ + (1 - t) * (σ / 2 * ‖y - x‖ ^ 2) ≤ f y := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    set z := (1 - t) • x + t • y
    have hsub : f x + ⟪vx, z - x⟫_ℝ ≤ f z := mem_hilbertSubdiff_iff.mp hvx z
    have hz_sub : z - x = t • (y - x) := by
      calc (1 - t) • x + t • y - x
          = (1 - t) • x + t • y - ((1 - t) + t) • x := by rw [sub_add_cancel, one_smul]
        _ = t • (y - x) := by rw [add_smul, smul_sub]; abel
    rw [hz_sub, real_inner_smul_right] at hsub
    have hsc := hf.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev x y] at hsc
    have hmul : t * (f x + ⟪vx, y - x⟫_ℝ + (1 - t) * (σ / 2 * ‖y - x‖ ^ 2)) ≤ t * f y := by
      linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ f x + ⟪vx, y - x⟫_ℝ + (1 - t) * (σ / 2 * ‖y - x‖ ^ 2))
      (𝓝[>] 0) (𝓝 (f x + ⟪vx, y - x⟫_ℝ + (1 - 0) * (σ / 2 * ‖y - x‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

/-- **Strong monotonicity of the Hilbert subdifferential**: if `f : E → ℝ` is globally
`σ`-strongly convex, `vx ∈ hilbertSubdiff f x`, and `vy ∈ hilbertSubdiff f y`, then
`σ * ‖x - y‖ ^ 2 ≤ ⟪vx - vy, x - y⟫_ℝ`. -/
theorem StrongConvexOn.mul_norm_sub_sq_le_inner_sub_of_mem_hilbertSubdiff {σ : ℝ} {f : E → ℝ}
    {x y vx vy : E} (hf : StrongConvexOn Set.univ σ f) (hvx : vx ∈ hilbertSubdiff f x)
    (hvy : vy ∈ hilbertSubdiff f y) :
    σ * ‖x - y‖ ^ 2 ≤ ⟪vx - vy, x - y⟫_ℝ := by
  have h₁ := StrongConvexOn.add_inner_add_quad_le_of_mem_hilbertSubdiff hf hvx y
  have h₂ := StrongConvexOn.add_inner_add_quad_le_of_mem_hilbertSubdiff hf hvy x
  rw [norm_sub_rev y x, ← neg_sub x y, inner_neg_right] at h₁
  rw [inner_sub_left]
  linarith

end HilbertSubdiffStrong

section FiniteDimConvexBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every real-valued function convex on all of a finite-dimensional real normed space is
continuous everywhere. -/
theorem ConvexOn.continuous_of_univ {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) : Continuous f :=
  continuousOn_univ.mp (hf.continuousOn isOpen_univ)

/-- Every real-valued function concave on all of a finite-dimensional real normed space is
continuous everywhere. -/
theorem ConcaveOn.continuous_of_univ {g : E → ℝ} (hg : ConcaveOn ℝ Set.univ g) : Continuous g :=
  continuousOn_univ.mp (hg.continuousOn isOpen_univ)

/-- On a finite-dimensional real normed space, a globally convex function maps bounded sets to
bounded sets. -/
theorem ConvexOn.isBounded_image_of_isBounded {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {B : Set E} (hB : Bornology.IsBounded B) : Bornology.IsBounded (f '' B) :=
  (hB.isCompact_closure.image (ConvexOn.continuous_of_univ hf)).isBounded.subset
    (image_mono subset_closure)

/-- On a finite-dimensional real normed space, a globally convex function is uniformly bounded in
absolute value on every bounded set. -/
theorem ConvexOn.exists_abs_le_of_isBounded {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {B : Set E} (hB : Bornology.IsBounded B) : ∃ M : ℝ, ∀ x ∈ B, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (ConvexOn.isBounded_image_of_isBounded hf hB)
  exact ⟨M, fun x hx ↦ by simpa only [Real.norm_eq_abs] using hM (f x) (mem_image_of_mem f hx)⟩

/-- On a finite-dimensional real normed space, a globally concave function maps bounded sets to
bounded sets. -/
theorem ConcaveOn.isBounded_image_of_isBounded {g : E → ℝ} (hg : ConcaveOn ℝ Set.univ g)
    {B : Set E} (hB : Bornology.IsBounded B) : Bornology.IsBounded (g '' B) :=
  (hB.isCompact_closure.image (ConcaveOn.continuous_of_univ hg)).isBounded.subset
    (image_mono subset_closure)

/-- On a finite-dimensional real normed space, a globally concave function is uniformly bounded in
absolute value on every bounded set. -/
theorem ConcaveOn.exists_abs_le_of_isBounded {g : E → ℝ} (hg : ConcaveOn ℝ Set.univ g)
    {B : Set E} (hB : Bornology.IsBounded B) : ∃ M : ℝ, ∀ x ∈ B, |g x| ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (ConcaveOn.isBounded_image_of_isBounded hg hB)
  exact ⟨M, fun x hx ↦ by simpa only [Real.norm_eq_abs] using hM (g x) (mem_image_of_mem g hx)⟩

end FiniteDimConvexBounds

section FiniteDimHilbertSubdiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real inner product space, every globally convex function `f : E → ℝ`
has a nonempty Hilbert subdifferential at every point `x : E`. -/
theorem ConvexOn.nonempty_hilbertSubdiff {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) :
    (hilbertSubdiff f x).Nonempty := by
  obtain ⟨p, hp⟩ := hf.exists_forall_add_inner_le isOpen_univ (mem_univ x)
  refine ⟨p, mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
  rw [real_inner_comm]
  exact hp y (mem_univ y)

/-- On a finite-dimensional real inner product space, the subgradients of a globally convex
function `f : E → ℝ` are uniformly bounded in norm over any bounded set `B ⊆ E`. -/
theorem ConvexOn.exists_norm_le_of_mem_hilbertSubdiff_of_isBounded {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {B : Set E} (hB : Bornology.IsBounded B) :
    ∃ R : ℝ, ∀ x ∈ B, ∀ v ∈ hilbertSubdiff f x, ‖v‖ ≤ R := by
  obtain ⟨r, hr⟩ := hB.subset_closedBall (0 : E)
  set R₀ := max r 0 + 1
  obtain ⟨M, hM⟩ := ConvexOn.exists_abs_le_of_isBounded hf
    (isBounded_closedBall (x := (0 : E)) (r := R₀))
  refine ⟨2 * M, fun x hx v hv ↦ ?_⟩
  have hball : closedBall x 1 ⊆ closedBall (0 : E) R₀ := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    have hzx : ‖z - x‖ ≤ 1 := mem_closedBall_iff_norm.mp hz
    have hx0 : ‖x‖ ≤ max r 0 := (mem_closedBall_zero_iff.mp (hr hx)).trans (le_max_left r 0)
    calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ 1 + max r 0 := add_le_add hzx hx0
      _ = R₀ := add_comm _ _
  have hbound := TauCeti.mul_norm_le_of_forall_add_inner_le (Ω := Set.univ) zero_le_one
    (subset_univ _) (fun z hz ↦ hM z (hball hz)) fun y _ ↦ by
      rw [real_inner_comm]
      exact mem_hilbertSubdiff_iff.mp hv y
  linarith

/-- On a finite-dimensional real inner product space, the union `⋃ x ∈ B, hilbertSubdiff f x` of
Hilbert subdifferentials of a globally convex `f : E → ℝ` over a bounded set `B` is bounded. -/
theorem ConvexOn.isBounded_biUnion_hilbertSubdiff_of_isBounded {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {B : Set E} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (⋃ x ∈ B, hilbertSubdiff f x) := by
  obtain ⟨R, hR⟩ := ConvexOn.exists_norm_le_of_mem_hilbertSubdiff_of_isBounded hf hB
  refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
  simp only [mem_iUnion, exists_prop, forall_exists_index, and_imp]
  exact fun v x hx hv ↦ hR x hx v hv

end FiniteDimHilbertSubdiff

end Optimization

/-! ### 5. Cobb–Douglas Weighted Geometric Mean Concavity and Sharpness Witnesses -/

namespace NonsmoothOptimization

section CobbDouglas

variable {ι : Type*} [Fintype ι]

/-- The **Cobb–Douglas production function** `x ↦ a₀ * ∏ i, (x i) ^ (a i)` on `ι → ℝ`. -/
noncomputable def cobbDouglasFun (a₀ : ℝ) (a : ι → ℝ) (x : ι → ℝ) : ℝ :=
  a₀ * ∏ i, x i ^ a i

theorem cobbDouglasFun_def (a₀ : ℝ) (a : ι → ℝ) (x : ι → ℝ) :
    cobbDouglasFun a₀ a x = a₀ * ∏ i, x i ^ a i := rfl

@[simp, grind =]
theorem cobbDouglasFun_zero_left (a : ι → ℝ) (x : ι → ℝ) :
    cobbDouglasFun 0 a x = 0 := by
  simp [cobbDouglasFun_def]

@[simp, grind =]
theorem cobbDouglasFun_zero_weights (a₀ : ℝ) (x : ι → ℝ) :
    cobbDouglasFun a₀ 0 x = a₀ := by
  simp [cobbDouglasFun_def]

/-- Nonnegativity of `cobbDouglasFun a₀ a x` on the nonnegative orthant when `0 ≤ a₀`. -/
theorem cobbDouglasFun_nonneg {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (a : ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) : 0 ≤ cobbDouglasFun a₀ a x :=
  mul_nonneg ha₀ (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) (a i))

/-- Strict positivity of `cobbDouglasFun a₀ a x` on the strictly positive orthant when `0 < a₀`. -/
theorem cobbDouglasFun_pos {a₀ : ℝ} (ha₀ : 0 < a₀) (a : ι → ℝ) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) : 0 < cobbDouglasFun a₀ a x :=
  mul_pos ha₀ (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) (a i))

/-- **Continuity of the Cobb–Douglas function** on the nonnegative orthant `{x | ∀ i, 0 ≤ x i}`
whenever all exponents satisfy `0 ≤ a i`. -/
theorem continuousOn_cobbDouglasFun (a₀ : ℝ) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ContinuousOn (cobbDouglasFun a₀ a) {x : ι → ℝ | ∀ i, 0 ≤ x i} := by
  rw [show cobbDouglasFun a₀ a = fun x : ι → ℝ ↦ a₀ * ∏ i, x i ^ a i from rfl]
  have hprod : Continuous (fun x : ι → ℝ ↦ ∏ i ∈ Finset.univ, x i ^ a i) := by
    classical
    refine Finset.univ.induction_on (by simpa using continuous_const) fun i s hi hs ↦ ?_
    exact (((continuous_apply i).rpow_const fun _ ↦ Or.inr (ha i)).mul hs).congr
      fun x ↦ by simp only [Pi.mul_apply, Finset.prod_insert hi]
  exact (continuous_const.mul hprod).continuousOn

/-- **Concavity of the Cobb–Douglas weighted geometric mean**: for `0 ≤ a₀` and nonnegative
weights `0 ≤ a i` summing to `1`, `cobbDouglasFun a₀ a` is concave on `{x | ∀ i, 0 ≤ x i}`. -/
theorem concaveOn_cobbDouglasFun {a₀ : ℝ} {a : ι → ℝ} (ha₀ : 0 ≤ a₀) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i = 1) :
    ConcaveOn ℝ {x : ι → ℝ | ∀ i, 0 ≤ x i} (cobbDouglasFun a₀ a) := by
  suffices h1 : ConcaveOn ℝ {x : ι → ℝ | ∀ i, 0 ≤ x i} (cobbDouglasFun 1 a) by
    convert h1.smul ha₀ using 1
    ext x
    simp [cobbDouglasFun_def]
  have hconv_orth : Convex ℝ {x : ι → ℝ | ∀ i, 0 ≤ x i} := fun x hx y hy u v hu hv _ i ↦
    add_nonneg (mul_nonneg hu (hx i)) (mul_nonneg hv (hy i))
  refine ⟨hconv_orth, fun x hx y hy u v hu hv huv ↦ ?_⟩
  classical
  set P := Finset.univ.filter (fun i : ι ↦ 0 < a i)
  have hprod_eq (w : ι → ℝ) : ∏ i, w i ^ a i = ∏ i ∈ P, w i ^ a i :=
    (Finset.prod_subset (Finset.filter_subset _ _) fun i _ hiP ↦ by
      have hai0 : a i = 0 := le_antisymm (not_lt.mp (by simpa [P] using hiP)) (ha i)
      simp [hai0]).symm
  have hsumP : ∑ i ∈ P, a i = 1 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiP ↦
      le_antisymm (not_lt.mp (by simpa [P] using hiP)) (ha i)
  simp only [cobbDouglasFun_def, one_mul, smul_eq_mul, hprod_eq]
  set z : ι → ℝ := u • x + v • y
  have hz_nonneg (i : ι) : 0 ≤ z i := add_nonneg (mul_nonneg hu (hx i)) (mul_nonneg hv (hy i))
  by_cases hzero : ∃ i ∈ P, z i = 0
  · obtain ⟨i₀, hi₀P, hzi₀⟩ := hzero
    have hai₀_pos : 0 < a i₀ := (Finset.mem_filter.mp hi₀P).2
    have hux : u * x i₀ = 0 := by
      have : 0 ≤ u * x i₀ := mul_nonneg hu (hx i₀)
      have : 0 ≤ v * y i₀ := mul_nonneg hv (hy i₀)
      have : u * x i₀ + v * y i₀ = 0 := hzi₀
      linarith
    have hvy : v * y i₀ = 0 := by
      have : 0 ≤ u * x i₀ := mul_nonneg hu (hx i₀)
      have : 0 ≤ v * y i₀ := mul_nonneg hv (hy i₀)
      have : u * x i₀ + v * y i₀ = 0 := hzi₀
      linarith
    have hterm_x : u * ∏ i ∈ P, x i ^ a i = 0 := by
      rcases mul_eq_zero.mp hux with rfl | hxi₀
      · simp
      · rw [Finset.prod_eq_zero hi₀P (by rw [hxi₀]; exact Real.zero_rpow hai₀_pos.ne'), mul_zero]
    have hterm_y : v * ∏ i ∈ P, y i ^ a i = 0 := by
      rcases mul_eq_zero.mp hvy with rfl | hyi₀
      · simp
      · rw [Finset.prod_eq_zero hi₀P (by rw [hyi₀]; exact Real.zero_rpow hai₀_pos.ne'), mul_zero]
    rw [hterm_x, hterm_y, add_zero]
    exact Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hz_nonneg i) (a i)
  · push Not at hzero
    have hz_pos (i : ι) (hi : i ∈ P) : 0 < z i :=
      lt_of_le_of_ne (hz_nonneg i) (hzero i hi).symm
    set Z := ∏ i ∈ P, z i ^ a i
    have hZ_pos : 0 < Z := Finset.prod_pos fun i hi ↦ Real.rpow_pos_of_pos (hz_pos i hi) (a i)
    have hratio (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
        ∏ i ∈ P, w i ^ a i ≤ Z * ∑ i ∈ P, a i * (w i / z i) := by
      have hamgm := Real.geom_mean_le_arith_mean_weighted P a (fun i ↦ w i / z i)
        (fun i _ ↦ ha i) hsumP (fun i hi ↦ div_nonneg (hw i) (hz_pos i hi).le)
      have hdiv_prod : ∏ i ∈ P, (w i / z i) ^ a i = (∏ i ∈ P, w i ^ a i) / Z := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ Real.div_rpow (hw i) (hz_nonneg i) (a i)
      rw [hdiv_prod, div_le_iff₀ hZ_pos, mul_comm] at hamgm
      exact hamgm
    calc u * ∏ i ∈ P, x i ^ a i + v * ∏ i ∈ P, y i ^ a i
        ≤ u * (Z * ∑ i ∈ P, a i * (x i / z i)) + v * (Z * ∑ i ∈ P, a i * (y i / z i)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hratio x hx) hu)
            (mul_le_mul_of_nonneg_left (hratio y hy) hv)
      _ = Z * ∑ i ∈ P, a i * ((u * x i + v * y i) / z i) := by
          rw [mul_left_comm u Z, mul_left_comm v Z, ← mul_add, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = Z * ∑ i ∈ P, a i := by
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hzi_eq : u * x i + v * y i = z i := rfl
          rw [hzi_eq, div_self (hz_pos i hi).ne', mul_one]
      _ = Z := by rw [hsumP, mul_one]

end CobbDouglas

section Witnesses

/-- Concrete fractional ratio witness `φ(x) = (x ^ 2 + 10 * x) / (1 + 10 * x)` on `[0, 1]`. -/
noncomputable def fractionalRatioWitness (x : ℝ) : ℝ :=
  (x ^ 2 + 10 * x) / (1 + 10 * x)

theorem fractionalRatioWitness_def (x : ℝ) :
    fractionalRatioWitness x = (x ^ 2 + 10 * x) / (1 + 10 * x) := rfl

private lemma strongConvexOn_quad_plus_ten :
    StrongConvexOn (Icc (0 : ℝ) 1) 2 (fun x : ℝ ↦ x ^ 2 + 10 * x) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]
  linarith [show (a * x + (1 - a) * y) ^ 2 + 10 * (a * x + (1 - a) * y) -
    (a * (x ^ 2 + 10 * x) + (1 - a) * (y ^ 2 + 10 * y) - a * (1 - a) * (2 / 2 * (x - y) ^ 2)) = 0
    by ring]

private lemma concaveOn_one_plus_ten :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x : ℝ ↦ 1 + 10 * x) :=
  ⟨convex_Icc 0 1, fun _ _ _ _ _ _ _ _ hab ↦ by simp only [smul_eq_mul]; linarith⟩

/-- `fractionalRatioWitness` is `(2 / 11)`-strongly quasiconvex on `[0, 1]`. -/
theorem isStronglyQuasiconvexOn_fractionalRatioWitness :
    IsStronglyQuasiconvexOn (Icc (0 : ℝ) 1) (2 / 11) fractionalRatioWitness :=
  isStronglyQuasiconvexOn_div_of_strongConvexOn_concaveOn strongConvexOn_quad_plus_ten
    (by norm_num) (fun x hx ↦ by nlinarith [hx.1]) concaveOn_one_plus_ten
    (fun x hx ↦ by linarith [hx.1]) (fun x hx ↦ by linarith [hx.2])

/-- `fractionalRatioWitness` is *not* convex on `[0, 1]`, separating `(2 / 11)`-strong
quasiconvexity strictly from convexity (`φ(1 / 2) = 7 / 8 > 1 / 2 = (φ(0) + φ(1)) / 2`). -/
theorem not_convexOn_fractionalRatioWitness :
    ¬ ConvexOn ℝ (Icc (0 : ℝ) 1) fractionalRatioWitness := fun hconv ↦ by
  have hmid := @hconv.2 0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one)
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [fractionalRatioWitness_def, smul_eq_mul] at hmid; norm_num at hmid

/-- `fractionalRatioWitness` attains a unique global minimizer on `[0, 1]` (namely `0`). -/
theorem existsUnique_isMinOn_fractionalRatioWitness :
    ∃! xstar, xstar ∈ Icc (0 : ℝ) 1 ∧ IsMinOn fractionalRatioWitness (Icc (0 : ℝ) 1) xstar :=
  existsUnique_isMinOn_div_of_strongConvexOn_concaveOn (M := 11) ⟨0, left_mem_Icc.mpr zero_le_one⟩
    isClosed_Icc strongConvexOn_quad_plus_ten (by norm_num) (by fun_prop)
    (fun x hx ↦ by nlinarith [hx.1]) concaveOn_one_plus_ten (by fun_prop)
    (fun x hx ↦ by linarith [hx.1]) (fun x hx ↦ by linarith [hx.2])

/-- **Sharpness of `0 ≤ f x`** in `quasiconvexOn_div_of_convexOn_concaveOn`: on `[-1, 1]`,
`f(x) = x ^ 2 - 4` is convex and `g(x) = 2 - x ^ 2` is concave and strictly positive, yet
`f / g` is not quasiconvex on `[-1, 1]` (`φ(0) = -2 > -3 = max(φ(-1), φ(1))`). -/
theorem not_quasiconvexOn_signedRatioWitness :
    ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun x : ℝ ↦ x ^ 2 - 4) ∧
      ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun x : ℝ ↦ 2 - x ^ 2) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, 0 < 2 - x ^ 2) ∧
      ¬ QuasiconvexOn ℝ (Icc (-1 : ℝ) 1) (fun x : ℝ ↦ (x ^ 2 - 4) / (2 - x ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨convex_Icc (-1) 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq] at hb ⊢
    have hdiff : a * (x ^ 2 - 4) + (1 - a) * (y ^ 2 - 4) - ((a * x + (1 - a) * y) ^ 2 - 4) =
        a * (1 - a) * (x - y) ^ 2 := by ring
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  · refine ⟨convex_Icc (-1) 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq] at hb ⊢
    have hdiff : 2 - (a * x + (1 - a) * y) ^ 2 - (a * (2 - x ^ 2) + (1 - a) * (2 - y ^ 2)) =
        a * (1 - a) * (x - y) ^ 2 := by ring
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  · intro x hx
    nlinarith [hx.1, hx.2]
  · intro hqc
    rw [quasiconvexOn_iff_le_max] at hqc
    have hmid := @hqc.2 (-1) ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, by norm_num⟩
      (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid
    norm_num at hmid

/-- **Sharpness of `0 < ρ`** in `IsStronglyQuasiconvexOn.existsUnique_isMinOn`: `Real.exp` is
`0`-strongly quasiconvex and continuous on `Set.univ : Set ℝ`, yet admits no global minimizer. -/
theorem isStronglyQuasiconvexOn_zero_exp_and_not_exists_isMinOn :
    IsStronglyQuasiconvexOn Set.univ 0 Real.exp ∧
      ContinuousOn Real.exp Set.univ ∧
      ¬ ∃ xstar : ℝ, IsMinOn Real.exp Set.univ xstar := by
  refine ⟨isStronglyQuasiconvexOn_zero_iff.mpr convexOn_exp.quasiconvexOn,
    Real.continuous_exp.continuousOn, ?_⟩
  rintro ⟨xstar, hmin⟩
  have hle : Real.exp xstar ≤ Real.exp (xstar - 1) := hmin (mem_univ (xstar - 1))
  have hlt : Real.exp (xstar - 1) < Real.exp xstar := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Non-degenerate 2D Cobb–Douglas fractional benchmark on `[1, 2]² ⊆ Fin 2 → ℝ`: minimizing
`(x 0 ^ 2 + x 1 ^ 2 + 1) / cobbDouglasFun 1 ![1 / 2, 1 / 2] x` admits a unique global minimizer. -/
theorem existsUnique_isMinOn_quad_div_cobbDouglas :
    let K : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Icc (1 : ℝ) 2
    ∃! xstar, xstar ∈ K ∧ IsMinOn
      (fun x : Fin 2 → ℝ ↦ (x 0 ^ 2 + x 1 ^ 2 + 1) / cobbDouglasFun 1 ![1 / 2, 1 / 2] x)
      K xstar := by
  intro K
  have hK_conv : Convex ℝ K := convex_pi fun _ _ ↦ convex_Icc 1 2
  have hK_closed : IsClosed K := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hf_sc : StrongConvexOn K 2 (fun x : Fin 2 → ℝ ↦ x 0 ^ 2 + x 1 ^ 2 + 1) := by
    refine ⟨hK_conv, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    have hn : ‖x - y‖ ≤ max |x 0 - y 0| |x 1 - y 1| :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
        fin_cases i <;> simp [Real.norm_eq_abs]
    have hsq : ‖x - y‖ ^ 2 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      rcases max_cases |x 0 - y 0| |x 1 - y 1| with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
        rw [h0] at hn <;>
        nlinarith [norm_nonneg (x - y), sq_abs (x 0 - y 0), sq_abs (x 1 - y 1),
          sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    rw [hb_eq] at hb ⊢
    nlinarith [mul_nonneg ha hb]
  have ha : ∀ i : Fin 2, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hsum : ∑ i : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 := by
    simp [Fin.sum_univ_two]; norm_num
  have hsub : K ⊆ {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} := fun x hx i ↦ by linarith [(hx i trivial).1]
  exact existsUnique_isMinOn_div_of_strongConvexOn_concaveOn (M := 2)
    ⟨fun _ ↦ 1, fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩ hK_closed hf_sc (by norm_num) (by fun_prop)
    (fun x _ ↦ by positivity)
    ((concaveOn_cobbDouglasFun zero_le_one ha hsum).subset hsub hK_conv)
    ((continuousOn_cobbDouglasFun 1 ha).mono hsub)
    (fun x hx ↦ cobbDouglasFun_pos zero_lt_one _ fun i ↦ by linarith [(hx i trivial).1])
    (fun x hx ↦ by
      have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (![1 / 2, 1 / 2] : Fin 2 → ℝ)
        x (fun i _ ↦ ha i) hsum (fun i _ ↦ hsub hx i)
      simp only [cobbDouglasFun_def, one_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hamgm ⊢
      linarith [(hx 0 trivial).2, (hx 1 trivial).2])

end Witnesses

end NonsmoothOptimization
