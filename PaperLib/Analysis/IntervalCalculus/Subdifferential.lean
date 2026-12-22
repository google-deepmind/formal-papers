/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.IntervalCalculus.Topology
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv

/-!
# Convexity, $gH$-Differentiability, $gH$-Subdifferentials, and Optimality

Interval-valued convex analysis, $gH$-differentiability, Fr\'echet $gH$-gradients,
$gH$-directional derivatives, $gH$-subdifferentials, Fermat optimality conditions, and
pointwise maximum directional derivatives on `NonemptyInterval ℝ` ($I(\mathbb{R})$) and
`WithTop (NonemptyInterval ℝ)` ($I_+(\mathbb{R})$).

## Main declarations

* `NonemptyInterval.IsIntervalConvexOn`, `NonemptyInterval.isIntervalConvexOn_def`,
  `NonemptyInterval.isIntervalConvexOn_iff`, `NonemptyInterval.IsIntervalConvexOn.add`,
  `NonemptyInterval.IsIntervalConvexOn.smulReal_of_nonneg`.
* `NonemptyInterval.effectiveDom`, `NonemptyInterval.IsExtIntervalConvexOn`,
  `NonemptyInterval.isExtIntervalConvexOn_iff`,
  `NonemptyInterval.isGHContinuousAt_iff_endpoints`,
  `NonemptyInterval.isGHContinuousWithinAt_iff_endpoints`,
  `NonemptyInterval.isGHContinuousOn_iff_endpoints`,
  `NonemptyInterval.continuousOn_of_isIntervalConvexOn`,
  `NonemptyInterval.continuousOn_interior_of_isIntervalConvexOn`.
* `NonemptyInterval.HasGHDerivAt`, `NonemptyInterval.hasGHDerivAt_of_hasDerivAt`,
  `NonemptyInterval.HasGHDerivAt.unique`, `NonemptyInterval.HasGHPartialDerivAt`,
  `NonemptyInterval.ghPartialDeriv`, `NonemptyInterval.ghGrad`,
  `NonemptyInterval.HasGHFDerivAt`, `NonemptyInterval.HasGHFDerivAt.unique`,
  `NonemptyInterval.HasGHFDerivAt.hasGHPartialDerivAt`,
  `NonemptyInterval.HasGHFDerivAt.eq_ghGrad`,
  `NonemptyInterval.HasGHFDerivAt.hasGHDirDerivAt`,
  `NonemptyInterval.HasGHDirDerivAt`, `NonemptyInterval.ghDirDeriv`,
  `NonemptyInterval.HasGHDirDerivAt.unique`,
  `NonemptyInterval.hasGHDirDerivAt_of_isIntervalConvexOn`.
* `NonemptyInterval.ghSubdiff`, `NonemptyInterval.extGhSubdiff`,
  `NonemptyInterval.isClosed_ghSubdiff`, `NonemptyInterval.isPiIntervalConvex_ghSubdiff`,
  `NonemptyInterval.ghSubdiff_smulReal_of_pos`,
  `NonemptyInterval.piDotInterval_domLe_of_mem_ghSubdiff`,
  `NonemptyInterval.ghSubdiff_eq_singleton_of_hasGHFDerivAt`.
* `NonemptyInterval.IsIntervalWeakEfficient`, `NonemptyInterval.IsIntervalEfficient`,
  `NonemptyInterval.IsIntervalParetoWeakEfficient`,
  `NonemptyInterval.isIntervalWeakEfficient_iff_zero_mem_ghSubdiff`,
  `NonemptyInterval.isIntervalEfficient_of_isIntervalWeakEfficient`,
  `NonemptyInterval.isIntervalParetoWeakEfficient_iff_forall_snd_ghDirDeriv_nonneg`,
  `NonemptyInterval.zero_mem_ghGrad_of_isIntervalParetoWeakEfficient`,
  `NonemptyInterval.isIntervalParetoWeakEfficient_of_zero_mem_ghGrad`.
* `NonemptyInterval.finsetMaxActive`, `NonemptyInterval.finsetMaxActive_nonempty`,
  `NonemptyInterval.isIntervalConvexOn_finsetMaxDom`,
  `NonemptyInterval.continuousWithinAt_finsetMaxDom`,
  `NonemptyInterval.continuousOn_finsetMaxDom`,
  `NonemptyInterval.comparable_of_mem_finsetMaxActive_hasGHDirDerivAt`,
  `NonemptyInterval.hasGHDirDerivAt_finsetMaxDom`,
  `NonemptyInterval.hasGHDirDerivAt_finsetMaxDom_of_mem_interior`,
  `NonemptyInterval.hasGHDirDerivAt_finsetMaxDom_of_finiteDimensional`.

## References

* Anshika, Debdas Ghosh, Ram Surat Chauhan, Radko Mesiar, *Generalized-Hukuhara Subdifferential
  Analysis and Its Application in Nonconvex Composite Optimization Problems with Interval-valued
  Functions*, arXiv:2109.14586 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NonemptyInterval

namespace NonemptyInterval

/-! ### 1. Convexity and $gH$-continuity -/

section Convexity

section VectorConvexity

variable {E : Type*} [AddCommMonoid E] [SMul ℝ E]

/-- Interval convexity of `T : E → NonemptyInterval ℝ` on `S`: `S` is convex and
`T (a • x + b • y) ≼ a ⊙ T x ⊕ b ⊙ T y` for all `x, y ∈ S` and `a, b ≥ 0` with `a + b = 1`. -/
def IsIntervalConvexOn (S : Set E) (T : E → NonemptyInterval ℝ) : Prop :=
  Convex ℝ S ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    (T (a • x + b • y)).domLe ((T x).smulReal a + (T y).smulReal b)

/-- Definitional characterization of `IsIntervalConvexOn`. -/
theorem isIntervalConvexOn_def (S : Set E) (T : E → NonemptyInterval ℝ) :
    IsIntervalConvexOn S T ↔ Convex ℝ S ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (T (a • x + b • y)).domLe ((T x).smulReal a + (T y).smulReal b) := Iff.rfl

/-- An interval-valued map is convex on `S` if and only if both endpoint maps are convex on `S`. -/
theorem isIntervalConvexOn_iff (S : Set E) (T : E → NonemptyInterval ℝ) :
    IsIntervalConvexOn S T ↔
      ConvexOn ℝ S (fun x ↦ (T x).fst) ∧ ConvexOn ℝ S (fun x ↦ (T x).snd) := by
  constructor
  · rintro ⟨hS, hT⟩
    refine ⟨⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩, ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
    · have h := (domLe_iff _ _).1 (hT hx hy ha hb hab)
      simpa only [fst_add, fst_smulReal_of_nonneg ha, fst_smulReal_of_nonneg hb, smul_eq_mul]
        using h.1
    · have h := (domLe_iff _ _).1 (hT hx hy ha hb hab)
      simpa only [snd_add, snd_smulReal_of_nonneg ha, snd_smulReal_of_nonneg hb, smul_eq_mul]
        using h.2
  · rintro ⟨hfst, hsnd⟩
    refine ⟨hfst.1, fun x hx y hy a b ha hb hab ↦ (domLe_iff _ _).2 ⟨?_, ?_⟩⟩
    · simpa only [fst_add, fst_smulReal_of_nonneg ha, fst_smulReal_of_nonneg hb, smul_eq_mul]
        using hfst.2 hx hy ha hb hab
    · simpa only [snd_add, snd_smulReal_of_nonneg ha, snd_smulReal_of_nonneg hb, smul_eq_mul]
        using hsnd.2 hx hy ha hb hab

/-- The domain of an interval-convex map is convex. -/
theorem IsIntervalConvexOn.convex {S : Set E} {T : E → NonemptyInterval ℝ}
    (hT : IsIntervalConvexOn S T) : Convex ℝ S := hT.1

/-- The lower endpoint of an interval-convex map is convex. -/
theorem IsIntervalConvexOn.fst {S : Set E} {T : E → NonemptyInterval ℝ}
    (hT : IsIntervalConvexOn S T) : ConvexOn ℝ S (fun x ↦ (T x).fst) :=
  ((isIntervalConvexOn_iff S T).1 hT).1

/-- The upper endpoint of an interval-convex map is convex. -/
theorem IsIntervalConvexOn.snd {S : Set E} {T : E → NonemptyInterval ℝ}
    (hT : IsIntervalConvexOn S T) : ConvexOn ℝ S (fun x ↦ (T x).snd) :=
  ((isIntervalConvexOn_iff S T).1 hT).2

/-- Restriction of an interval-convex map to a convex subset remains interval-convex. -/
theorem IsIntervalConvexOn.subset {S S' : Set E} {T : E → NonemptyInterval ℝ}
    (hT : IsIntervalConvexOn S T) (hSS' : S' ⊆ S) (hS' : Convex ℝ S') :
    IsIntervalConvexOn S' T :=
  ⟨hS', fun _ hx _ hy ↦ hT.2 (hSS' hx) (hSS' hy)⟩

/-- Unit-parameter `[0, 1]` convexity inequality for `IsIntervalConvexOn`. -/
theorem IsIntervalConvexOn.domLe_combo_of_unit {S : Set E} {T : E → NonemptyInterval ℝ}
    (hT : IsIntervalConvexOn S T) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (T ((1 - t) • x + t • y)).domLe ((T x).smulReal (1 - t) + (T y).smulReal t) :=
  hT.2 hx hy (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)

/-- Characterization of `IsIntervalConvexOn` via the `[0, 1]` convex combination parameter. -/
theorem isIntervalConvexOn_iff_unit (S : Set E) (T : E → NonemptyInterval ℝ) :
    IsIntervalConvexOn S T ↔ Convex ℝ S ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S →
      ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
        (T ((1 - t) • x + t • y)).domLe ((T x).smulReal (1 - t) + (T y).smulReal t) := by
  refine ⟨fun h ↦ ⟨h.convex, fun _ hx _ hy _ ht0 ht1 ↦ h.domLe_combo_of_unit hx hy ht0 ht1⟩,
    fun ⟨hS, hT⟩ ↦ ⟨hS, fun _ hx _ hy a b ha hb hab ↦ ?_⟩⟩
  have hle : b ≤ 1 := by linarith
  have haeq : a = 1 - b := by linarith
  simpa only [haeq] using hT hx hy hb hle

/-- Sum of two interval-convex maps on `S` is interval-convex on `S`. -/
theorem IsIntervalConvexOn.add {S : Set E} {T₁ T₂ : E → NonemptyInterval ℝ}
    (h₁ : IsIntervalConvexOn S T₁) (h₂ : IsIntervalConvexOn S T₂) :
    IsIntervalConvexOn S (T₁ + T₂) :=
  ⟨h₁.1, fun _ hx _ hy _ _ ha hb hab ↦ by
    simpa only [Pi.add_apply, smulReal_add, add_add_add_comm] using
      add_domLe_add (h₁.2 hx hy ha hb hab) (h₂.2 hx hy ha hb hab)⟩

/-- Nonnegative real scaling preserves interval convexity on `S`. -/
theorem IsIntervalConvexOn.smulReal_of_nonneg {S : Set E} {T : E → NonemptyInterval ℝ}
    (hT : IsIntervalConvexOn S T) {α : ℝ} (hα : 0 ≤ α) :
    IsIntervalConvexOn S (fun x ↦ (T x).smulReal α) :=
  ⟨hT.1, fun _ hx _ hy _ _ ha hb hab ↦ by
    have h := smulReal_domLe_of_nonneg hα (hT.2 hx hy ha hb hab)
    simpa only [smulReal_add, smulReal_smulReal, mul_comm α] using h⟩

end VectorConvexity

section ExtendedConvexity

/-- Effective domain `{x ∈ S | T x ≠ ⊤}` of an extended interval-valued map
`T : E → WithTop (NonemptyInterval ℝ)`. -/
def effectiveDom {E : Type*} (S : Set E) (T : E → WithTop (NonemptyInterval ℝ)) : Set E :=
  {x ∈ S | T x ≠ ⊤}

/-- Definitional characterization of `effectiveDom`. -/
theorem effectiveDom_def {E : Type*} (S : Set E) (T : E → WithTop (NonemptyInterval ℝ)) :
    effectiveDom S T = {x ∈ S | T x ≠ ⊤} := rfl

@[simp, grind =] theorem mem_effectiveDom_iff {E : Type*} (S : Set E)
    (T : E → WithTop (NonemptyInterval ℝ)) (x : E) :
    x ∈ effectiveDom S T ↔ x ∈ S ∧ T x ≠ ⊤ := Iff.rfl

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Extended interval convexity of `T : E → WithTop (NonemptyInterval ℝ)` on `S`. -/
def IsExtIntervalConvexOn (S : Set E) (T : E → WithTop (NonemptyInterval ℝ)) : Prop :=
  Convex ℝ S ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    extDomLe (toExtOfWithTop (T (a • x + b • y)))
      (extAdd (extSmulReal a (toExtOfWithTop (T x))) (extSmulReal b (toExtOfWithTop (T y))))

/-- Definitional characterization of `IsExtIntervalConvexOn`. -/
theorem isExtIntervalConvexOn_def (S : Set E) (T : E → WithTop (NonemptyInterval ℝ)) :
    IsExtIntervalConvexOn S T ↔ Convex ℝ S ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        extDomLe (toExtOfWithTop (T (a • x + b • y)))
          (extAdd (extSmulReal a (toExtOfWithTop (T x)))
            (extSmulReal b (toExtOfWithTop (T y)))) := Iff.rfl

private theorem extSmulReal_toExtOfWithTop_ne_bot {r : ℝ} (hr : 0 ≤ r)
    (w : WithTop (NonemptyInterval ℝ)) : extSmulReal r (toExtOfWithTop w) ≠ ⊥ := by
  rcases hr.eq_or_lt with rfl | hr0
  · rw [zero_extSmulReal, ← toExt_zero]; exact toExt_ne_bot 0
  · cases w with
    | top => simp [extSmulReal_top_of_pos hr0]
    | coe W => simp

/-- Extended interval convexity on `S` holds if and only if `S` is convex and `T` is
interval-convex on its effective domain `effectiveDom S T`. -/
theorem isExtIntervalConvexOn_iff (S : Set E) (T : E → WithTop (NonemptyInterval ℝ)) :
    IsExtIntervalConvexOn S T ↔
      Convex ℝ S ∧ IsIntervalConvexOn (effectiveDom S T) (fun x ↦ WithTop.untopD 0 (T x)) := by
  constructor
  · rintro ⟨hS, hT⟩
    have hdom : Convex ℝ (effectiveDom S T) := fun x hx y hy a b ha hb hab ↦ by
      refine ⟨hS hx.1 hy.1 ha hb hab, ?_⟩
      lift T x to NonemptyInterval ℝ using hx.2 with X hX
      lift T y to NonemptyInterval ℝ using hy.2 with Y hY
      have hle := hT hx.1 hy.1 ha hb hab
      rw [← hX, ← hY] at hle
      simp only [toExtOfWithTop_coe, extSmulReal_coe, extAdd_coe_coe] at hle
      intro htop
      rw [htop, toExtOfWithTop_top, top_extDomLe_iff] at hle
      exact toExt_ne_top _ hle
    refine ⟨hS, hdom, fun x hx y hy a b ha hb hab ↦ ?_⟩
    lift T x to NonemptyInterval ℝ using hx.2 with X hX
    lift T y to NonemptyInterval ℝ using hy.2 with Y hY
    have hxy := hdom hx hy ha hb hab
    lift T (a • x + b • y) to NonemptyInterval ℝ using hxy.2 with Z hZ
    have hle := hT hx.1 hy.1 ha hb hab
    rw [← hX, ← hY, ← hZ] at hle
    simp only [toExtOfWithTop_coe, extSmulReal_coe, extAdd_coe_coe, extDomLe_coe_coe] at hle
    simpa only [← hX, ← hY, ← hZ, WithTop.untopD_coe] using hle
  · rintro ⟨hS, hdom⟩
    refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rcases ha.eq_or_lt with rfl | ha0
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_smul, one_smul, zero_add, zero_extSmulReal, one_extSmulReal, zero_extAdd]
      exact extDomLe_refl _
    rcases hb.eq_or_lt with rfl | hb0
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp only [zero_smul, one_smul, add_zero, zero_extSmulReal, one_extSmulReal, extAdd_zero]
      exact extDomLe_refl _
    rcases eq_or_ne (T x) ⊤ with hxtop | hxne
    · rw [hxtop, toExtOfWithTop_top, extSmulReal_top_of_pos ha0,
        top_extAdd_of_ne_bot (extSmulReal_toExtOfWithTop_ne_bot hb0.le _)]
      exact extDomLe_top _
    rcases eq_or_ne (T y) ⊤ with hytop | hyne
    · rw [hytop, toExtOfWithTop_top, extSmulReal_top_of_pos hb0,
        extAdd_top_of_ne_bot (extSmulReal_toExtOfWithTop_ne_bot ha0.le _)]
      exact extDomLe_top _
    have hxy := hdom.convex ⟨hx, hxne⟩ ⟨hy, hyne⟩ ha0.le hb0.le hab
    have hle := hdom.2 ⟨hx, hxne⟩ ⟨hy, hyne⟩ ha0.le hb0.le hab
    lift T x to NonemptyInterval ℝ using hxne with X hX
    lift T y to NonemptyInterval ℝ using hyne with Y hY
    lift T (a • x + b • y) to NonemptyInterval ℝ using hxy.2 with Z hZ
    simp only [WithTop.untopD_coe] at hle
    simpa only [← hX, ← hY, ← hZ, toExtOfWithTop_coe, extSmulReal_coe, extAdd_coe_coe,
      extDomLe_coe_coe] using hle

/-- Endpoint characterization of extended interval convexity. -/
theorem isExtIntervalConvexOn_iff_endpoints (S : Set E) (T : E → WithTop (NonemptyInterval ℝ)) :
    IsExtIntervalConvexOn S T ↔ Convex ℝ S ∧
      ConvexOn ℝ (effectiveDom S T) (fun x ↦ (WithTop.untopD 0 (T x)).fst) ∧
      ConvexOn ℝ (effectiveDom S T) (fun x ↦ (WithTop.untopD 0 (T x)).snd) := by
  rw [isExtIntervalConvexOn_iff, isIntervalConvexOn_iff]

/-- Extended interval convexity holds iff the inequality holds for `a, b > 0` with `a + b = 1`. -/
theorem isExtIntervalConvexOn_iff_open (S : Set E) (T : E → WithTop (NonemptyInterval ℝ)) :
    IsExtIntervalConvexOn S T ↔ Convex ℝ S ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S →
      ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
        extDomLe (toExtOfWithTop (T (a • x + b • y)))
          (extAdd (extSmulReal a (toExtOfWithTop (T x)))
            (extSmulReal b (toExtOfWithTop (T y)))) := by
  refine ⟨fun ⟨hS, hT⟩ ↦ ⟨hS, fun _ hx _ hy _ _ ha hb hab ↦ hT hx hy ha.le hb.le hab⟩,
    fun ⟨hS, hT⟩ ↦ ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  rcases ha.eq_or_lt with rfl | ha0
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp only [zero_smul, one_smul, zero_add, zero_extSmulReal, one_extSmulReal, zero_extAdd]
    exact extDomLe_refl _
  rcases hb.eq_or_lt with rfl | hb0
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp only [zero_smul, one_smul, add_zero, zero_extSmulReal, one_extSmulReal, extAdd_zero]
    exact extDomLe_refl _
  exact hT hx hy ha0 hb0 hab

end ExtendedConvexity

section Continuity

section Topological

variable {α : Type*} [TopologicalSpace α]

/-- Metric characterization of $gH$-continuity at `x₀`. -/
theorem continuousAt_iff_tendsto_ghDist {T : α → NonemptyInterval ℝ} {x₀ : α} :
    ContinuousAt T x₀ ↔ Tendsto (fun x ↦ (T x).ghDist (T x₀)) (𝓝 x₀) (𝓝 0) :=
  tendsto_ghDist_iff_tendsto.symm

/-- Metric characterization of $gH$-continuity within `S` at `x₀`. -/
theorem continuousWithinAt_iff_tendsto_ghDist {T : α → NonemptyInterval ℝ} {S : Set α} {x₀ : α} :
    ContinuousWithinAt T S x₀ ↔ Tendsto (fun x ↦ (T x).ghDist (T x₀)) (𝓝[S] x₀) (𝓝 0) :=
  tendsto_ghDist_iff_tendsto.symm

/-- A map into `NonemptyInterval ℝ` is $gH$-continuous at `x₀` iff its endpoints are
continuous at `x₀`. -/
theorem isGHContinuousAt_iff_endpoints {T : α → NonemptyInterval ℝ} {x₀ : α} :
    ContinuousAt T x₀ ↔
      ContinuousAt (fun x ↦ (T x).fst) x₀ ∧ ContinuousAt (fun x ↦ (T x).snd) x₀ :=
  continuousAt_iff_continuousAt_endpoints

/-- A map into `NonemptyInterval ℝ` is $gH$-continuous within `S` at `x₀` iff its endpoints are
continuous within `S` at `x₀`. -/
theorem isGHContinuousWithinAt_iff_endpoints {T : α → NonemptyInterval ℝ} {S : Set α} {x₀ : α} :
    ContinuousWithinAt T S x₀ ↔
      ContinuousWithinAt (fun x ↦ (T x).fst) S x₀ ∧
        ContinuousWithinAt (fun x ↦ (T x).snd) S x₀ :=
  tendsto_iff_tendsto_endpoints

/-- A map into `NonemptyInterval ℝ` is $gH$-continuous on `S` iff its endpoints are
continuous on `S`. -/
theorem isGHContinuousOn_iff_endpoints {T : α → NonemptyInterval ℝ} {S : Set α} :
    ContinuousOn T S ↔
      ContinuousOn (fun x ↦ (T x).fst) S ∧ ContinuousOn (fun x ↦ (T x).snd) S := by
  simp only [ContinuousOn, isGHContinuousWithinAt_iff_endpoints, forall_and]

end Topological

section FiniteDimConvexCont

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An interval-convex map on an open convex set in a finite-dimensional real normed space
(in particular `ι → ℝ` for `[Fintype ι]`) is $gH$-continuous there. -/
theorem continuousOn_of_isIntervalConvexOn {U : Set E} (hU : IsOpen U)
    {T : E → NonemptyInterval ℝ} (hT : IsIntervalConvexOn U T) : ContinuousOn T U :=
  isGHContinuousOn_iff_endpoints.2 ⟨hT.fst.continuousOn hU, hT.snd.continuousOn hU⟩

/-- An interval-convex map on `S` in a finite-dimensional real normed space is $gH$-continuous
on `interior S`. -/
theorem continuousOn_interior_of_isIntervalConvexOn {S : Set E}
    {T : E → NonemptyInterval ℝ} (hT : IsIntervalConvexOn S T) : ContinuousOn T (interior S) :=
  isGHContinuousOn_iff_endpoints.2 ⟨hT.fst.continuousOn_interior, hT.snd.continuousOn_interior⟩

end FiniteDimConvexCont

end Continuity

end Convexity

/-! ### 2. $gH$-derivatives, Fr\'echet $gH$-differentiability, and $gH$-directional derivatives -/

section Differentiation

private lemma fst_smulReal_ghSub (r : ℝ) (X Y : NonemptyInterval ℝ) :
    ((X.ghSub Y).smulReal r).fst = min (r * (X.fst - Y.fst)) (r * (X.snd - Y.snd)) := by
  rw [fst_smulReal, fst_ghSub, snd_ghSub]
  rcases le_total (X.fst - Y.fst) (X.snd - Y.snd) with h | h <;> simp [h, min_comm]

private lemma snd_smulReal_ghSub (r : ℝ) (X Y : NonemptyInterval ℝ) :
    ((X.ghSub Y).smulReal r).snd = max (r * (X.fst - Y.fst)) (r * (X.snd - Y.snd)) := by
  rw [snd_smulReal, fst_ghSub, snd_ghSub]
  rcases le_total (X.fst - Y.fst) (X.snd - Y.snd) with h | h <;> simp [h, max_comm]

section OneD

/-- One-dimensional generalized Hukuhara ($gH$) derivative `HasGHDerivAt T d x₀`:
`h⁻¹ ⊙ (T (x₀ + h) ⊖_{gH} T x₀) → d` as `h → 0`, `h ≠ 0`. -/
def HasGHDerivAt (T : ℝ → NonemptyInterval ℝ) (d : NonemptyInterval ℝ) (x₀ : ℝ) : Prop :=
  Tendsto (fun h : ℝ ↦ ((T (x₀ + h)).ghSub (T x₀)).smulReal h⁻¹) (𝓝[≠] 0) (𝓝 d)

/-- Definitional characterization of `HasGHDerivAt`. -/
theorem hasGHDerivAt_def (T : ℝ → NonemptyInterval ℝ) (d : NonemptyInterval ℝ) (x₀ : ℝ) :
    HasGHDerivAt T d x₀ ↔
      Tendsto (fun h : ℝ ↦ ((T (x₀ + h)).ghSub (T x₀)).smulReal h⁻¹) (𝓝[≠] 0) (𝓝 d) := Iff.rfl

/-- Uniqueness of the one-dimensional $gH$-derivative. -/
theorem HasGHDerivAt.unique {T : ℝ → NonemptyInterval ℝ} {d₁ d₂ : NonemptyInterval ℝ} {x₀ : ℝ}
    (h₁ : HasGHDerivAt T d₁ x₀) (h₂ : HasGHDerivAt T d₂ x₀) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- If both endpoints of `T : ℝ → NonemptyInterval ℝ` are differentiable at `x₀` with derivatives
`l` and `u`, then `T` is $gH$-differentiable at `x₀` with derivative `[min l u, max l u]`. -/
theorem hasGHDerivAt_of_hasDerivAt {T : ℝ → NonemptyInterval ℝ} {l u x₀ : ℝ}
    (hl : HasDerivAt (fun x ↦ (T x).fst) l x₀) (hu : HasDerivAt (fun x ↦ (T x).snd) u x₀) :
    HasGHDerivAt T ⟨(min l u, max l u), min_le_max⟩ x₀ := by
  rw [hasGHDerivAt_def, tendsto_iff_tendsto_endpoints]
  have hl' : Tendsto (fun h : ℝ ↦ h⁻¹ * ((T (x₀ + h)).fst - (T x₀).fst)) (𝓝[≠] 0) (𝓝 l) := by
    simpa [smul_eq_mul] using hl.tendsto_slope_zero
  have hu' : Tendsto (fun h : ℝ ↦ h⁻¹ * ((T (x₀ + h)).snd - (T x₀).snd)) (𝓝[≠] 0) (𝓝 u) := by
    simpa [smul_eq_mul] using hu.tendsto_slope_zero
  exact ⟨by simpa only [fst_smulReal_ghSub] using hl'.min hu',
    by simpa only [snd_smulReal_ghSub] using hl'.max hu'⟩

end OneD

section PartialDeriv

variable {ι : Type*}

/-- The `i`-th $gH$-partial derivative predicate `HasGHPartialDerivAt T d x₀ i`. -/
def HasGHPartialDerivAt (T : (ι → ℝ) → NonemptyInterval ℝ) (d : NonemptyInterval ℝ)
    (x₀ : ι → ℝ) (i : ι) : Prop := by
  classical
  exact HasGHDerivAt (fun h : ℝ ↦ T (Function.update x₀ i (x₀ i + h))) d 0

/-- Definitional characterization of `HasGHPartialDerivAt`. -/
theorem hasGHPartialDerivAt_def (T : (ι → ℝ) → NonemptyInterval ℝ) (d : NonemptyInterval ℝ)
    (x₀ : ι → ℝ) (i : ι) : HasGHPartialDerivAt T d x₀ i ↔
      Tendsto (fun h : ℝ ↦
        ((T (@Function.update _ _ (Classical.decEq ι) x₀ i (x₀ i + h))).ghSub (T x₀)).smulReal h⁻¹)
        (𝓝[≠] 0) (𝓝 d) := by
  classical
  simp only [HasGHPartialDerivAt, hasGHDerivAt_def, zero_add, add_zero, Function.update_eq_self]

/-- Characterization of `HasGHPartialDerivAt` using `Pi.single`. -/
theorem hasGHPartialDerivAt_iff_piSingle [DecidableEq ι] (T : (ι → ℝ) → NonemptyInterval ℝ)
    (d : NonemptyInterval ℝ) (x₀ : ι → ℝ) (i : ι) : HasGHPartialDerivAt T d x₀ i ↔
      Tendsto (fun h : ℝ ↦ ((T (x₀ + Pi.single i h)).ghSub (T x₀)).smulReal h⁻¹)
        (𝓝[≠] 0) (𝓝 d) := by
  rw [hasGHPartialDerivAt_def]
  have hup : ∀ h : ℝ,
      @Function.update ι (fun _ ↦ ℝ) (Classical.decEq ι) x₀ i (x₀ i + h) =
        x₀ + Pi.single i h := fun h ↦ by
    funext j; by_cases hj : j = i <;> simp [hj]
  simp_rw [hup]

/-- Uniqueness of the `i`-th $gH$-partial derivative. -/
theorem HasGHPartialDerivAt.unique {T : (ι → ℝ) → NonemptyInterval ℝ}
    {d₁ d₂ : NonemptyInterval ℝ} {x₀ : ι → ℝ} {i : ι}
    (h₁ : HasGHPartialDerivAt T d₁ x₀ i) (h₂ : HasGHPartialDerivAt T d₂ x₀ i) : d₁ = d₂ :=
  HasGHDerivAt.unique h₁ h₂

/-- Endpoint differentiability criterion for the `i`-th $gH$-partial derivative. -/
theorem hasGHPartialDerivAt_of_hasDerivAt {T : (ι → ℝ) → NonemptyInterval ℝ}
    {l u : ℝ} {x₀ : ι → ℝ} {i : ι}
    (hl : HasDerivAt
      (fun h : ℝ ↦ (T (@Function.update _ _ (Classical.decEq ι) x₀ i (x₀ i + h))).fst) l 0)
    (hu : HasDerivAt
      (fun h : ℝ ↦ (T (@Function.update _ _ (Classical.decEq ι) x₀ i (x₀ i + h))).snd) u 0) :
    HasGHPartialDerivAt T ⟨(min l u, max l u), min_le_max⟩ x₀ i := by
  classical
  simpa only [HasGHPartialDerivAt] using hasGHDerivAt_of_hasDerivAt hl hu

/-- Totalized `i`-th $gH$-partial derivative of `T` at `x₀` (defaulting to `0` when absent). -/
noncomputable def ghPartialDeriv (T : (ι → ℝ) → NonemptyInterval ℝ) (x₀ : ι → ℝ) (i : ι) :
    NonemptyInterval ℝ := by
  classical
  exact if h : ∃ d, HasGHPartialDerivAt T d x₀ i then h.choose else 0

/-- Definitional characterization of `ghPartialDeriv`. -/
theorem ghPartialDeriv_def (T : (ι → ℝ) → NonemptyInterval ℝ) (x₀ : ι → ℝ) (i : ι) :
    ghPartialDeriv T x₀ i =
      @dite _ (∃ d, HasGHPartialDerivAt T d x₀ i) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by
  classical rfl

/-- If `T` has `i`-th $gH$-partial derivative `d` at `x₀`, then `ghPartialDeriv T x₀ i = d`. -/
theorem HasGHPartialDerivAt.ghPartialDeriv_eq {T : (ι → ℝ) → NonemptyInterval ℝ}
    {d : NonemptyInterval ℝ} {x₀ : ι → ℝ} {i : ι} (h : HasGHPartialDerivAt T d x₀ i) :
    ghPartialDeriv T x₀ i = d := by
  classical
  rw [ghPartialDeriv_def]
  split_ifs with hex
  · exact hex.choose_spec.unique h
  · exact (hex ⟨d, h⟩).elim

/-- If an `i`-th $gH$-partial derivative exists at `x₀`, then `ghPartialDeriv T x₀ i` attains it. -/
theorem hasGHPartialDerivAt_ghPartialDeriv {T : (ι → ℝ) → NonemptyInterval ℝ}
    {x₀ : ι → ℝ} {i : ι} (h : ∃ d, HasGHPartialDerivAt T d x₀ i) :
    HasGHPartialDerivAt T (ghPartialDeriv T x₀ i) x₀ i := by
  obtain ⟨d, hd⟩ := h; rwa [hd.ghPartialDeriv_eq]

/-- The $gH$-gradient `∇_{gH} T(x₀) : ι → NonemptyInterval ℝ`. -/
noncomputable def ghGrad (T : (ι → ℝ) → NonemptyInterval ℝ) (x₀ : ι → ℝ) :
    ι → NonemptyInterval ℝ := fun i ↦ ghPartialDeriv T x₀ i

/-- Definitional characterization of `ghGrad`. -/
theorem ghGrad_def (T : (ι → ℝ) → NonemptyInterval ℝ) (x₀ : ι → ℝ) :
    ghGrad T x₀ = fun i ↦ ghPartialDeriv T x₀ i := rfl

@[simp, grind =] theorem ghGrad_apply (T : (ι → ℝ) → NonemptyInterval ℝ) (x₀ : ι → ℝ) (i : ι) :
    ghGrad T x₀ i = ghPartialDeriv T x₀ i := rfl

/-- Each coordinate of `ghGrad` equals the existing $gH$-partial derivative. -/
theorem HasGHPartialDerivAt.ghGrad_apply_eq {T : (ι → ℝ) → NonemptyInterval ℝ}
    {d : NonemptyInterval ℝ} {x₀ : ι → ℝ} {i : ι} (h : HasGHPartialDerivAt T d x₀ i) :
    ghGrad T x₀ i = d := h.ghPartialDeriv_eq

end PartialDeriv

section FDeriv

variable {ι : Type*} [Fintype ι]

/-- Fr\'echet $gH$-differentiability of `T : (ι → ℝ) → NonemptyInterval ℝ` at `x₀` with
$gH$-gradient `G : ι → NonemptyInterval ℝ`. -/
def HasGHFDerivAt (T : (ι → ℝ) → NonemptyInterval ℝ) (G : ι → NonemptyInterval ℝ)
    (x₀ : ι → ℝ) : Prop :=
  Tendsto (fun h : ι → ℝ ↦ ‖h‖⁻¹ * (((T (x₀ + h)).ghSub (T x₀)).ghDist (piDotInterval h G)))
    (𝓝[≠] 0) (𝓝 0)

/-- Definitional characterization of `HasGHFDerivAt`. -/
theorem hasGHFDerivAt_def (T : (ι → ℝ) → NonemptyInterval ℝ) (G : ι → NonemptyInterval ℝ)
    (x₀ : ι → ℝ) : HasGHFDerivAt T G x₀ ↔
      Tendsto (fun h : ι → ℝ ↦ ‖h‖⁻¹ * (((T (x₀ + h)).ghSub (T x₀)).ghDist (piDotInterval h G)))
        (𝓝[≠] 0) (𝓝 0) := Iff.rfl

/-- Two-sided directional derivative formula for a Fr\'echet $gH$-differentiable map. -/
theorem HasGHFDerivAt.tendsto_dirDeriv {T : (ι → ℝ) → NonemptyInterval ℝ}
    {G : ι → NonemptyInterval ℝ} {x₀ : ι → ℝ} (hT : HasGHFDerivAt T G x₀) (d : ι → ℝ) :
    Tendsto (fun t : ℝ ↦ ((T (x₀ + t • d)).ghSub (T x₀)).smulReal t⁻¹)
      (𝓝[≠] 0) (𝓝 (piDotInterval d G)) := by
  by_cases hd : d = 0
  · subst hd
    simp only [smul_zero, add_zero, ghSub_self, zero_smulReal, piDotInterval_zero_left]
    exact tendsto_const_nhds
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hmap : Tendsto (fun t : ℝ ↦ t • d) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ d)).mono_left
          nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht ↦ smul_ne_zero ht hd⟩
  have hlim : Tendsto (fun t : ℝ ↦ ‖d‖ * (‖t • d‖⁻¹ *
      (((T (x₀ + t • d)).ghSub (T x₀)).ghDist (piDotInterval (t • d) G)))) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hT.comp hmap).const_mul ‖d‖
  rw [← tendsto_ghDist_iff_tendsto]
  refine hlim.congr' (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun t (ht : t ≠ 0) ↦ ?_))
  dsimp only
  have hpi : piDotInterval d G = (piDotInterval (t • d) G).smulReal t⁻¹ := by
    rw [piDotInterval_smulReal, smulReal_smulReal, inv_mul_cancel₀ ht, smulReal_one]
  rw [hpi, ghDist_smulReal, norm_smul, Real.norm_eq_abs, abs_inv]
  have hdn : ‖d‖ ≠ 0 := hd_pos.ne'
  have htn : |t| ≠ 0 := abs_ne_zero.2 ht
  field_simp

/-- Every coordinate $gH$-partial derivative of a Fr\'echet $gH$-differentiable map exists and
equals the corresponding coordinate of `G`. -/
theorem HasGHFDerivAt.hasGHPartialDerivAt {T : (ι → ℝ) → NonemptyInterval ℝ}
    {G : ι → NonemptyInterval ℝ} {x₀ : ι → ℝ} (hT : HasGHFDerivAt T G x₀) (i : ι) :
    HasGHPartialDerivAt T (G i) x₀ i := by
  classical
  rw [hasGHPartialDerivAt_iff_piSingle]
  have he := hT.tendsto_dirDeriv (Pi.single i (1 : ℝ))
  have hsmul : ∀ t : ℝ, t • Pi.single i (1 : ℝ) = Pi.single i t := fun t ↦ by
    ext j; by_cases hj : j = i <;> simp [hj]
  simpa only [hsmul, piDotInterval_single, smulReal_one] using he

/-- The Fr\'echet $gH$-derivative `G` agrees with `ghGrad T x₀`. -/
theorem HasGHFDerivAt.eq_ghGrad {T : (ι → ℝ) → NonemptyInterval ℝ}
    {G : ι → NonemptyInterval ℝ} {x₀ : ι → ℝ} (hT : HasGHFDerivAt T G x₀) :
    G = ghGrad T x₀ := by
  funext i; exact (hT.hasGHPartialDerivAt i).ghGrad_apply_eq.symm

/-- Uniqueness of the Fr\'echet $gH$-derivative. -/
theorem HasGHFDerivAt.unique {T : (ι → ℝ) → NonemptyInterval ℝ}
    {G₁ G₂ : ι → NonemptyInterval ℝ} {x₀ : ι → ℝ}
    (h₁ : HasGHFDerivAt T G₁ x₀) (h₂ : HasGHFDerivAt T G₂ x₀) : G₁ = G₂ :=
  h₁.eq_ghGrad.trans h₂.eq_ghGrad.symm

end FDeriv

section DirDeriv

section GeneralDirDeriv

variable {E : Type*} [AddCommMonoid E] [SMul ℝ E]

/-- One-sided $gH$-directional derivative predicate `HasGHDirDerivAt S T d x₀ v`:
`x₀ + t • v ∈ S` for small `t > 0` and `t⁻¹ ⊙ (T (x₀ + t • v) ⊖_{gH} T x₀) → d` as `t → 0⁺`. -/
def HasGHDirDerivAt (S : Set E) (T : E → NonemptyInterval ℝ)
    (d : NonemptyInterval ℝ) (x₀ v : E) : Prop :=
  (∃ δ₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ₀, x₀ + t • v ∈ S) ∧
    Tendsto (fun t : ℝ ↦ ((T (x₀ + t • v)).ghSub (T x₀)).smulReal t⁻¹) (𝓝[>] 0) (𝓝 d)

/-- Definitional characterization of `HasGHDirDerivAt`. -/
theorem hasGHDirDerivAt_def (S : Set E) (T : E → NonemptyInterval ℝ)
    (d : NonemptyInterval ℝ) (x₀ v : E) : HasGHDirDerivAt S T d x₀ v ↔
      (∃ δ₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ₀, x₀ + t • v ∈ S) ∧
        Tendsto (fun t : ℝ ↦ ((T (x₀ + t • v)).ghSub (T x₀)).smulReal t⁻¹) (𝓝[>] 0) (𝓝 d) :=
  Iff.rfl

/-- Uniqueness of the $gH$-directional derivative. -/
theorem HasGHDirDerivAt.unique {S : Set E} {T : E → NonemptyInterval ℝ}
    {d₁ d₂ : NonemptyInterval ℝ} {x₀ v : E}
    (h₁ : HasGHDirDerivAt S T d₁ x₀ v) (h₂ : HasGHDirDerivAt S T d₂ x₀ v) : d₁ = d₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

/-- Totalized $gH$-directional derivative of `T` within `S` at `x₀` in direction `v`
(defaulting to `0` when absent). -/
noncomputable def ghDirDeriv (S : Set E) (T : E → NonemptyInterval ℝ) (x₀ v : E) :
    NonemptyInterval ℝ := by
  classical
  exact if h : ∃ d, HasGHDirDerivAt S T d x₀ v then h.choose else 0

/-- Definitional characterization of `ghDirDeriv`. -/
theorem ghDirDeriv_def (S : Set E) (T : E → NonemptyInterval ℝ) (x₀ v : E) :
    ghDirDeriv S T x₀ v =
      @dite _ (∃ d, HasGHDirDerivAt S T d x₀ v) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by
  classical rfl

/-- If `T` has $gH$-directional derivative `d` at `x₀` in direction `v`, then
`ghDirDeriv S T x₀ v = d`. -/
theorem HasGHDirDerivAt.ghDirDeriv_eq {S : Set E} {T : E → NonemptyInterval ℝ}
    {d : NonemptyInterval ℝ} {x₀ v : E} (h : HasGHDirDerivAt S T d x₀ v) :
    ghDirDeriv S T x₀ v = d := by
  classical
  rw [ghDirDeriv_def]
  split_ifs with hex
  · exact hex.choose_spec.unique h
  · exact (hex ⟨d, h⟩).elim

/-- If a $gH$-directional derivative exists, then `ghDirDeriv S T x₀ v` witnesses it. -/
theorem hasGHDirDerivAt_ghDirDeriv {S : Set E} {T : E → NonemptyInterval ℝ} {x₀ v : E}
    (h : ∃ d, HasGHDirDerivAt S T d x₀ v) :
    HasGHDirDerivAt S T (ghDirDeriv S T x₀ v) x₀ v := by
  obtain ⟨d, hd⟩ := h; rwa [hd.ghDirDeriv_eq]

end GeneralDirDeriv

section ModuleDirDeriv

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Endpoint right-derivative formula for the $gH$-directional derivative along a feasible ray. -/
theorem hasGHDirDerivAt_of_hasDerivWithinAt {S : Set E} {T : E → NonemptyInterval ℝ}
    {x₀ v : E} {l' u' : ℝ}
    (hray : ∃ δ₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ₀, x₀ + t • v ∈ S)
    (hl : HasDerivWithinAt (fun t : ℝ ↦ (T (x₀ + t • v)).fst) l' (Set.Ioi 0) 0)
    (hu : HasDerivWithinAt (fun t : ℝ ↦ (T (x₀ + t • v)).snd) u' (Set.Ioi 0) 0) :
    HasGHDirDerivAt S T ⟨(min l' u', max l' u'), min_le_max⟩ x₀ v := by
  refine ⟨hray, ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hl hu
  simp only [slope_fun_def_field, sub_zero, div_eq_inv_mul] at hl hu
  rw [tendsto_iff_tendsto_endpoints]
  exact ⟨by simpa only [fst_smulReal_ghSub, zero_smul, add_zero] using hl.min hu,
    by simpa only [snd_smulReal_ghSub, zero_smul, add_zero] using hl.max hu⟩

/-- Positive homogeneity of `HasGHDirDerivAt` for strictly positive direction scalings. -/
theorem HasGHDirDerivAt.smul_dir_of_pos {S : Set E} {T : E → NonemptyInterval ℝ}
    {d : NonemptyInterval ℝ} {x₀ v : E} (h : HasGHDirDerivAt S T d x₀ v)
    {c : ℝ} (hc : 0 < c) : HasGHDirDerivAt S T (d.smulReal c) x₀ (c • v) := by
  obtain ⟨δ₀, hδ₀, hray⟩ := h.1
  refine ⟨⟨δ₀ / c, div_pos hδ₀ hc, fun t ht ↦ ?_⟩, ?_⟩
  · rw [smul_smul]; exact hray (t * c) ⟨mul_pos ht.1 hc, (lt_div_iff₀ hc).1 ht.2⟩
  have hmul : Tendsto (fun t : ℝ ↦ t * c) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul c)).mono_left
          nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ mul_pos ht hc⟩
  have hlim := Tendsto.smulReal (tendsto_const_nhds (x := c)) (h.2.comp hmul)
  refine hlim.congr' (eventually_nhdsWithin_iff.2 (Eventually.of_forall fun t (ht : 0 < t) ↦ ?_))
  dsimp only [Function.comp_def]
  rw [smulReal_smulReal, smul_smul, mul_inv_rev, mul_inv_cancel_left₀ hc.ne']

/-- Nonnegative homogeneity of `HasGHDirDerivAt` at `x₀ ∈ S`. -/
theorem HasGHDirDerivAt.smul_dir {S : Set E} {T : E → NonemptyInterval ℝ}
    {d : NonemptyInterval ℝ} {x₀ v : E} (hx₀ : x₀ ∈ S) (h : HasGHDirDerivAt S T d x₀ v)
    {c : ℝ} (hc : 0 ≤ c) : HasGHDirDerivAt S T (d.smulReal c) x₀ (c • v) := by
  rcases hc.eq_or_lt with rfl | hc0
  · refine ⟨⟨1, zero_lt_one, fun t _ ↦ ?_⟩, ?_⟩
    · simpa only [zero_smul, smul_zero, add_zero] using hx₀
    · simp only [zero_smul, smul_zero, add_zero, ghSub_self, zero_smulReal, smulReal_zero]
      exact tendsto_const_nhds
  · exact h.smul_dir_of_pos hc0

/-- Monotone difference-quotient lower bound for convex interval-valued maps:
`d ≼ t⁻¹ ⊙ (T (x₀ + t • v) ⊖_{gH} T x₀)` for every `t > 0` with `x₀ + t • v ∈ S`. -/
theorem HasGHDirDerivAt.domLe_smulReal_ghSub {S : Set E} {T : E → NonemptyInterval ℝ}
    (hT : IsIntervalConvexOn S T) {x₀ : E} (hx₀ : x₀ ∈ S) {d : NonemptyInterval ℝ} {v : E}
    (h : HasGHDirDerivAt S T d x₀ v) {t : ℝ} (ht : 0 < t) (hxt : x₀ + t • v ∈ S) :
    d.domLe (((T (x₀ + t • v)).ghSub (T x₀)).smulReal t⁻¹) := by
  refine domLe_of_tendsto h.2 tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  have hpt : (1 - s / t) • x₀ + (s / t) • (x₀ + t • v) = x₀ + s • v := by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
      div_mul_cancel₀ _ ht.ne']
  have h_quot : ∀ (φ : E → ℝ), ConvexOn ℝ S φ →
      s⁻¹ * (φ (x₀ + s • v) - φ x₀) ≤ t⁻¹ * (φ (x₀ + t • v) - φ x₀) := fun φ hφ ↦ by
    have hc := hφ.2 hx₀ hxt (sub_nonneg.2 ((div_le_one ht).2 hs.2.le))
      (div_nonneg hs.1.le ht.le) (sub_add_cancel 1 (s / t))
    rw [hpt] at hc
    simp only [smul_eq_mul] at hc
    have hmul : t * φ (x₀ + s • v) ≤ (t - s) * φ x₀ + s * φ (x₀ + t • v) := by
      calc t * φ (x₀ + s • v) ≤ t * ((1 - s / t) * φ x₀ + s / t * φ (x₀ + t • v)) :=
            mul_le_mul_of_nonneg_left hc ht.le
        _ = (t - s) * φ x₀ + s * φ (x₀ + t • v) := by field_simp
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_le_div_iff₀ hs.1 ht]
    linarith
  rw [domLe_iff, fst_smulReal_ghSub, fst_smulReal_ghSub, snd_smulReal_ghSub, snd_smulReal_ghSub]
  exact ⟨min_le_min (h_quot _ hT.fst) (h_quot _ hT.snd),
    max_le_max (h_quot _ hT.fst) (h_quot _ hT.snd)⟩

/-- Convex directional derivative along a feasible ray when endpoint right-derivatives exist. -/
theorem hasGHDirDerivAt_of_isIntervalConvexOn_of_hasDerivWithinAt {S : Set E}
    {T : E → NonemptyInterval ℝ} (hT : IsIntervalConvexOn S T) {x₀ : E} (hx₀ : x₀ ∈ S) {v : E}
    {l' u' : ℝ} (hray : ∃ δ₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ₀, x₀ + t • v ∈ S)
    (hl : HasDerivWithinAt (fun t : ℝ ↦ (T (x₀ + t • v)).fst) l' (Set.Ioi 0) 0)
    (hu : HasDerivWithinAt (fun t : ℝ ↦ (T (x₀ + t • v)).snd) u' (Set.Ioi 0) 0) :
    let d : NonemptyInterval ℝ := ⟨(min l' u', max l' u'), min_le_max⟩
    HasGHDirDerivAt S T d x₀ v ∧
      ∀ ⦃t : ℝ⦄, 0 < t → x₀ + t • v ∈ S →
        d.domLe (((T (x₀ + t • v)).ghSub (T x₀)).smulReal t⁻¹) := by
  have hd := hasGHDirDerivAt_of_hasDerivWithinAt hray hl hu
  exact ⟨hd, fun t ht hxt ↦ hd.domLe_smulReal_ghSub hT hx₀ ht hxt⟩

end ModuleDirDeriv

section FDerivToDir

variable {ι : Type*} [Fintype ι]

/-- A Fr\'echet $gH$-differentiable map has a $gH$-directional derivative equal to
`piDotInterval d G` along any feasible ray. -/
theorem HasGHFDerivAt.hasGHDirDerivAt {S : Set (ι → ℝ)} {T : (ι → ℝ) → NonemptyInterval ℝ}
    {G : ι → NonemptyInterval ℝ} {x₀ : ι → ℝ} (hT : HasGHFDerivAt T G x₀) (d : ι → ℝ)
    (hray : ∃ δ₀ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ₀, x₀ + t • d ∈ S) :
    HasGHDirDerivAt S T (piDotInterval d G) x₀ d :=
  ⟨hray, (hT.tendsto_dirDeriv d).mono_left (nhdsGT_le_nhdsNE 0)⟩

/-- At an interior point of `S`, a Fr\'echet $gH$-differentiable map has a $gH$-directional
derivative equal to `piDotInterval d G` in every direction `d`. -/
theorem HasGHFDerivAt.hasGHDirDerivAt_of_mem_interior {S : Set (ι → ℝ)}
    {T : (ι → ℝ) → NonemptyInterval ℝ} {G : ι → NonemptyInterval ℝ} {x₀ : ι → ℝ}
    (hT : HasGHFDerivAt T G x₀) (hx₀ : x₀ ∈ interior S) (d : ι → ℝ) :
    HasGHDirDerivAt S T (piDotInterval d G) x₀ d := by
  have hcont : Continuous (fun t : ℝ ↦ x₀ + t • d) := by fun_prop
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1
    ((hcont.tendsto' 0 x₀ (by simp)) (mem_interior_iff_mem_nhds.1 hx₀))
  refine hT.hasGHDirDerivAt d ⟨δ₀, hδ₀, fun t ht ↦ ?_⟩
  have hmem_ball : t ∈ Metric.ball (0 : ℝ) δ₀ := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2
  exact hball hmem_ball

end FDerivToDir

section InteriorConvexDirDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma convexOn_line {S : Set E} {φ : E → ℝ} (hφ : ConvexOn ℝ S φ) (x₀ v : E) :
    ConvexOn ℝ {t : ℝ | x₀ + t • v ∈ S} (fun t ↦ φ (x₀ + t • v)) := by
  have hpt : ∀ a b t₁ t₂ : ℝ, a + b = 1 →
      x₀ + (a * t₁ + b * t₂) • v = a • (x₀ + t₁ • v) + b • (x₀ + t₂ • v) := fun a b t₁ t₂ hab ↦ by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, add_smul,
      smul_smul, smul_smul]
  refine ⟨fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  · simpa [Set.mem_ofPred_eq, smul_eq_mul, hpt a b t₁ t₂ hab] using hφ.1 ht₁ ht₂ ha hb hab
  · simpa only [smul_eq_mul, hpt a b t₁ t₂ hab] using hφ.2 ht₁ ht₂ ha hb hab

/-- At any interior point `x₀ ∈ interior S` of a convex domain, an interval-convex map
`T : E → NonemptyInterval ℝ` admits a $gH$-directional derivative in every direction `v`, given by
`[min l' u', max l' u']` from the endpoint right-derivatives `l', u'`, satisfying positive
homogeneity and the difference-quotient lower bound. -/
theorem hasGHDirDerivAt_of_isIntervalConvexOn {S : Set E} {T : E → NonemptyInterval ℝ}
    (hT : IsIntervalConvexOn S T) {x₀ : E} (hx₀ : x₀ ∈ interior S) (v : E) :
    let l' := derivWithin (fun t : ℝ ↦ (T (x₀ + t • v)).fst) (Set.Ioi 0) 0
    let u' := derivWithin (fun t : ℝ ↦ (T (x₀ + t • v)).snd) (Set.Ioi 0) 0
    let d : NonemptyInterval ℝ := ⟨(min l' u', max l' u'), min_le_max⟩
    HasGHDirDerivAt S T d x₀ v ∧
      (∀ ⦃c : ℝ⦄, 0 ≤ c → HasGHDirDerivAt S T (d.smulReal c) x₀ (c • v)) ∧
      (∀ ⦃t : ℝ⦄, 0 < t → x₀ + t • v ∈ S →
        d.domLe (((T (x₀ + t • v)).ghSub (T x₀)).smulReal t⁻¹)) := by
  have hcont : Continuous (fun t : ℝ ↦ x₀ + t • v) := by fun_prop
  have hmem : (fun t : ℝ ↦ x₀ + t • v) ⁻¹' interior S ∈ 𝓝 (0 : ℝ) :=
    (hcont.tendsto' 0 x₀ (by simp)) (isOpen_interior.mem_nhds hx₀)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have h0int : (0 : ℝ) ∈ interior {t : ℝ | x₀ + t • v ∈ S} :=
    mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hmem (Set.preimage_mono interior_subset))
  have hray : ∃ δ > 0, ∀ t ∈ Set.Ioo (0 : ℝ) δ, x₀ + t • v ∈ S := by
    refine ⟨δ₀, hδ₀, fun t ht ↦ ?_⟩
    have hmem_ball : t ∈ Metric.ball (0 : ℝ) δ₀ := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2
    exact interior_subset (hball hmem_ball)
  have hl := (convexOn_line hT.fst x₀ v).hasDerivWithinAt_rightDeriv_of_mem_interior h0int
  have hu := (convexOn_line hT.snd x₀ v).hasDerivWithinAt_rightDeriv_of_mem_interior h0int
  have hd := hasGHDirDerivAt_of_hasDerivWithinAt hray hl hu
  exact ⟨hd, fun c hc ↦ hd.smul_dir (interior_subset hx₀) hc,
    fun t ht hxt ↦ hd.domLe_smulReal_ghSub hT (interior_subset hx₀) ht hxt⟩

end InteriorConvexDirDeriv

end DirDeriv

end Differentiation

/-! ### 3. $gH$-subdifferential -/

section Subdifferential

variable {ι : Type*} [Fintype ι]

/-- The $gH$-subdifferential `∂_{gH} T(x₀) ⊆ ι → NonemptyInterval ℝ`: all interval vectors `G`
such that `(x - x₀)ᵀ ⊙ G ≼ T x ⊖_{gH} T x₀` for all `x ∈ S`. -/
def ghSubdiff (S : Set (ι → ℝ)) (T : (ι → ℝ) → NonemptyInterval ℝ) (x₀ : ι → ℝ) :
    Set (ι → NonemptyInterval ℝ) :=
  {G | ∀ x ∈ S, (piDotInterval (x - x₀) G).domLe ((T x).ghSub (T x₀))}

/-- Definitional characterization of `ghSubdiff`. -/
theorem ghSubdiff_def (S : Set (ι → ℝ)) (T : (ι → ℝ) → NonemptyInterval ℝ) (x₀ : ι → ℝ) :
    ghSubdiff S T x₀ = {G | ∀ x ∈ S, (piDotInterval (x - x₀) G).domLe ((T x).ghSub (T x₀))} := rfl

@[simp, grind =] theorem mem_ghSubdiff_iff (S : Set (ι → ℝ)) (T : (ι → ℝ) → NonemptyInterval ℝ)
    (x₀ : ι → ℝ) (G : ι → NonemptyInterval ℝ) :
    G ∈ ghSubdiff S T x₀ ↔ ∀ x ∈ S, (piDotInterval (x - x₀) G).domLe ((T x).ghSub (T x₀)) :=
  Iff.rfl

/-- Extended $gH$-subdifferential for `T : (ι → ℝ) → WithTop (NonemptyInterval ℝ)`. -/
def extGhSubdiff (S : Set (ι → ℝ)) (T : (ι → ℝ) → WithTop (NonemptyInterval ℝ)) (x₀ : ι → ℝ) :
    Set (ι → NonemptyInterval ℝ) :=
  {G | ∀ x ∈ S, extDomLe (toExt (piDotInterval (x - x₀) G))
    (extGhSub (toExtOfWithTop (T x)) (toExtOfWithTop (T x₀)))}

/-- Definitional characterization of `extGhSubdiff`. -/
theorem extGhSubdiff_def (S : Set (ι → ℝ)) (T : (ι → ℝ) → WithTop (NonemptyInterval ℝ))
    (x₀ : ι → ℝ) : extGhSubdiff S T x₀ =
      {G | ∀ x ∈ S, extDomLe (toExt (piDotInterval (x - x₀) G))
        (extGhSub (toExtOfWithTop (T x)) (toExtOfWithTop (T x₀)))} := rfl

@[simp, grind =] theorem mem_extGhSubdiff_iff (S : Set (ι → ℝ))
    (T : (ι → ℝ) → WithTop (NonemptyInterval ℝ)) (x₀ : ι → ℝ) (G : ι → NonemptyInterval ℝ) :
    G ∈ extGhSubdiff S T x₀ ↔ ∀ x ∈ S, extDomLe (toExt (piDotInterval (x - x₀) G))
      (extGhSub (toExtOfWithTop (T x)) (toExtOfWithTop (T x₀))) := Iff.rfl

/-- `extGhSubdiff` coincides with `ghSubdiff` on `NonemptyInterval ℝ`-valued maps coerced into
`WithTop (NonemptyInterval ℝ)`. -/
theorem extGhSubdiff_coe (S : Set (ι → ℝ)) (T : (ι → ℝ) → NonemptyInterval ℝ) (x₀ : ι → ℝ) :
    extGhSubdiff S (fun x ↦ (T x : WithTop (NonemptyInterval ℝ))) x₀ = ghSubdiff S T x₀ := by
  ext G; simp [mem_extGhSubdiff_iff, mem_ghSubdiff_iff]

/-- The extended $gH$-subdifferential is empty wherever `T x₀ = ⊤` on `S`. -/
theorem extGhSubdiff_eq_empty_of_eq_top {S : Set (ι → ℝ)}
    {T : (ι → ℝ) → WithTop (NonemptyInterval ℝ)} {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ S) (htop : T x₀ = ⊤) : extGhSubdiff S T x₀ = ∅ := by
  ext G; simp only [mem_extGhSubdiff_iff, Set.mem_empty_iff_false, iff_false]
  intro h; have h0 := h x₀ hx₀
  rw [htop, toExtOfWithTop_top, extGhSub_top, sub_self, piDotInterval_zero_left, toExt_zero,
    ← toExt_zero, extDomLe_bot_iff] at h0
  exact toExt_ne_bot 0 h0

/-- At a finite point `x₀ ∈ effectiveDom S T`, `extGhSubdiff S T x₀` agrees with the
`ghSubdiff` of the untopped map on `effectiveDom S T`. -/
theorem mem_extGhSubdiff_iff_mem_ghSubdiff_effectiveDom {S : Set (ι → ℝ)}
    {T : (ι → ℝ) → WithTop (NonemptyInterval ℝ)} {x₀ : ι → ℝ} (hx₀ : x₀ ∈ effectiveDom S T)
    (G : ι → NonemptyInterval ℝ) :
    G ∈ extGhSubdiff S T x₀ ↔
      G ∈ ghSubdiff (effectiveDom S T) (fun x ↦ WithTop.untopD 0 (T x)) x₀ := by
  lift T x₀ to NonemptyInterval ℝ using hx₀.2 with Y₀ hY₀
  rw [mem_extGhSubdiff_iff, mem_ghSubdiff_iff]
  constructor
  · intro h x hx
    lift T x to NonemptyInterval ℝ using hx.2 with Y hY
    have hle := h x hx.1
    rw [← hY, ← hY₀] at hle
    simpa only [← hY, ← hY₀, WithTop.untopD_coe, toExtOfWithTop_coe, extGhSub_coe_coe,
      extDomLe_coe_coe] using hle
  · intro h x hx
    rcases eq_or_ne (T x) ⊤ with htop | hne
    · rw [htop, ← hY₀, toExtOfWithTop_top, toExtOfWithTop_coe, top_extGhSub_coe]
      exact extDomLe_top _
    · have hle := h x ⟨hx, hne⟩
      lift T x to NonemptyInterval ℝ using hne with Y hY
      simp only [← hY₀, WithTop.untopD_coe] at hle
      simpa only [← hY, ← hY₀, toExtOfWithTop_coe, extGhSub_coe_coe, extDomLe_coe_coe] using hle

/-- The $gH$-subdifferential `ghSubdiff S T x₀` is a closed subset of `ι → NonemptyInterval ℝ`. -/
theorem isClosed_ghSubdiff (S : Set (ι → ℝ)) (T : (ι → ℝ) → NonemptyInterval ℝ) (x₀ : ι → ℝ) :
    IsClosed (ghSubdiff S T x₀) := by
  have heq : ghSubdiff S T x₀ = ⋂ x ∈ S,
      {G : ι → NonemptyInterval ℝ | (piDotInterval (x - x₀) G).domLe ((T x).ghSub (T x₀))} := by
    ext G; simp [mem_ghSubdiff_iff]
  rw [heq]
  refine isClosed_biInter fun x _ ↦ (isClosed_domLe_right ((T x).ghSub (T x₀))).preimage
    (continuous_piDotInterval.comp (continuous_const.prodMk continuous_id))

/-- The $gH$-subdifferential `ghSubdiff S T x₀` is interval-convex in `ι → NonemptyInterval ℝ`. -/
theorem isPiIntervalConvex_ghSubdiff (S : Set (ι → ℝ)) (T : (ι → ℝ) → NonemptyInterval ℝ)
    (x₀ : ι → ℝ) : IsPiIntervalConvex (ghSubdiff S T x₀) := by
  rw [isPiIntervalConvex_iff]
  intro G₁ G₂ hG₁ hG₂ t ht0 ht1
  rw [mem_ghSubdiff_iff] at hG₁ hG₂ ⊢
  intro x hx
  rw [piDotInterval_add_right, piDotInterval_piSmulReal, piDotInterval_piSmulReal]
  have hsum : ((T x).ghSub (T x₀)).smulReal (1 - t) + ((T x).ghSub (T x₀)).smulReal t =
      (T x).ghSub (T x₀) := by
    rw [← add_smulReal_of_mul_nonneg (mul_nonneg (sub_nonneg.2 ht1) ht0),
      sub_add_cancel, smulReal_one]
  rw [← hsum]
  exact add_domLe_add (smulReal_domLe_of_nonneg (sub_nonneg.2 ht1) (hG₁ x hx))
    (smulReal_domLe_of_nonneg ht0 (hG₂ x hx))

/-- Positive scaling of the $gH$-subdifferential:
`∂_{gH} (α ⊙ T)(x₀) = α ⊙ ∂_{gH} T(x₀)` for `α > 0`. -/
theorem ghSubdiff_smulReal_of_pos (S : Set (ι → ℝ)) (T : (ι → ℝ) → NonemptyInterval ℝ)
    (x₀ : ι → ℝ) {α : ℝ} (hα : 0 < α) :
    ghSubdiff S (fun x ↦ (T x).smulReal α) x₀ = piSmulReal α '' ghSubdiff S T x₀ := by
  ext H; constructor
  · intro hH
    refine ⟨piSmulReal α⁻¹ H, ?_, ?_⟩
    · rw [mem_ghSubdiff_iff] at hH ⊢
      intro x hx
      have hle := hH x hx
      rw [← smulReal_ghSub] at hle
      have hsc := smulReal_domLe_of_nonneg (inv_pos.2 hα).le hle
      rwa [← piDotInterval_piSmulReal, smulReal_smulReal, inv_mul_cancel₀ hα.ne',
        smulReal_one] at hsc
    · funext i
      rw [piSmulReal_apply, piSmulReal_apply, smulReal_smulReal, mul_inv_cancel₀ hα.ne',
        smulReal_one]
  · rintro ⟨G, hG, rfl⟩
    rw [mem_ghSubdiff_iff] at hG ⊢
    intro x hx
    rw [piDotInterval_piSmulReal, ← smulReal_ghSub]
    exact smulReal_domLe_of_nonneg hα.le (hG x hx)

/-- Directional domination by the $gH$-directional derivative:
if `G ∈ ∂_{gH} T(x₀)` and `HasGHDirDerivAt S T D x₀ d`, then `dᵀ ⊙ G ≼ D`. -/
theorem piDotInterval_domLe_of_mem_ghSubdiff {S : Set (ι → ℝ)}
    {T : (ι → ℝ) → NonemptyInterval ℝ} {x₀ d : ι → ℝ} {D : NonemptyInterval ℝ}
    {G : ι → NonemptyInterval ℝ} (hG : G ∈ ghSubdiff S T x₀)
    (hD : HasGHDirDerivAt S T D x₀ d) : (piDotInterval d G).domLe D := by
  obtain ⟨δ₀, hδ₀, hray⟩ := hD.1
  refine domLe_of_tendsto tendsto_const_nhds hD.2 ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
  have hx := hG (x₀ + t • d) (hray t ht)
  rw [add_sub_cancel_left, piDotInterval_smulReal] at hx
  have hsc := smulReal_domLe_of_nonneg (inv_pos.2 ht.1).le hx
  rwa [smulReal_smulReal, inv_mul_cancel₀ ht.1.ne', smulReal_one] at hsc

/-- Interior specialization of directional domination for interval-convex maps. -/
theorem piDotInterval_domLe_of_mem_ghSubdiff_of_mem_interior {S : Set (ι → ℝ)}
    {T : (ι → ℝ) → NonemptyInterval ℝ} (hT : IsIntervalConvexOn S T) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ interior S) {G : ι → NonemptyInterval ℝ} (hG : G ∈ ghSubdiff S T x₀)
    (d : ι → ℝ) : (piDotInterval d G).domLe (ghDirDeriv S T x₀ d) := by
  obtain ⟨hD, _, _⟩ := hasGHDirDerivAt_of_isIntervalConvexOn hT hx₀ d
  rw [hD.ghDirDeriv_eq]
  exact piDotInterval_domLe_of_mem_ghSubdiff hG hD

/-- Singleton $gH$-subdifferential theorem: if `T` is interval-convex on `S`, `x₀ ∈ interior S`,
and `T` is Fr\'echet $gH$-differentiable at `x₀` with gradient `G`, then `∂_{gH} T(x₀) = {G}`. -/
theorem ghSubdiff_eq_singleton_of_hasGHFDerivAt {S : Set (ι → ℝ)}
    {T : (ι → ℝ) → NonemptyInterval ℝ} (hT : IsIntervalConvexOn S T) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ interior S) {G : ι → NonemptyInterval ℝ} (hF : HasGHFDerivAt T G x₀) :
    ghSubdiff S T x₀ = {G} := by
  classical
  ext H; rw [Set.mem_singleton_iff]
  constructor
  · intro hH; funext i
    have h1 := piDotInterval_domLe_of_mem_ghSubdiff hH
      (hF.hasGHDirDerivAt_of_mem_interior hx₀ (Pi.single i (1 : ℝ)))
    have h2 := piDotInterval_domLe_of_mem_ghSubdiff hH
      (hF.hasGHDirDerivAt_of_mem_interior hx₀ (-Pi.single i (1 : ℝ)))
    simp only [piDotInterval_single, smulReal_one] at h1
    simp_rw [piDotInterval_neg_left, piDotInterval_single, smulReal_one, neg_domLe_neg_iff] at h2
    exact domLe_antisymm h1 h2
  · rintro rfl x hx
    have hdir := hF.hasGHDirDerivAt_of_mem_interior hx₀ (x - x₀)
    have hdom := hdir.domLe_smulReal_ghSub hT (interior_subset hx₀) zero_lt_one
      (by simpa only [one_smul, add_sub_cancel] using hx)
    simpa only [one_smul, add_sub_cancel, inv_one, smulReal_one] using hdom

end Subdifferential

/-! ### 4. Optimality conditions and pointwise maximum directional derivative -/

section Optimality

section Predicates

variable {E : Type*}

/-- Global interval dominance minimality (`x₀ ∈ S` and `T x₀ ≼ T x` for all `x ∈ S`). -/
def IsIntervalWeakEfficient (S : Set E) (T : E → NonemptyInterval ℝ) (x₀ : E) : Prop :=
  x₀ ∈ S ∧ ∀ x ∈ S, (T x₀).domLe (T x)

/-- Definitional characterization of `IsIntervalWeakEfficient`. -/
theorem isIntervalWeakEfficient_def (S : Set E) (T : E → NonemptyInterval ℝ) (x₀ : E) :
    IsIntervalWeakEfficient S T x₀ ↔ x₀ ∈ S ∧ ∀ x ∈ S, (T x₀).domLe (T x) := Iff.rfl

/-- Efficient (nondominated) point (`x₀ ∈ S` and no `x ∈ S` satisfies `T x ≺ T x₀`). -/
def IsIntervalEfficient (S : Set E) (T : E → NonemptyInterval ℝ) (x₀ : E) : Prop :=
  x₀ ∈ S ∧ ∀ x ∈ S, ¬(T x).domLt (T x₀)

/-- Definitional characterization of `IsIntervalEfficient`. -/
theorem isIntervalEfficient_def (S : Set E) (T : E → NonemptyInterval ℝ) (x₀ : E) :
    IsIntervalEfficient S T x₀ ↔ x₀ ∈ S ∧ ∀ x ∈ S, ¬(T x).domLt (T x₀) := Iff.rfl

/-- Weakly efficient point under strong strict dominance (`x₀ ∈ S` and no `x ∈ S` satisfies
`T x ≺_s T x₀`). -/
def IsIntervalParetoWeakEfficient (S : Set E) (T : E → NonemptyInterval ℝ) (x₀ : E) : Prop :=
  x₀ ∈ S ∧ ∀ x ∈ S, ¬(T x).strongDomLt (T x₀)

/-- Definitional characterization of `IsIntervalParetoWeakEfficient`. -/
theorem isIntervalParetoWeakEfficient_def (S : Set E) (T : E → NonemptyInterval ℝ) (x₀ : E) :
    IsIntervalParetoWeakEfficient S T x₀ ↔ x₀ ∈ S ∧ ∀ x ∈ S, ¬(T x).strongDomLt (T x₀) :=
  Iff.rfl

/-- Global dominance minimality implies interval efficiency. -/
theorem isIntervalEfficient_of_isIntervalWeakEfficient {S : Set E}
    {T : E → NonemptyInterval ℝ} {x₀ : E} (h : IsIntervalWeakEfficient S T x₀) :
    IsIntervalEfficient S T x₀ :=
  ⟨h.1, fun x hx hlt ↦ hlt.2 (domLe_antisymm hlt.1 (h.2 x hx))⟩

/-- Interval efficiency implies Pareto weak efficiency. -/
theorem isIntervalParetoWeakEfficient_of_isIntervalEfficient {S : Set E}
    {T : E → NonemptyInterval ℝ} {x₀ : E} (h : IsIntervalEfficient S T x₀) :
    IsIntervalParetoWeakEfficient S T x₀ :=
  ⟨h.1, fun x hx hslt ↦ h.2 x hx (domLt_of_strongDomLt hslt)⟩

end Predicates

section Fermat

section GeneralFermat

/-- Necessary directional derivative condition for Pareto weak efficiency:
if `x₀` is Pareto weakly efficient and `HasGHDirDerivAt S T D x₀ d`, then `0 ≤ D.snd`. -/
theorem snd_nonneg_of_isIntervalParetoWeakEfficient_of_hasGHDirDerivAt {E : Type*}
    [AddCommMonoid E] [SMul ℝ E] {S : Set E} {T : E → NonemptyInterval ℝ}
    {x₀ d : E} {D : NonemptyInterval ℝ}
    (hopt : IsIntervalParetoWeakEfficient S T x₀) (hD : HasGHDirDerivAt S T D x₀ d) :
    0 ≤ D.snd := by
  by_contra hneg
  push Not at hneg
  obtain ⟨δ₀, hδ₀, hray⟩ := hD.1
  have ht_lt : ∀ᶠ t : ℝ in 𝓝[>] 0, (((T (x₀ + t • d)).ghSub (T x₀)).smulReal t⁻¹).snd < 0 :=
    (tendsto_iff_tendsto_endpoints.1 hD.2).2.eventually (Iio_mem_nhds hneg)
  obtain ⟨t, ht_neg, ht_ray⟩ := (ht_lt.and (Ioo_mem_nhdsGT hδ₀)).exists
  rw [snd_smulReal_ghSub, max_lt_iff] at ht_neg
  have hinv := inv_pos.2 ht_ray.1
  exact hopt.2 (x₀ + t • d) (hray t ht_ray) ((strongDomLt_iff _ _).2
    ⟨sub_neg.1 (neg_of_mul_neg_right ht_neg.1 hinv.le),
      sub_neg.1 (neg_of_mul_neg_right ht_neg.2 hinv.le)⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional Fermat characterization for convex Pareto weakly efficient interior points:
`x₀` is Pareto weakly efficient iff no directional derivative satisfies `D ≺_s 0`. -/
theorem isIntervalParetoWeakEfficient_iff_forall_dirDeriv_not_strongDomLt {S : Set E}
    {T : E → NonemptyInterval ℝ} (hT : IsIntervalConvexOn S T) {x₀ : E}
    (hx₀ : x₀ ∈ interior S) :
    IsIntervalParetoWeakEfficient S T x₀ ↔
      ∀ d : E, ∀ D : NonemptyInterval ℝ, HasGHDirDerivAt S T D x₀ d → ¬D.strongDomLt 0 := by
  constructor
  · intro hopt d D hD hslt
    exact hslt.2.not_ge (snd_nonneg_of_isIntervalParetoWeakEfficient_of_hasGHDirDerivAt hopt hD)
  · intro hall
    refine ⟨interior_subset hx₀, fun x hx hslt ↦ ?_⟩
    obtain ⟨hD, _, hdom⟩ := hasGHDirDerivAt_of_isIntervalConvexOn hT hx₀ (x - x₀)
    have hle := hdom zero_lt_one (by simpa only [one_smul, add_sub_cancel] using hx)
    simp only [one_smul, add_sub_cancel, inv_one, smulReal_one] at hle
    have hlt : (((T x).ghSub (T x₀)).snd) < 0 := by
      rw [snd_ghSub, max_lt_iff]; exact ⟨sub_neg.2 hslt.1, sub_neg.2 hslt.2⟩
    have hDsnd : (⟨(min _ _, max _ _), min_le_max⟩ : NonemptyInterval ℝ).snd < 0 :=
      lt_of_le_of_lt ((domLe_iff _ _).1 hle).2 hlt
    exact hall (x - x₀) _ hD ⟨(NonemptyInterval.fst_le_snd _).trans_lt hDsnd, hDsnd⟩

/-- Endpoint form of the directional Fermat characterization for convex Pareto weakly efficient
interior points: `x₀` is Pareto weakly efficient iff `0 ≤ (ghDirDeriv S T x₀ d).snd` for all `d`.
-/
theorem isIntervalParetoWeakEfficient_iff_forall_snd_ghDirDeriv_nonneg {S : Set E}
    {T : E → NonemptyInterval ℝ} (hT : IsIntervalConvexOn S T) {x₀ : E}
    (hx₀ : x₀ ∈ interior S) :
    IsIntervalParetoWeakEfficient S T x₀ ↔ ∀ d : E, 0 ≤ (ghDirDeriv S T x₀ d).snd := by
  rw [isIntervalParetoWeakEfficient_iff_forall_dirDeriv_not_strongDomLt hT hx₀]
  constructor
  · intro h d
    obtain ⟨hD, _, _⟩ := hasGHDirDerivAt_of_isIntervalConvexOn hT hx₀ d
    rw [hD.ghDirDeriv_eq]
    by_contra hneg; push Not at hneg
    exact h d _ hD ⟨(NonemptyInterval.fst_le_snd _).trans_lt hneg, hneg⟩
  · intro h d D hD hslt
    have hsnd := h d
    rw [hD.ghDirDeriv_eq] at hsnd
    exact hslt.2.not_ge hsnd

end GeneralFermat

section FintypeFermat

variable {ι : Type*} [Fintype ι]

/-- Fermat optimality condition for `IsIntervalWeakEfficient`:
at `x₀ ∈ S`, `T x₀ ≼ T x` for all `x ∈ S` iff `0 ∈ ∂_{gH} T(x₀)`. -/
theorem isIntervalWeakEfficient_iff_zero_mem_ghSubdiff {S : Set (ι → ℝ)}
    {T : (ι → ℝ) → NonemptyInterval ℝ} {x₀ : ι → ℝ} (hx₀ : x₀ ∈ S) :
    IsIntervalWeakEfficient S T x₀ ↔ (0 : ι → NonemptyInterval ℝ) ∈ ghSubdiff S T x₀ := by
  simp only [isIntervalWeakEfficient_def, hx₀, true_and, mem_ghSubdiff_iff,
    piDotInterval_zero_right, zero_domLe_ghSub_iff]

/-- Unconditional Fermat equivalence pairing `x₀ ∈ S` with `0 ∈ ∂_{gH} T(x₀)`. -/
theorem isIntervalWeakEfficient_iff_mem_and_zero_mem_ghSubdiff {S : Set (ι → ℝ)}
    {T : (ι → ℝ) → NonemptyInterval ℝ} {x₀ : ι → ℝ} :
    IsIntervalWeakEfficient S T x₀ ↔
      x₀ ∈ S ∧ (0 : ι → NonemptyInterval ℝ) ∈ ghSubdiff S T x₀ := by
  simp only [isIntervalWeakEfficient_def, mem_ghSubdiff_iff, piDotInterval_zero_right,
    zero_domLe_ghSub_iff]

/-- Necessary $gH$-gradient condition for Pareto weak efficiency at a Fr\'echet
$gH$-differentiable interior point: `0 ∈ ghGrad T x₀ i` for every `i`. -/
theorem zero_mem_ghGrad_of_isIntervalParetoWeakEfficient {S : Set (ι → ℝ)}
    {T : (ι → ℝ) → NonemptyInterval ℝ} {G : ι → NonemptyInterval ℝ} {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ interior S) (hF : HasGHFDerivAt T G x₀)
    (hopt : IsIntervalParetoWeakEfficient S T x₀) (i : ι) : (0 : ℝ) ∈ ghGrad T x₀ i := by
  classical
  rw [← hF.eq_ghGrad]
  have h1 := snd_nonneg_of_isIntervalParetoWeakEfficient_of_hasGHDirDerivAt hopt
    (hF.hasGHDirDerivAt_of_mem_interior hx₀ (Pi.single i (1 : ℝ)))
  have h2 := snd_nonneg_of_isIntervalParetoWeakEfficient_of_hasGHDirDerivAt hopt
    (hF.hasGHDirDerivAt_of_mem_interior hx₀ (-Pi.single i (1 : ℝ)))
  rw [piDotInterval_single, smulReal_one] at h1
  rw [piDotInterval_neg_left, piDotInterval_single, smulReal_one, snd_neg] at h2
  exact ⟨neg_nonneg.1 h2, h1⟩

/-- Sufficient $gH$-gradient condition for Pareto weak efficiency of a convex Fr\'echet
$gH$-differentiable map at an interior point: if `0 ∈ ghGrad T x₀ i` for all `i`, then `x₀` is
Pareto weakly efficient. -/
theorem isIntervalParetoWeakEfficient_of_zero_mem_ghGrad {S : Set (ι → ℝ)}
    {T : (ι → ℝ) → NonemptyInterval ℝ} (hT : IsIntervalConvexOn S T)
    {G : ι → NonemptyInterval ℝ} {x₀ : ι → ℝ} (hx₀ : x₀ ∈ interior S)
    (hF : HasGHFDerivAt T G x₀) (h0 : ∀ i : ι, (0 : ℝ) ∈ ghGrad T x₀ i) :
    IsIntervalParetoWeakEfficient S T x₀ := by
  rw [← hF.eq_ghGrad] at h0
  rw [isIntervalParetoWeakEfficient_iff_forall_dirDeriv_not_strongDomLt hT hx₀]
  intro d D hD hslt
  have heq := hD.unique (hF.hasGHDirDerivAt_of_mem_interior hx₀ d)
  rw [heq, strongDomLt_iff, snd_piDotInterval] at hslt
  have hnonneg : 0 ≤ ∑ i : ι, max (d i * (G i).fst) (d i * (G i).snd) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rcases le_total 0 (d i) with hdi | hdi
    · exact le_max_of_le_right (mul_nonneg hdi (h0 i).2)
    · exact le_max_of_le_left (mul_nonneg_of_nonpos_of_nonpos hdi (h0 i).1)
  exact hslt.2.not_ge hnonneg

end FintypeFermat

end Fermat

section PointwiseMaxDirDeriv

private lemma continuousWithinAt_finset_sup' {α κ : Type*} [TopologicalSpace α]
    {s : Finset κ} (hs : s.Nonempty) {f : κ → α → ℝ} {U : Set α} {x₀ : α}
    (hf : ∀ j ∈ s, ContinuousWithinAt (f j) U x₀) :
    ContinuousWithinAt (fun x ↦ s.sup' hs (fun j ↦ f j x)) U x₀ := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have h1 := hf a (Finset.mem_insert_self a t)
      have h2 := ih ht fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simpa only [Finset.sup'_insert ht] using h1.sup h2

private lemma continuousOn_finset_sup' {α κ : Type*} [TopologicalSpace α]
    {s : Finset κ} (hs : s.Nonempty) {f : κ → α → ℝ} {U : Set α}
    (hf : ∀ j ∈ s, ContinuousOn (f j) U) :
    ContinuousOn (fun x ↦ s.sup' hs (fun j ↦ f j x)) U := fun x hx ↦
  continuousWithinAt_finset_sup' hs fun j hj ↦ hf j hj x hx

private lemma tendsto_finset_sup' {α κ : Type*} {l : Filter α}
    {s : Finset κ} (hs : s.Nonempty) {f : κ → α → ℝ} {d : κ → ℝ}
    (hf : ∀ j ∈ s, Tendsto (f j) l (𝓝 (d j))) :
    Tendsto (fun x ↦ s.sup' hs (fun j ↦ f j x)) l (𝓝 (s.sup' hs d)) := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have h1 := hf a (Finset.mem_insert_self a t)
      have h2 := ih ht fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simpa only [Finset.sup'_insert ht] using h1.max h2

/-- Active index set `{j ∈ s | F j x₀ = finsetMaxDom s hs (fun k ↦ F k x₀)}` at `x₀`. -/
noncomputable def finsetMaxActive {α κ : Type*} (s : Finset κ) (hs : s.Nonempty)
    (F : κ → α → NonemptyInterval ℝ) (x₀ : α) : Finset κ :=
  s.filter (fun j ↦ F j x₀ = finsetMaxDom s hs (fun k ↦ F k x₀))

/-- Definitional characterization of `finsetMaxActive`. -/
theorem finsetMaxActive_def {α κ : Type*} (s : Finset κ) (hs : s.Nonempty)
    (F : κ → α → NonemptyInterval ℝ) (x₀ : α) : finsetMaxActive s hs F x₀ =
      s.filter (fun j ↦ F j x₀ = finsetMaxDom s hs (fun k ↦ F k x₀)) := rfl

@[simp, grind =] theorem mem_finsetMaxActive_iff {α κ : Type*} {s : Finset κ} {hs : s.Nonempty}
    {F : κ → α → NonemptyInterval ℝ} {x₀ : α} {j : κ} :
    j ∈ finsetMaxActive s hs F x₀ ↔
      j ∈ s ∧ F j x₀ = finsetMaxDom s hs (fun k ↦ F k x₀) := by
  rw [finsetMaxActive_def, Finset.mem_filter]

/-- The active index set `finsetMaxActive` is a subset of `s`. -/
theorem finsetMaxActive_subset {α κ : Type*} (s : Finset κ) (hs : s.Nonempty)
    (F : κ → α → NonemptyInterval ℝ) (x₀ : α) : finsetMaxActive s hs F x₀ ⊆ s := by
  rw [finsetMaxActive_def]; exact Finset.filter_subset _ _

/-- Under pairwise comparability at `x₀`, the active index set `finsetMaxActive` is nonempty. -/
theorem finsetMaxActive_nonempty {α κ : Type*} (s : Finset κ) (hs : s.Nonempty)
    (F : κ → α → NonemptyInterval ℝ) (x₀ : α)
    (hcomp : ∀ j ∈ s, ∀ k ∈ s, Comparable (F j x₀) (F k x₀)) :
    (finsetMaxActive s hs F x₀).Nonempty := by
  obtain ⟨j, hj, hjeq⟩ := finsetMaxDom_mem_image s hs (fun k ↦ F k x₀) hcomp
  exact ⟨j, mem_finsetMaxActive_iff.2 ⟨hj, hjeq⟩⟩

/-- Pointwise dominance maximum of interval-convex maps is interval-convex. -/
theorem isIntervalConvexOn_finsetMaxDom {E κ : Type*} [AddCommMonoid E] [SMul ℝ E]
    {s : Finset κ} (hs : s.Nonempty) {U : Set E} {F : κ → E → NonemptyInterval ℝ}
    (hF : ∀ j ∈ s, IsIntervalConvexOn U (F j)) :
    IsIntervalConvexOn U (fun x ↦ finsetMaxDom s hs (fun j ↦ F j x)) := by
  obtain ⟨j₀, hj₀⟩ := id hs
  refine ⟨(hF j₀ hj₀).convex, fun x hx y hy a b ha hb hab ↦ (domLe_iff _ _).2 ⟨?_, ?_⟩⟩
  · rw [fst_finsetMaxDom, fst_add, fst_smulReal_of_nonneg ha, fst_smulReal_of_nonneg hb,
      fst_finsetMaxDom, fst_finsetMaxDom]
    refine Finset.sup'_le hs _ fun j hj ↦ ?_
    have hj_conv := (hF j hj).fst.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hj_conv
    exact hj_conv.trans (add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ (F k x).fst) hj) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ (F k y).fst) hj) hb))
  · rw [snd_finsetMaxDom, snd_add, snd_smulReal_of_nonneg ha, snd_smulReal_of_nonneg hb,
      snd_finsetMaxDom, snd_finsetMaxDom]
    refine Finset.sup'_le hs _ fun j hj ↦ ?_
    have hj_conv := (hF j hj).snd.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hj_conv
    exact hj_conv.trans (add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ (F k x).snd) hj) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ (F k y).snd) hj) hb))

/-- Pointwise dominance maximum preserves $gH$-continuity within `U` at `x₀`. -/
theorem continuousWithinAt_finsetMaxDom {α κ : Type*} [TopologicalSpace α]
    {s : Finset κ} (hs : s.Nonempty) {F : κ → α → NonemptyInterval ℝ} {U : Set α} {x₀ : α}
    (hcont : ∀ j ∈ s, ContinuousWithinAt (F j) U x₀) :
    ContinuousWithinAt (fun x ↦ finsetMaxDom s hs (fun j ↦ F j x)) U x₀ := by
  rw [isGHContinuousWithinAt_iff_endpoints]
  simp only [fst_finsetMaxDom, snd_finsetMaxDom]
  exact ⟨continuousWithinAt_finset_sup' hs fun j hj ↦
      (isGHContinuousWithinAt_iff_endpoints.1 (hcont j hj)).1,
    continuousWithinAt_finset_sup' hs fun j hj ↦
      (isGHContinuousWithinAt_iff_endpoints.1 (hcont j hj)).2⟩

/-- Pointwise dominance maximum preserves $gH$-continuity on `U`. -/
theorem continuousOn_finsetMaxDom {α κ : Type*} [TopologicalSpace α]
    {s : Finset κ} (hs : s.Nonempty) {F : κ → α → NonemptyInterval ℝ} {U : Set α}
    (hcont : ∀ j ∈ s, ContinuousOn (F j) U) :
    ContinuousOn (fun x ↦ finsetMaxDom s hs (fun j ↦ F j x)) U := fun x hx ↦
  continuousWithinAt_finsetMaxDom hs fun j hj ↦ hcont j hj x hx

/-- On the active index set `finsetMaxActive s hs F x₀`, the $gH$-directional derivatives
`D j` are pairwise comparable. -/
theorem comparable_of_mem_finsetMaxActive_hasGHDirDerivAt {E κ : Type*}
    [AddCommMonoid E] [SMul ℝ E] {s : Finset κ} (hs : s.Nonempty) {U : Set E}
    {F : κ → E → NonemptyInterval ℝ} {D : κ → NonemptyInterval ℝ} {x₀ v : E}
    (hcomp : ∀ x ∈ U, ∀ j ∈ s, ∀ k ∈ s, Comparable (F j x) (F k x))
    (hD : ∀ j ∈ s, HasGHDirDerivAt U (F j) (D j) x₀ v) :
    ∀ j ∈ finsetMaxActive s hs F x₀, ∀ k ∈ finsetMaxActive s hs F x₀, Comparable (D j) (D k) := by
  intro j hj k hk
  rw [mem_finsetMaxActive_iff] at hj hk
  obtain ⟨δ₀, hδ₀, hray⟩ := (hD j hj.1).1
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (F j (x₀ + t • v)).domLe (F k (x₀ + t • v)) ∨
        (F k (x₀ + t • v)).domLe (F j (x₀ + t • v)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
    exact (comparable_iff _ _).1 (hcomp (x₀ + t • v) (hray t ht) j hj.1 k hk.1)
  have hfreq : (∃ᶠ t : ℝ in 𝓝[>] 0, (F j (x₀ + t • v)).domLe (F k (x₀ + t • v))) ∨
      (∃ᶠ t : ℝ in 𝓝[>] 0, (F k (x₀ + t • v)).domLe (F j (x₀ + t • v))) := by
    by_contra hnot; push Not at hnot
    obtain ⟨_, ht⟩ := (hev.and (hnot.1.and hnot.2)).exists
    exact ht.1.elim ht.2.1 ht.2.2
  have pass_limit : ∀ {a b : κ}, a ∈ s → b ∈ s → F a x₀ = F b x₀ →
      (∃ᶠ t : ℝ in 𝓝[>] 0, (F a (x₀ + t • v)).domLe (F b (x₀ + t • v))) →
      (D a).domLe (D b) := by
    intro a b ha hb heq hfa
    let A : Set ℝ := {t : ℝ | (F a (x₀ + t • v)).domLe (F b (x₀ + t • v))}
    have : (𝓝[>] (0 : ℝ) ⊓ 𝓟 A).NeBot :=
      inf_principal_neBot_iff.2 fun U hU ↦ Filter.frequently_iff.1 hfa hU
    refine domLe_of_tendsto (l := 𝓝[>] (0 : ℝ) ⊓ 𝓟 A)
      ((hD a ha).2.mono_left (inf_le_left : 𝓝[>] (0 : ℝ) ⊓ 𝓟 A ≤ 𝓝[>] 0))
      ((hD b hb).2.mono_left (inf_le_left : 𝓝[>] (0 : ℝ) ⊓ 𝓟 A ≤ 𝓝[>] 0)) ?_
    filter_upwards [mem_inf_of_left self_mem_nhdsWithin,
      mem_inf_of_right (mem_principal_self A)] with t ht hdom
    have hsub := ghSub_domLe_ghSub_left hdom (F b x₀)
    nth_rw 1 [← heq] at hsub
    exact smulReal_domLe_of_nonneg (inv_pos.2 ht).le hsub
  rcases hfreq with hjk | hkj
  · exact Or.inl (pass_limit hj.1 hk.1 (hj.2.trans hk.2.symm) hjk)
  · exact Or.inr (pass_limit hk.1 hj.1 (hk.2.trans hj.2.symm) hkj)

/-- Directional derivative of the pointwise dominance maximum along any feasible ray:
if each `F j` is continuous within `U` at `x₀`, pairwise comparable on `U`, and has
$gH$-directional derivative `D j` at `x₀` in direction `v`, then `Fmax` has $gH$-directional
derivative `finsetMaxDom I₀ hI₀ D` at `x₀` in direction `v`. -/
theorem hasGHDirDerivAt_finsetMaxDom {E κ : Type*}
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {s : Finset κ} (hs : s.Nonempty) {U : Set E}
    {F : κ → E → NonemptyInterval ℝ} {D : κ → NonemptyInterval ℝ} {x₀ v : E}
    (hx₀ : x₀ ∈ U)
    (hcont : ∀ j ∈ s, ContinuousWithinAt (F j) U x₀)
    (hcomp : ∀ x ∈ U, ∀ j ∈ s, ∀ k ∈ s, Comparable (F j x) (F k x))
    (hD : ∀ j ∈ s, HasGHDirDerivAt U (F j) (D j) x₀ v) :
    HasGHDirDerivAt U (fun x ↦ finsetMaxDom s hs (fun j ↦ F j x))
      (finsetMaxDom (finsetMaxActive s hs F x₀)
        (finsetMaxActive_nonempty s hs F x₀ (hcomp x₀ hx₀)) D) x₀ v := by
  let I₀ := finsetMaxActive s hs F x₀
  have hI₀ : I₀.Nonempty := finsetMaxActive_nonempty s hs F x₀ (hcomp x₀ hx₀)
  obtain ⟨k₀, hk₀⟩ := id hI₀
  have hk₀_mem : k₀ ∈ s ∧ F k₀ x₀ = finsetMaxDom s hs (fun j ↦ F j x₀) :=
    mem_finsetMaxActive_iff.1 hk₀
  obtain ⟨δ₀, hδ₀, hray⟩ := (hD k₀ hk₀_mem.1).1
  refine ⟨⟨δ₀, hδ₀, hray⟩, ?_⟩
  have hline : Tendsto (fun t : ℝ ↦ x₀ + t • v) (𝓝[>] 0) (𝓝[U] x₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ x₀ + t • v) := by fun_prop
      exact (hc.tendsto' 0 x₀ (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht; exact hray t ht
  have hinact : ∀ j ∈ s, j ∉ I₀ → ∀ᶠ t : ℝ in 𝓝[>] 0,
      x₀ + t • v ∈ U → (F j (x₀ + t • v)).domLe (F k₀ (x₀ + t • v)) := by
    intro j hj hjnI
    have hj_lt : (F j x₀).domLt (F k₀ x₀) := by
      refine ⟨?_, fun heq ↦ hjnI (mem_finsetMaxActive_iff.2 ⟨hj, heq.trans hk₀_mem.2⟩)⟩
      rw [hk₀_mem.2]; exact domLe_finsetMaxDom hs (fun m ↦ F m x₀) hj
    have htj := (hcont j hj).tendsto.comp hline
    have htk := (hcont k₀ hk₀_mem.1).tendsto.comp hline
    have hstrict : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (F j (x₀ + t • v)).fst < (F k₀ (x₀ + t • v)).fst ∨
          (F j (x₀ + t • v)).snd < (F k₀ (x₀ + t • v)).snd := by
      rcases (domLt_iff _ _).1 hj_lt with ⟨_, hfst | hsnd⟩
      · have hdiff := (tendsto_iff_tendsto_endpoints.1 htk).1.sub
          (tendsto_iff_tendsto_endpoints.1 htj).1
        exact (hdiff.eventually (Ioi_mem_nhds (sub_pos.2 hfst))).mono fun _ ht ↦
          Or.inl (sub_pos.1 ht)
      · have hdiff := (tendsto_iff_tendsto_endpoints.1 htk).2.sub
          (tendsto_iff_tendsto_endpoints.1 htj).2
        exact (hdiff.eventually (Ioi_mem_nhds (sub_pos.2 hsnd))).mono fun _ ht ↦
          Or.inr (sub_pos.1 ht)
    filter_upwards [hstrict] with t hlt htU
    rcases (comparable_iff _ _).1 (hcomp (x₀ + t • v) htU j hj k₀ hk₀_mem.1) with hle | hle
    · exact hle
    · exfalso; rcases hlt with h1 | h2
      · exact h1.not_ge ((domLe_iff _ _).1 hle).1
      · exact h2.not_ge ((domLe_iff _ _).1 hle).2
  have hall_inact : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j ∈ s, j ∉ I₀ →
      x₀ + t • v ∈ U → (F j (x₀ + t • v)).domLe (F k₀ (x₀ + t • v)) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    by_cases hjnI : j ∈ I₀
    · exact Eventually.of_forall fun _ h _ ↦ (h hjnI).elim
    · exact (hinact j hj hjnI).mono fun _ ht _ ↦ ht
  have hev_quot : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ((finsetMaxDom s hs (fun j ↦ F j (x₀ + t • v))).ghSub
          (finsetMaxDom s hs (fun j ↦ F j x₀))).smulReal t⁻¹ =
        finsetMaxDom I₀ hI₀ (fun j ↦ ((F j (x₀ + t • v)).ghSub (F j x₀)).smulReal t⁻¹) := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ₀, hall_inact] with t (ht0 : 0 < t)
        ht_ray ht_inact
    have htU : x₀ + t • v ∈ U := hray t ht_ray
    have hFmax_eq : finsetMaxDom s hs (fun j ↦ F j (x₀ + t • v)) =
        finsetMaxDom I₀ hI₀ (fun j ↦ F j (x₀ + t • v)) := by
      refine domLe_antisymm (finsetMaxDom_domLe hs fun j hj ↦ ?_)
        (finsetMaxDom_domLe hI₀ fun j hj ↦
          domLe_finsetMaxDom hs (fun m ↦ F m (x₀ + t • v)) (finsetMaxActive_subset s hs F x₀ hj))
      by_cases hjI : j ∈ I₀
      · exact domLe_finsetMaxDom hI₀ (fun m ↦ F m (x₀ + t • v)) hjI
      · exact domLe_trans (ht_inact j hj hjI htU)
          (domLe_finsetMaxDom hI₀ (fun m ↦ F m (x₀ + t • v)) hk₀)
    have hcompI : ∀ a ∈ I₀, ∀ b ∈ I₀, Comparable (F a (x₀ + t • v)) (F b (x₀ + t • v)) :=
      fun a ha b hb ↦ hcomp (x₀ + t • v) htU a (finsetMaxActive_subset s hs F x₀ ha)
        b (finsetMaxActive_subset s hs F x₀ hb)
    obtain ⟨j_t, hj_tI, hj_teq⟩ := finsetMaxDom_mem_image I₀ hI₀ (fun j ↦ F j (x₀ + t • v)) hcompI
    have hj_t0 : F j_t x₀ = finsetMaxDom s hs (fun j ↦ F j x₀) :=
      (mem_finsetMaxActive_iff.1 hj_tI).2
    refine domLe_antisymm ?_ ?_
    · rw [hFmax_eq, ← hj_teq, ← hj_t0]
      exact domLe_finsetMaxDom hI₀
        (fun j ↦ ((F j (x₀ + t • v)).ghSub (F j x₀)).smulReal t⁻¹) hj_tI
    · refine finsetMaxDom_domLe hI₀ fun j hj ↦ ?_
      have hj0 : F j x₀ = finsetMaxDom s hs (fun k ↦ F k x₀) := (mem_finsetMaxActive_iff.1 hj).2
      have hdom : (F j (x₀ + t • v)).domLe (finsetMaxDom s hs (fun k ↦ F k (x₀ + t • v))) :=
        domLe_finsetMaxDom hs (fun k ↦ F k (x₀ + t • v)) (finsetMaxActive_subset s hs F x₀ hj)
      rw [← hj0]
      exact smulReal_domLe_of_nonneg (inv_pos.2 ht0).le (ghSub_domLe_ghSub_left hdom (F j x₀))
  have hlim_max : Tendsto
      (fun t : ℝ ↦ finsetMaxDom I₀ hI₀
        (fun j ↦ ((F j (x₀ + t • v)).ghSub (F j x₀)).smulReal t⁻¹))
      (𝓝[>] 0) (𝓝 (finsetMaxDom I₀ hI₀ D)) := by
    rw [tendsto_iff_tendsto_endpoints]
    simp only [fst_finsetMaxDom, snd_finsetMaxDom]
    exact ⟨tendsto_finset_sup' hI₀ fun j hj ↦
        (tendsto_iff_tendsto_endpoints.1 (hD j (finsetMaxActive_subset s hs F x₀ hj)).2).1,
      tendsto_finset_sup' hI₀ fun j hj ↦
        (tendsto_iff_tendsto_endpoints.1 (hD j (finsetMaxActive_subset s hs F x₀ hj)).2).2⟩
  exact hlim_max.congr' (hev_quot.mono fun _ ht ↦ ht.symm)

/-- Interior specialization of the pointwise maximum directional derivative theorem for convex,
$gH$-continuous maps on a normed space: existence of `D_j = D_{gH} F_j(x₀; v)`, convexity and
continuity of `Fmax`, pairwise comparability on `finsetMaxActive`, and the formula for
`D_{gH} Fmax(x₀; v)` all hold automatically. -/
theorem hasGHDirDerivAt_finsetMaxDom_of_mem_interior {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset κ} (hs : s.Nonempty) {U : Set E}
    {F : κ → E → NonemptyInterval ℝ} {x₀ : E} (hF : ∀ j ∈ s, IsIntervalConvexOn U (F j))
    (hcont : ∀ j ∈ s, ContinuousWithinAt (F j) U x₀)
    (hcomp : ∀ x ∈ U, ∀ j ∈ s, ∀ k ∈ s, Comparable (F j x) (F k x))
    (hx₀ : x₀ ∈ interior U) (v : E) :
    let Fmax := fun x ↦ finsetMaxDom s hs (fun j ↦ F j x)
    let I₀ := finsetMaxActive s hs F x₀
    let hI₀ := finsetMaxActive_nonempty s hs F x₀ (hcomp x₀ (interior_subset hx₀))
    IsIntervalConvexOn U Fmax ∧
      ContinuousWithinAt Fmax U x₀ ∧
      (∀ j ∈ I₀, ∀ k ∈ I₀, Comparable (ghDirDeriv U (F j) x₀ v) (ghDirDeriv U (F k) x₀ v)) ∧
      HasGHDirDerivAt U Fmax (finsetMaxDom I₀ hI₀ (fun j ↦ ghDirDeriv U (F j) x₀ v)) x₀ v := by
  have hD : ∀ j ∈ s, HasGHDirDerivAt U (F j) (ghDirDeriv U (F j) x₀ v) x₀ v := by
    intro j hj
    obtain ⟨hd, _, _⟩ := hasGHDirDerivAt_of_isIntervalConvexOn (hF j hj) hx₀ v
    rwa [hd.ghDirDeriv_eq]
  refine ⟨isIntervalConvexOn_finsetMaxDom hs hF,
    continuousWithinAt_finsetMaxDom hs hcont,
    comparable_of_mem_finsetMaxActive_hasGHDirDerivAt hs hcomp hD,
    hasGHDirDerivAt_finsetMaxDom hs (interior_subset hx₀) hcont hcomp hD⟩

/-- Finite-dimensional specialization of the pointwise maximum directional derivative theorem
(covering `E = ι → ℝ` for `[Fintype ι]`), where $gH$-continuity at `x₀ ∈ interior U` follows
automatically from interval convexity. -/
theorem hasGHDirDerivAt_finsetMaxDom_of_finiteDimensional {E κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Finset κ} (hs : s.Nonempty) {U : Set E}
    {F : κ → E → NonemptyInterval ℝ} (hF : ∀ j ∈ s, IsIntervalConvexOn U (F j))
    (hcomp : ∀ x ∈ U, ∀ j ∈ s, ∀ k ∈ s, Comparable (F j x) (F k x))
    {x₀ : E} (hx₀ : x₀ ∈ interior U) (v : E) :
    let Fmax := fun x ↦ finsetMaxDom s hs (fun j ↦ F j x)
    let I₀ := finsetMaxActive s hs F x₀
    let hI₀ := finsetMaxActive_nonempty s hs F x₀ (hcomp x₀ (interior_subset hx₀))
    IsIntervalConvexOn U Fmax ∧
      ContinuousOn Fmax (interior U) ∧
      (∀ j ∈ I₀, ∀ k ∈ I₀, Comparable (ghDirDeriv U (F j) x₀ v) (ghDirDeriv U (F k) x₀ v)) ∧
      HasGHDirDerivAt U Fmax (finsetMaxDom I₀ hI₀ (fun j ↦ ghDirDeriv U (F j) x₀ v)) x₀ v := by
  have hcont_at : ∀ j ∈ s, ContinuousWithinAt (F j) U x₀ := fun j hj ↦
    ((continuousOn_interior_of_isIntervalConvexOn (hF j hj)).continuousAt
      (isOpen_interior.mem_nhds hx₀)).continuousWithinAt
  have hconv := isIntervalConvexOn_finsetMaxDom hs hF
  obtain ⟨_, _, hcompD, hdir⟩ :=
    hasGHDirDerivAt_finsetMaxDom_of_mem_interior hs hF hcont_at hcomp hx₀ v
  exact ⟨hconv, continuousOn_interior_of_isIntervalConvexOn hconv, hcompD, hdir⟩

end PointwiseMaxDirDeriv

end Optimality

end NonemptyInterval
