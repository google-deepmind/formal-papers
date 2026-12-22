/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.DifferenceOfConvex
public import PaperLib.Optimization.GeometricProgramming.SoftMaxAffine
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Mul
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Algebra, Lattice Closure, and Multiplicative Structure of Difference-of-Convex Functions

Extended vector-space, affine-composition, absolute-value, and multiplicative closure theory of
real-valued Difference-of-Convex (DC) functions (`Optimization.IsDCOn` and `Optimization.IsDC`
from `PaperLib.Optimization.GeometricProgramming.SoftMaxAffine`) on real vector spaces and
finite-dimensional normed spaces, together with DC nonlinear optimization programs (Hartman 1959;
Hiriart-Urruty 1985; Horst and Thoai 1999):

1. **Domain convexity & extended-real bridge**: `Optimization.IsDCOn.convex`,
   `Optimization.isDC_iff_isDCOn_univ`, `Optimization.IsDC.isDCOn`, and
   `exists_dcObj_toReal_eq_of_isDC` / `isDC_toReal_dcObj_coe` bridging to `Optimization.dcObj`.
2. **Base cases & extended vector-lattice closure**: constants, linear/affine maps, finite sums,
   linear/affine precomposition, translations/reflections, `IsDC.neg_iff`, and pointwise `|f|`,
   complementing `IsDCOn.{add,neg,sub,smul,sup,inf}` and `IsDC.{add,neg,sub,smul,sup,inf}` from
   `SoftMaxAffine`.
3. **Multiplicative closure and finite-dimensional DC algebra**: `convexOn_sq_of_nonneg`,
   `isDCOn_mul_of_convexOn_nonneg`, `IsDCOn.mul_of_bddBelow`, continuity `IsDC.continuous`,
   continuous affine minorants `exists_affine_le_of_convexOn_univ`, nonnegative convex splittings
   `exists_convexOn_nonneg_sub_of_convexOn_univ` and `exists_convexOn_nonneg_of_isDC`, and global
   multiplicative and power closure (`IsDC.mul`, `IsDC.pow`).
4. **DC nonlinear programs and examples**: `Optimization.NonlinearProgram.IsDCProgram`,
   `Optimization.NonlinearProgram.toIneqOnly`, `x ↦ |x| - x ^ 2` (DC yet neither convex nor
   concave), and `x ↦ if x = 0 then 1 else 0` (not DC).

## Main declarations

- `Optimization.IsDCOn.convex`, `Optimization.isDC_iff_isDCOn_univ`, `Optimization.IsDC.isDCOn`,
  `Optimization.exists_dcObj_toReal_eq_of_isDC`, `Optimization.isDC_toReal_dcObj_coe`,
  `Optimization.isDCOn_const`, `Optimization.isDCOn_linearMap`,
  `Optimization.isDCOn_affineMap`, `Optimization.isDC_const`, `Optimization.isDC_linearMap`,
  `Optimization.isDC_continuousLinearMap`, `Optimization.isDC_affineMap`.
- `Optimization.isDCOn_sum`, `Optimization.IsDCOn.comp_linearMap`,
  `Optimization.IsDCOn.comp_affineMap`, `Optimization.IsDCOn.abs`, `Optimization.IsDC.neg_iff`,
  `Optimization.isDC_sum`, `Optimization.IsDC.comp_linearMap`, `Optimization.IsDC.comp_affineMap`,
  `Optimization.IsDC.comp_add_right`, `Optimization.IsDC.comp_add_left`,
  `Optimization.IsDC.comp_sub_left`, `Optimization.IsDC.comp_sub_right`, `Optimization.IsDC.abs`.
- `Optimization.convexOn_sq_of_nonneg`, `Optimization.isDCOn_mul_of_convexOn_nonneg`,
  `Optimization.IsDCOn.mul_of_bddBelow`, `Optimization.IsDC.continuous`,
  `Optimization.exists_affine_le_of_convexOn_univ`,
  `Optimization.exists_convexOn_nonneg_sub_of_convexOn_univ`,
  `Optimization.exists_convexOn_nonneg_of_isDC`, `Optimization.IsDC.mul`,
  `Optimization.IsDC.fun_mul`, `Optimization.IsDC.pow`.
- `Optimization.NonlinearProgram.IsDCProgram`, `Optimization.NonlinearProgram.toIneqOnly`,
  `Optimization.NonlinearProgram.feasibleSet_toIneqOnly`,
  `Optimization.NonlinearProgram.isDCProgram_toIneqOnly_iff`,
  `Optimization.isDC_abs_sub_sq_and_not_convexOn_and_not_concaveOn`,
  `Optimization.not_isDC_ite_eq_zero`.

## References

* Daniel Adelman, Christiane Barz, Alba V. Olivares-Nadal, *Dynamic Basis Function Generation
  for Network Revenue Management*, arXiv:2502.16830 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped BigOperators Topology

namespace Optimization

/-! ### 1. Domain Convexity and Extended-Real Bridge -/

section CorePredicates
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every set carrying a DC function is convex. -/
theorem IsDCOn.convex {s : Set E} {f : E → ℝ} (hf : IsDCOn s f) : Convex ℝ s := by
  obtain ⟨f₁, _, hf₁, _, _⟩ := isDCOn_iff.1 hf; exact hf₁.1

/-- Global DC regularity `IsDC f` coincides with `IsDCOn Set.univ f`. -/
theorem isDC_iff_isDCOn_univ {f : E → ℝ} : IsDC f ↔ IsDCOn Set.univ f := Iff.rfl

/-- Every globally DC function restricts to a DC function on any convex subset `s`. -/
theorem IsDC.isDCOn {f : E → ℝ} (hf : IsDC f) {s : Set E} (hs : Convex ℝ s) : IsDCOn s f :=
  (isDC_iff_isDCOn_univ.1 hf).mono (Set.subset_univ s) hs

/-- Every globally DC function arises as the real value of an extended-real DC objective
`Optimization.dcObj (fun y ↦ (f₁ y : EReal)) f₂` with convex components `f₁, f₂`. -/
theorem exists_dcObj_toReal_eq_of_isDC {f : E → ℝ} (hf : IsDC f) :
    ∃ f₁ f₂ : E → ℝ, ConvexOn ℝ Set.univ f₁ ∧ ConvexOn ℝ Set.univ f₂ ∧
      (∀ x, dcObj (fun y ↦ (f₁ y : EReal)) f₂ x = (f x : EReal)) ∧
      ∀ x, (dcObj (fun y ↦ (f₁ y : EReal)) f₂ x).toReal = f x := by
  obtain ⟨f₁, f₂, hf₁, hf₂, rfl⟩ := isDC_iff.1 hf
  refine ⟨f₁, f₂, hf₁, hf₂, fun x ↦ by rw [dcObj_def, ← EReal.coe_sub, Pi.sub_apply], fun x ↦ ?_⟩
  rw [toReal_dcObj (G := fun y ↦ (f₁ y : EReal)) (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
    EReal.toReal_coe, Pi.sub_apply]

/-- Conversely, the real projection of `Optimization.dcObj (fun y ↦ (f₁ y : EReal)) f₂` for
globally convex real functions `f₁, f₂` is globally DC. -/
theorem isDC_toReal_dcObj_coe {f₁ f₂ : E → ℝ} (hf₁ : ConvexOn ℝ Set.univ f₁)
    (hf₂ : ConvexOn ℝ Set.univ f₂) :
    IsDC (fun x ↦ (dcObj (fun y ↦ (f₁ y : EReal)) f₂ x).toReal) := by
  refine isDC_iff.2 ⟨f₁, f₂, hf₁, hf₂, funext fun x ↦ ?_⟩
  rw [toReal_dcObj (G := fun y ↦ (f₁ y : EReal)) (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
    EReal.toReal_coe, Pi.sub_apply]
end CorePredicates

/-! ### 2. Constant, Linear, and Affine Base Cases -/

section BaseCases
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Constant functions on a convex set `s` are DC on `s`. -/
theorem isDCOn_const {s : Set E} (hs : Convex ℝ s) (c : ℝ) : IsDCOn s (fun _ ↦ c) :=
  ConvexOn.isDCOn (convexOn_const c hs)

/-- Real-valued linear maps are DC on every convex set `s`. -/
theorem isDCOn_linearMap {s : Set E} (hs : Convex ℝ s) (L : E →ₗ[ℝ] ℝ) : IsDCOn s L :=
  ConvexOn.isDCOn (L.convexOn hs)

/-- Constant functions are globally DC. -/
theorem isDC_const (c : ℝ) : IsDC (fun _ : E ↦ c) :=
  ConvexOn.isDC (convexOn_const c convex_univ)

/-- Real-valued linear functionals are globally DC. -/
theorem isDC_linearMap (L : E →ₗ[ℝ] ℝ) : IsDC L :=
  ConvexOn.isDC (L.convexOn convex_univ)

/-- Continuous real-valued linear functionals are globally DC. -/
theorem isDC_continuousLinearMap [TopologicalSpace E] (L : E →L[ℝ] ℝ) : IsDC L :=
  isDC_linearMap L.toLinearMap

/-- Real-valued affine maps are DC on every convex set `s`. -/
theorem isDCOn_affineMap {s : Set E} (hs : Convex ℝ s) (A : E →ᵃ[ℝ] ℝ) : IsDCOn s A :=
  ConvexOn.isDCOn (((convexOn_id convex_univ).comp_affineMap A).subset (Set.subset_univ s) hs)

/-- Real-valued affine maps are globally DC. -/
theorem isDC_affineMap (A : E →ᵃ[ℝ] ℝ) : IsDC A :=
  ConvexOn.isDC ((convexOn_id convex_univ).comp_affineMap A)
end BaseCases

/-! ### 3. Extended Vector-Space, Affine-Composition, and Absolute-Value Closure -/

section VectorAndLatticeClosure
variable {E F ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Finite sums of DC functions on a convex set `s` are DC on `s`. -/
theorem isDCOn_sum {s : Set E} (hs : Convex ℝ s) (t : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, IsDCOn s (f i)) : IsDCOn s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isDCOn_const hs 0
  | @insert a t hat ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert hat
    exact hsum ▸ (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Precomposing a DC function on `s` with a linear map `g` yields a DC function on `g ⁻¹' s`. -/
theorem IsDCOn.comp_linearMap {s : Set E} {f : E → ℝ} (hf : IsDCOn s f) (g : F →ₗ[ℝ] E) :
    IsDCOn (g ⁻¹' s) (f ∘ g) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfeq⟩ := isDCOn_iff.1 hf
  exact isDCOn_iff.2 ⟨f₁ ∘ g, f₂ ∘ g, hf₁.comp_linearMap g, hf₂.comp_linearMap g,
    fun _ hx ↦ hfeq hx⟩

/-- Pointwise absolute value preserves `IsDCOn` via
`|f₁ - f₂| = (2 : ℝ) • (f₁ ⊔ f₂) - (f₁ + f₂)`. -/
theorem IsDCOn.abs {s : Set E} {f : E → ℝ} (hf : IsDCOn s f) : IsDCOn s |f| := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfeq⟩ := isDCOn_iff.1 hf
  refine isDCOn_iff.2 ⟨(2 : ℝ) • (f₁ ⊔ f₂), f₁ + f₂, (hf₁.sup hf₂).smul (by norm_num),
    hf₁.add hf₂, fun x hx ↦ ?_⟩
  simp only [Pi.abs_apply, Pi.smul_apply, Pi.sup_apply, Pi.add_apply, Pi.sub_apply, hfeq hx,
    smul_eq_mul]
  rcases le_total (f₁ x) (f₂ x) with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h), sup_of_le_right h]; ring
  · rw [abs_of_nonneg (sub_nonneg.2 h), sup_of_le_left h]; ring

/-- A function `-f` is globally DC if and only if `f` is globally DC. -/
theorem IsDC.neg_iff {f : E → ℝ} : IsDC (-f) ↔ IsDC f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, IsDC.neg⟩

/-- Finite sums of globally DC functions are globally DC. -/
theorem isDC_sum (t : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ t, IsDC (f i)) :
    IsDC (fun x ↦ ∑ i ∈ t, f i x) :=
  isDC_iff_isDCOn_univ.2 (isDCOn_sum convex_univ t fun i hi ↦ isDC_iff_isDCOn_univ.1 (hf i hi))

/-- Precomposing a globally DC function with a linear map preserves `IsDC`. -/
theorem IsDC.comp_linearMap {f : E → ℝ} (hf : IsDC f) (g : F →ₗ[ℝ] E) : IsDC (f ∘ g) :=
  isDC_iff_isDCOn_univ.2 ((isDC_iff_isDCOn_univ.1 hf).comp_linearMap g)

/-- Right translation `x ↦ f (x + v)` preserves `IsDC`. -/
theorem IsDC.comp_add_right {f : E → ℝ} (hf : IsDC f) (v : E) : IsDC (fun x ↦ f (x + v)) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, rfl⟩ := isDC_iff.1 hf
  exact isDC_iff.2 ⟨fun x ↦ f₁ (x + v), fun x ↦ f₂ (x + v),
    hf₁.translate_left v, hf₂.translate_left v, rfl⟩

/-- Left translation `x ↦ f (v + x)` preserves `IsDC`. -/
theorem IsDC.comp_add_left {f : E → ℝ} (hf : IsDC f) (v : E) : IsDC (fun x ↦ f (v + x)) := by
  simpa only [add_comm v] using hf.comp_add_right v

/-- Pointwise absolute value preserves `IsDC`. -/
theorem IsDC.abs {f : E → ℝ} (hf : IsDC f) : IsDC |f| :=
  isDC_iff_isDCOn_univ.2 (isDC_iff_isDCOn_univ.1 hf).abs

/-- Precomposing a DC function on `s` with an affine map `g` yields a DC function on `g ⁻¹' s`. -/
theorem IsDCOn.comp_affineMap {s : Set E} {f : E → ℝ} (hf : IsDCOn s f) (g : F →ᵃ[ℝ] E) :
    IsDCOn (g ⁻¹' s) (f ∘ g) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfeq⟩ := isDCOn_iff.1 hf
  exact isDCOn_iff.2 ⟨f₁ ∘ g, f₂ ∘ g, hf₁.comp_affineMap g, hf₂.comp_affineMap g,
    fun _ hx ↦ hfeq hx⟩

/-- Precomposing a globally DC function with an affine map preserves `IsDC`. -/
theorem IsDC.comp_affineMap {f : E → ℝ} (hf : IsDC f) (g : F →ᵃ[ℝ] E) : IsDC (f ∘ g) :=
  isDC_iff_isDCOn_univ.2 ((isDC_iff_isDCOn_univ.1 hf).comp_affineMap g)

/-- Reflection-translation `x ↦ f (v - x)` preserves `IsDC`. -/
theorem IsDC.comp_sub_left {f : E → ℝ} (hf : IsDC f) (v : E) : IsDC (fun x ↦ f (v - x)) := by
  have hlin : IsDC (fun x ↦ f (-x)) := hf.comp_linearMap (-LinearMap.id)
  simpa only [sub_eq_add_neg, neg_add_rev, neg_neg, add_comm] using hlin.comp_add_right (-v)

/-- Right subtraction `x ↦ f (x - v)` preserves `IsDC`. -/
theorem IsDC.comp_sub_right {f : E → ℝ} (hf : IsDC f) (v : E) : IsDC (fun x ↦ f (x - v)) := by
  simpa only [sub_eq_add_neg] using hf.comp_add_right (-v)
end VectorAndLatticeClosure

/-! ### 4. Multiplicative Closure and Global Finite-Dimensional DC Algebra -/

section MultiplicativeClosure
section SquareLemma
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The square of a nonnegative convex function on `s` is convex on `s`. -/
theorem convexOn_sq_of_nonneg {s : Set E} {u : E → ℝ} (hu : ConvexOn ℝ s u)
    (h0 : ∀ x ∈ s, 0 ≤ u x) : ConvexOn ℝ s (fun x ↦ (u x) ^ 2) := by
  refine ⟨hu.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : u (a • x + b • y) ≤ a * u x + b * u y := by
    simpa only [smul_eq_mul] using hu.2 hx hy ha hb hab
  simp only [smul_eq_mul]
  nlinarith [h0 _ (hu.1 hx hy ha hb hab), h0 x hx, h0 y hy, sq_nonneg (u x - u y), mul_nonneg ha hb]
end SquareLemma

section BoundedBelowProducts
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The pointwise product of two nonnegative convex functions on `s` is DC on `s` via the
polarization identity `u x * v x = (1 / 2) * (u x + v x) ^ 2 - (1 / 2) * (u x ^ 2 + v x ^ 2)`. -/
theorem isDCOn_mul_of_convexOn_nonneg {s : Set E} {u v : E → ℝ} (hu : ConvexOn ℝ s u)
    (hv : ConvexOn ℝ s v) (hu0 : ∀ x ∈ s, 0 ≤ u x) (hv0 : ∀ x ∈ s, 0 ≤ v x) :
    IsDCOn s (u * v) := by
  have huv := convexOn_sq_of_nonneg (hu.add hv) fun x hx ↦ add_nonneg (hu0 x hx) (hv0 x hx)
  refine isDCOn_iff.2 ⟨(1 / 2 : ℝ) • fun x ↦ (u x + v x) ^ 2,
    (1 / 2 : ℝ) • ((fun x ↦ (u x) ^ 2) + fun x ↦ (v x) ^ 2), huv.smul (by norm_num),
    ((convexOn_sq_of_nonneg hu hu0).add (convexOn_sq_of_nonneg hv hv0)).smul (by norm_num),
    fun x _ ↦ ?_⟩
  simp only [Pi.mul_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring

private lemma exists_convexOn_nonneg_of_bddBelow_aux {s : Set E} {f f₁ f₂ : E → ℝ}
    (hf₁ : ConvexOn ℝ s f₁) (hf₂ : ConvexOn ℝ s f₂) (hbf₁ : BddBelow (f₁ '' s))
    (hbf₂ : BddBelow (f₂ '' s)) (hf : Set.EqOn f (f₁ - f₂) s) :
    ∃ u₁ u₂ : E → ℝ, ConvexOn ℝ s u₁ ∧ ConvexOn ℝ s u₂ ∧
      (∀ x ∈ s, 0 ≤ u₁ x) ∧ (∀ x ∈ s, 0 ≤ u₂ x) ∧ Set.EqOn f (u₁ - u₂) s := by
  obtain ⟨c₁, hc₁⟩ := hbf₁; obtain ⟨c₂, hc₂⟩ := hbf₂
  let C : ℝ := max (-c₁) (-c₂)
  exact ⟨fun x ↦ f₁ x + C, fun x ↦ f₂ x + C, hf₁.add_const C, hf₂.add_const C,
    fun x hx ↦ by linarith [hc₁ (Set.mem_image_of_mem f₁ hx), le_max_left (-c₁) (-c₂)],
    fun x hx ↦ by linarith [hc₂ (Set.mem_image_of_mem f₂ hx), le_max_right (-c₁) (-c₂)],
    fun x hx ↦ by simp only [Pi.sub_apply, hf hx]; ring⟩

/-- When `f` and `g` admit DC decompositions on `s` whose convex components are bounded below on
`s`, their pointwise product `f * g` is DC on `s`. -/
theorem IsDCOn.mul_of_bddBelow {s : Set E} {f f₁ f₂ g g₁ g₂ : E → ℝ}
    (hf₁ : ConvexOn ℝ s f₁) (hf₂ : ConvexOn ℝ s f₂) (hbf₁ : BddBelow (f₁ '' s))
    (hbf₂ : BddBelow (f₂ '' s)) (hf : Set.EqOn f (f₁ - f₂) s)
    (hg₁ : ConvexOn ℝ s g₁) (hg₂ : ConvexOn ℝ s g₂) (hbg₁ : BddBelow (g₁ '' s))
    (hbg₂ : BddBelow (g₂ '' s)) (hg : Set.EqOn g (g₁ - g₂) s) :
    IsDCOn s (f * g) := by
  obtain ⟨u₁, u₂, hu₁, hu₂, hu₁0, hu₂0, hfu⟩ :=
    exists_convexOn_nonneg_of_bddBelow_aux hf₁ hf₂ hbf₁ hbf₂ hf
  obtain ⟨v₁, v₂, hv₁, hv₂, hv₁0, hv₂0, hgv⟩ :=
    exists_convexOn_nonneg_of_bddBelow_aux hg₁ hg₂ hbg₁ hbg₂ hg
  refine (((isDCOn_mul_of_convexOn_nonneg hu₁ hv₁ hu₁0 hv₁0).add
      (isDCOn_mul_of_convexOn_nonneg hu₂ hv₂ hu₂0 hv₂0)).sub
    ((isDCOn_mul_of_convexOn_nonneg hu₁ hv₂ hu₁0 hv₂0).add
      (isDCOn_mul_of_convexOn_nonneg hu₂ hv₁ hu₂0 hv₁0))).congr fun x hx ↦ ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, hfu hx, hgv hx]; ring
end BoundedBelowProducts

section FiniteDimensionalAlgebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma continuous_of_convexOn_univ {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Continuous f := by
  rw [← continuousOn_univ, ← interior_univ]; exact hf.continuousOn_interior

/-- Every globally DC function on a finite-dimensional real normed space is continuous. -/
theorem IsDC.continuous {f : E → ℝ} (hf : IsDC f) : Continuous f := by
  obtain ⟨f₁, f₂, hf₁, hf₂, rfl⟩ := isDC_iff.1 hf
  exact (continuous_of_convexOn_univ hf₁).sub (continuous_of_convexOn_univ hf₂)

/-- Every globally convex real-valued function on a finite-dimensional real normed space admits a
global continuous affine minorant `x ↦ ℓ x + c`. -/
theorem exists_affine_le_of_convexOn_univ {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ), ∀ x, ℓ x + c ≤ f x := by
  have hepi : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
    simpa only [Set.mem_univ, true_and, EReal.coe_le_coe_iff] using hf.convex_epigraph
  have hlsc : LowerSemicontinuous (fun x : E ↦ (f x : EReal)) :=
    (continuous_coe_real_ereal.comp (continuous_of_convexOn_univ hf)).lowerSemicontinuous
  obtain ⟨ℓ, c, hle, _⟩ := TauCeti.exists_affine_le_of_lt hepi hlsc
    (fun x ↦ EReal.coe_ne_bot (f x)) (EReal.coe_lt_coe_iff.2 (sub_one_lt (f 0)))
  exact ⟨ℓ, c, fun x ↦ EReal.coe_le_coe_iff.1 (hle x)⟩

/-- Every globally convex function on a finite-dimensional real normed space decomposes as the
difference `u₁ - u₂` of two globally convex nonnegative functions on `Set.univ`. -/
theorem exists_convexOn_nonneg_sub_of_convexOn_univ {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∃ u₁ u₂ : E → ℝ, ConvexOn ℝ Set.univ u₁ ∧ ConvexOn ℝ Set.univ u₂ ∧
      (∀ x, 0 ≤ u₁ x) ∧ (∀ x, 0 ≤ u₂ x) ∧ f = u₁ - u₂ := by
  obtain ⟨ℓ, c, hle⟩ := exists_affine_le_of_convexOn_univ hf
  let a : E → ℝ := fun x ↦ ℓ x + c
  have ha_conv : ConvexOn ℝ Set.univ a := (ℓ.toLinearMap.convexOn convex_univ).add_const c
  have ha_conc : ConcaveOn ℝ Set.univ a := (ℓ.toLinearMap.concaveOn convex_univ).add_const c
  refine ⟨(f - a) + (a ⊔ 0), (-a) ⊔ 0,
    (hf.sub ha_conc).add (ha_conv.sup (convexOn_const 0 convex_univ)),
    ha_conc.neg.sup (convexOn_const 0 convex_univ),
    fun x ↦ add_nonneg (sub_nonneg.2 (hle x)) le_sup_right,
    fun _ ↦ le_sup_right, funext fun x ↦ ?_⟩
  simp only [Pi.sub_apply, Pi.add_apply, Pi.sup_apply, Pi.neg_apply, Pi.zero_apply]
  rcases le_total 0 (a x) with h | h
  · rw [sup_of_le_left h, sup_of_le_right (neg_nonpos.2 h)]; ring
  · rw [sup_of_le_right h, sup_of_le_left (neg_nonneg.2 h)]; ring

/-- Every globally DC function on a finite-dimensional real normed space admits a decomposition
`f = u₁ - u₂` into two globally convex nonnegative functions on `Set.univ`. -/
theorem exists_convexOn_nonneg_of_isDC {f : E → ℝ} (hf : IsDC f) :
    ∃ u₁ u₂ : E → ℝ, ConvexOn ℝ Set.univ u₁ ∧ ConvexOn ℝ Set.univ u₂ ∧
      (∀ x, 0 ≤ u₁ x) ∧ (∀ x, 0 ≤ u₂ x) ∧ f = u₁ - u₂ := by
  obtain ⟨f₁, f₂, hf₁, hf₂, rfl⟩ := isDC_iff.1 hf
  obtain ⟨p₁, p₂, hp₁, hp₂, hp₁0, hp₂0, rfl⟩ := exists_convexOn_nonneg_sub_of_convexOn_univ hf₁
  obtain ⟨q₁, q₂, hq₁, hq₂, hq₁0, hq₂0, rfl⟩ := exists_convexOn_nonneg_sub_of_convexOn_univ hf₂
  refine ⟨p₁ + q₂, p₂ + q₁, hp₁.add hq₂, hp₂.add hq₁,
    fun x ↦ add_nonneg (hp₁0 x) (hq₂0 x), fun x ↦ add_nonneg (hp₂0 x) (hq₁0 x), ?_⟩
  ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring

/-- Global finite-dimensional product theorem (Hartman 1959; Horst and Thoai 1999, Prop. 2.1):
on a finite-dimensional real normed space, the pointwise product `f * g` of two globally DC
functions is globally DC. -/
theorem IsDC.mul {f g : E → ℝ} (hf : IsDC f) (hg : IsDC g) : IsDC (f * g) := by
  obtain ⟨u₁, u₂, hu₁, hu₂, hu₁0, hu₂0, rfl⟩ := exists_convexOn_nonneg_of_isDC hf
  obtain ⟨v₁, v₂, hv₁, hv₂, hv₁0, hv₂0, rfl⟩ := exists_convexOn_nonneg_of_isDC hg
  have h11 := isDC_iff_isDCOn_univ.2
    (isDCOn_mul_of_convexOn_nonneg hu₁ hv₁ (fun x _ ↦ hu₁0 x) (fun x _ ↦ hv₁0 x))
  have h22 := isDC_iff_isDCOn_univ.2
    (isDCOn_mul_of_convexOn_nonneg hu₂ hv₂ (fun x _ ↦ hu₂0 x) (fun x _ ↦ hv₂0 x))
  have h12 := isDC_iff_isDCOn_univ.2
    (isDCOn_mul_of_convexOn_nonneg hu₁ hv₂ (fun x _ ↦ hu₁0 x) (fun x _ ↦ hv₂0 x))
  have h21 := isDC_iff_isDCOn_univ.2
    (isDCOn_mul_of_convexOn_nonneg hu₂ hv₁ (fun x _ ↦ hu₂0 x) (fun x _ ↦ hv₁0 x))
  have hprod : (u₁ - u₂) * (v₁ - v₂) = (u₁ * v₁ + u₂ * v₂) - (u₁ * v₂ + u₂ * v₁) := by
    ext x; simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]; ring
  exact hprod ▸ (h11.add h22).sub (h12.add h21)

/-- Lambda-applied form of `Optimization.IsDC.mul` on finite-dimensional real normed spaces. -/
theorem IsDC.fun_mul {f g : E → ℝ} (hf : IsDC f) (hg : IsDC g) : IsDC (fun x ↦ f x * g x) :=
  hf.mul hg

/-- Natural-number powers `f ^ n` of a globally DC function on a finite-dimensional real normed
space are globally DC. -/
theorem IsDC.pow {f : E → ℝ} (hf : IsDC f) (n : ℕ) : IsDC (f ^ n) := by
  induction n with
  | zero =>
    have h1 : (f ^ 0 : E → ℝ) = fun _ ↦ 1 := funext fun _ ↦ by simp
    exact h1 ▸ isDC_const (E := E) 1
  | succ n ih => rw [pow_succ]; exact ih.mul hf
end FiniteDimensionalAlgebra
end MultiplicativeClosure

/-! ### 5. Difference-of-Convex Nonlinear Optimization Programs -/

namespace NonlinearProgram
section DCProgram
variable {E ιEq ιIneq : Type*}

/-- A nonlinear program `P : NonlinearProgram E ιEq ιIneq` is a DC program if its objective,
all equality constraints, and all inequality constraints are globally DC functions on `E`. -/
def IsDCProgram [AddCommGroup E] [Module ℝ E] (P : NonlinearProgram E ιEq ιIneq) : Prop :=
  IsDC P.obj ∧ (∀ i, IsDC (P.eqCon i)) ∧ ∀ j, IsDC (P.ineqCon j)

/-- Definitional unfolding of `Optimization.NonlinearProgram.IsDCProgram`. -/
theorem isDCProgram_def [AddCommGroup E] [Module ℝ E] (P : NonlinearProgram E ιEq ιIneq) :
    P.IsDCProgram = (IsDC P.obj ∧ (∀ i, IsDC (P.eqCon i)) ∧ ∀ j, IsDC (P.ineqCon j)) :=
  propext Iff.rfl

/-- Characterization of `Optimization.NonlinearProgram.IsDCProgram`. -/
theorem isDCProgram_iff [AddCommGroup E] [Module ℝ E] {P : NonlinearProgram E ιEq ιIneq} :
    P.IsDCProgram ↔ IsDC P.obj ∧ (∀ i, IsDC (P.eqCon i)) ∧ ∀ j, IsDC (P.ineqCon j) :=
  Iff.rfl

/-- Canonical inequality-only reformulation of `P`, splitting each equality `h_i(x) = 0` into the
two inequality constraints `0 ≤ h_i(x)` and `0 ≤ -h_i(x)`. -/
def toIneqOnly (P : NonlinearProgram E ιEq ιIneq) :
    NonlinearProgram E Empty ((ιEq ⊕ ιEq) ⊕ ιIneq) where
  obj := P.obj
  eqCon e := e.elim
  ineqCon
    | .inl (.inl i) => P.eqCon i
    | .inl (.inr i) => -P.eqCon i
    | .inr j => P.ineqCon j

@[simp, grind =] theorem toIneqOnly_obj (P : NonlinearProgram E ιEq ιIneq) :
    P.toIneqOnly.obj = P.obj := by cases P; rfl

@[simp, grind =] theorem toIneqOnly_ineqCon_inl_inl (P : NonlinearProgram E ιEq ιIneq) (i : ιEq) :
    P.toIneqOnly.ineqCon (.inl (.inl i)) = P.eqCon i := by cases P; rfl

@[simp, grind =] theorem toIneqOnly_ineqCon_inl_inr (P : NonlinearProgram E ιEq ιIneq) (i : ιEq) :
    P.toIneqOnly.ineqCon (.inl (.inr i)) = -P.eqCon i := by cases P; rfl

@[simp, grind =] theorem toIneqOnly_ineqCon_inr (P : NonlinearProgram E ιEq ιIneq) (j : ιIneq) :
    P.toIneqOnly.ineqCon (.inr j) = P.ineqCon j := by cases P; rfl

/-- Splitting equalities via `toIneqOnly` preserves pointwise feasibility. -/
theorem isFeasible_toIneqOnly_iff (P : NonlinearProgram E ιEq ιIneq) {x : E} :
    P.toIneqOnly.IsFeasible x ↔ P.IsFeasible x := by
  simp only [isFeasible_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
    fun ⟨heq, hineq⟩ ↦ ⟨fun e ↦ e.elim, fun k ↦ ?_⟩⟩
  · have h1 : 0 ≤ P.eqCon i x := by simpa only [toIneqOnly_ineqCon_inl_inl] using h (.inl (.inl i))
    have h2 : 0 ≤ -P.eqCon i x := by
      simpa only [toIneqOnly_ineqCon_inl_inr, Pi.neg_apply] using h (.inl (.inr i))
    linarith
  · simpa only [toIneqOnly_ineqCon_inr] using h (.inr j)
  · rcases k with (i | i) | j <;> simp [heq, hineq]

/-- Splitting equalities via `toIneqOnly` preserves the feasible set identically. -/
@[simp, grind =] theorem feasibleSet_toIneqOnly (P : NonlinearProgram E ιEq ιIneq) :
    P.toIneqOnly.feasibleSet = P.feasibleSet :=
  Set.ext fun _ ↦ P.isFeasible_toIneqOnly_iff

/-- A nonlinear program `P` is a DC program if and only if its inequality-only reduction
`P.toIneqOnly` is a DC program. -/
theorem isDCProgram_toIneqOnly_iff [AddCommGroup E] [Module ℝ E]
    (P : NonlinearProgram E ιEq ιIneq) :
    P.toIneqOnly.IsDCProgram ↔ P.IsDCProgram := by
  simp only [isDCProgram_iff, toIneqOnly_obj]
  refine ⟨fun ⟨hobj, _, hineq⟩ ↦ ⟨hobj, fun i ↦ ?_, fun j ↦ ?_⟩,
    fun ⟨hobj, heq, hineq⟩ ↦ ⟨hobj, fun e ↦ e.elim, fun k ↦ ?_⟩⟩
  · simpa only [toIneqOnly_ineqCon_inl_inl] using hineq (.inl (.inl i))
  · simpa only [toIneqOnly_ineqCon_inr] using hineq (.inr j)
  · rcases k with (i | i) | j
    · simpa only [toIneqOnly_ineqCon_inl_inl] using heq i
    · simpa only [toIneqOnly_ineqCon_inl_inr] using (heq i).neg
    · simpa only [toIneqOnly_ineqCon_inr] using hineq j
end DCProgram
end NonlinearProgram

/-! ### 6. Positive and Negative Examples -/

section Examples

/-- On `ℝ`, the nonsmooth function `x ↦ |x| - x ^ 2` is globally DC yet is neither convex nor
concave on `Set.univ`. -/
theorem isDC_abs_sub_sq_and_not_convexOn_and_not_concaveOn :
    IsDC (fun x : ℝ ↦ |x| - x ^ 2) ∧
      ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x| - x ^ 2) ∧
      ¬ ConcaveOn ℝ Set.univ (fun x : ℝ ↦ |x| - x ^ 2) := by
  refine ⟨(ConvexOn.isDC (convexOn_id convex_univ)).abs.sub
      (ConvexOn.isDC (Even.convexOn_pow ⟨1, rfl⟩)), fun hconv ↦ ?_, fun hconc ↦ ?_⟩
  · have h := hconv.right (Set.mem_univ (1 : ℝ)) (Set.mem_univ (3 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at h
  · have h := hconc.right (Set.mem_univ (-1 / 2 : ℝ)) (Set.mem_univ (1 / 2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at h

/-- On `ℝ`, the discontinuous point-indicator `x ↦ if x = 0 then 1 else 0` is not globally DC. -/
theorem not_isDC_ite_eq_zero : ¬ IsDC (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) := by
  intro hg
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hg.continuous.continuousAt 1 zero_lt_one
  have hdist : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
  have hval := hball hdist
  have hne : δ / 2 ≠ 0 := (half_pos hδ).ne'
  simp only [hne, ↓reduceIte, Real.dist_eq, zero_sub, abs_neg, abs_one, lt_self_iff_false] at hval

end Examples

end Optimization
