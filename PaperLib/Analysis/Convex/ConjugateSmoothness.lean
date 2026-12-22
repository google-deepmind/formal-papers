/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Optimization.FirstOrder.Smoothness
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
public import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
public import TauCeti.Analysis.Convex.Subdifferential.MaxFormula
public import TauCeti.Analysis.Convex.Subdifferential.Nonempty
public import TauCeti.Analysis.Convex.Subdifferential.Quadratic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Smooth Convex Conjugate Duality and Projected Gradient Convergence

On a real inner product space `H`, the Legendre–Fenchel conjugate of a convex function with an
`L`-Lipschitz gradient (`L > 0`) is `(1 / L)`-strongly convex on its effective domain (Beck's
conjugate strong-convexity duality). Combined with finite-dimensional interior continuity of real
convex functions and Fejér monotonicity of projected gradient steps, this yields quadratic dual
growth, unique constrained dual optima, and global iterate convergence of projected gradient
descent for step sizes `0 < γ < 2 / L`.

## Main declarations

* **Fundamentals**: `TauCeti.fenchelConjugate_coe_ne_bot`,
  `TauCeti.coe_toReal_fenchelConjugate_coe`, `TauCeti.inner_le_add_toReal_fenchelConjugate`,
  `TauCeti.inner_sub_toReal_fenchelConjugate_le`,
  `TauCeti.convex_setOf_fenchelConjugate_coe_ne_top`,
  `TauCeti.convexOn_toReal_fenchelConjugate_coe`,
  `TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt`,
  `TauCeti.fenchelConjugate_coe_grad_eq`, `TauCeti.fenchelConjugate_coe_grad_ne_top`,
  `TauCeti.toReal_fenchelConjugate_coe_grad`,
  `TauCeti.mem_subdifferential_fenchelConjugate_coe_iff`.
* **Conjugate strong convexity & quadratic growth**:
  `TauCeti.toReal_fenchelConjugate_grad_add_inner_add_sq_le`,
  `TauCeti.toReal_fenchelConjugate_add_inner_add_sq_le_of_mem_subdifferential`,
  `TauCeti.strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad`,
  `TauCeti.strongConcaveOn_neg_toReal_fenchelConjugate_of_hasLipschitzGrad`,
  `StrongConvexOn.half_mul_norm_sub_sq_le_of_isMinOn`,
  `StrongConcaveOn.half_mul_norm_sub_sq_le_of_isMaxOn`, `StrongConvexOn.eq_of_isMinOn`,
  `TauCeti.quadratic_growth_toReal_fenchelConjugate_of_isMinOn`,
  `TauCeti.eq_of_isMinOn_toReal_fenchelConjugate`,
  `TauCeti.quadratic_growth_neg_toReal_fenchelConjugate_of_isMaxOn`.
* **Interior continuity**: `TauCeti.locallyLipschitzOn_toReal_fenchelConjugate_interior`,
  `TauCeti.continuousOn_toReal_fenchelConjugate_interior`,
  `TauCeti.continuousAt_toReal_fenchelConjugate_of_mem_interior`,
  `TauCeti.continuous_toReal_fenchelConjugate_of_effectiveDomain_eq_univ`.
* **Projections & projected gradient**: `TauCeti.IsConvexProj`,
  `TauCeti.IsConvexProj.firmlyNonexpansive`, `TauCeti.IsConvexProj.lipschitzWith`,
  `TauCeti.IsConvexProj.continuous`, `TauCeti.exists_isConvexProj`, `TauCeti.projGradStep`,
  `TauCeti.isMinOn_iff_forall_inner_grad_nonneg`,
  `TauCeti.projGradStep_eq_self_iff_mem_and_isMinOn`, `TauCeti.projGradStep_eq_self_iff_isMinOn`,
  `TauCeti.HasLipschitzGrad.norm_grad_sub_sq_le_mul_inner`,
  `TauCeti.exists_fejer_contraction_projGradStep`, `TauCeti.isFejerMonotone_projGradIter`,
  `TauCeti.tendsto_norm_projGradIter_succ_sub_zero`,
  `TauCeti.exists_isMinOn_and_tendsto_projGradIter`.
* **Witnesses**: `TauCeti.hasLipschitzGrad_half_mul_norm_sq`, `TauCeti.convexOn_half_mul_norm_sq`,
  `TauCeti.fenchelConjugate_half_mul_norm_sq`,
  `TauCeti.strongConvexOn_toReal_fenchelConjugate_half_mul_norm_sq`,
  `TauCeti.not_strongConvexOn_toReal_fenchelConjugate_half_mul_norm_sq_of_gt`,
  `TauCeti.isConvexProj_univ`, `TauCeti.not_isConvexProj_singleton_zero_id`,
  `TauCeti.tendsto_projGradIter_half_mul_norm_sq_inv`,
  `TauCeti.not_exists_tendsto_projGradIter_half_mul_norm_sq_three_div`,
  `TauCeti.tendsto_projGradIter_half_norm_sq_one`,
  `TauCeti.not_exists_tendsto_projGradIter_half_norm_sq_three`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace TauCeti

/-! ### Smooth convex conjugate fundamentals -/

section ConjugateFundamentals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma flip_innerₗ_eq : (innerₗ H).flip = innerₗ H := by
  ext x y; simp [innerₗ_apply_apply]

/-- The Legendre–Fenchel conjugate of any real-valued function `f : H → ℝ` never takes `⊥`. -/
theorem fenchelConjugate_coe_ne_bot (f : H → ℝ) (y : H) :
    fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊥ :=
  fenchelConjugate_ne_bot (innerₗ H) (x := 0) (EReal.coe_ne_top (f 0)) y

/-- On `{y | f⋆ y ≠ ⊤}`, coercing `(f⋆ y).toReal` recovers `f⋆ y`. -/
theorem coe_toReal_fenchelConjugate_coe {f : H → ℝ} {y : H}
    (hy : fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊤) :
    ((fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal : EReal) =
      fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y :=
  EReal.coe_toReal hy (fenchelConjugate_coe_ne_bot f y)

/-- Real-valued Fenchel–Young inequality on `{y | f⋆ y ≠ ⊤}`: `⟪x, y⟫ ≤ f x + (f⋆ y).toReal`. -/
theorem inner_le_add_toReal_fenchelConjugate {f : H → ℝ} {y : H}
    (hy : fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊤) (x : H) :
    ⟪x, y⟫ ≤ f x + (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal := by
  simpa [innerₗ_apply_apply] using le_toReal_add_toReal_fenchelConjugate (innerₗ H)
    (f := fun z ↦ (f z : EReal)) (EReal.coe_ne_top (f x)) hy

/-- Subtraction form of the real Fenchel–Young inequality: `⟪x, y⟫ - (f⋆ y).toReal ≤ f x`. -/
theorem inner_sub_toReal_fenchelConjugate_le {f : H → ℝ} {y : H}
    (hy : fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊤) (x : H) :
    ⟪x, y⟫ - (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal ≤ f x := by
  linarith [inner_le_add_toReal_fenchelConjugate hy x]

/-- The effective domain `{y | f⋆ y ≠ ⊤}` of the Fenchel conjugate of `f : H → ℝ` is convex. -/
theorem convex_setOf_fenchelConjugate_coe_ne_top (f : H → ℝ) :
    Convex ℝ {y : H | fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊤} :=
  convex_setOf_ne_top (convex_epigraph_fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)))

/-- The real representative `y ↦ (f⋆ y).toReal` of the Fenchel conjugate of `f : H → ℝ` is
convex on `{y | f⋆ y ≠ ⊤}`. -/
theorem convexOn_toReal_fenchelConjugate_coe (f : H → ℝ) :
    ConvexOn ℝ {y : H | fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊤}
      (fun y ↦ (fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal) :=
  convexOn_toReal (convex_epigraph_fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)))
    (fenchelConjugate_coe_ne_bot f)

/-- For a globally convex function `f : H → ℝ` with Fréchet derivative `innerSL ℝ (g x)` at `x`,
`y` is an inner-product subgradient of `f` at `x` if and only if `y = g x`. -/
theorem mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt {f : H → ℝ} {g : H → H} {x y : H}
    (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    y ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x ↔ y = g x := by
  rw [mem_subdifferential_coe_iff]
  refine ⟨fun hy ↦ ?_, (by
    rintro rfl z; rw [innerₗ_apply_apply, real_inner_comm]
    exact hf.add_inner_le_of_hasFDerivAt hd z)⟩
  have hinner : ∀ v : H, ⟪g x - y, v⟫ = 0 := fun v ↦ by
    let φ : ℝ → ℝ := fun t ↦ f (x + t • v) - t * ⟪y, v⟫
    have hmin : IsLocalMin φ 0 := Eventually.of_forall fun t ↦ by
      have hstep := hy (x + t • v)
      simp only [φ, zero_smul, add_zero, zero_mul, sub_zero, add_sub_cancel_left,
        innerₗ_apply_apply, real_inner_smul_left, real_inner_comm v y] at hstep ⊢
      linarith
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hf0 : HasFDerivAt f (innerSL ℝ (g x)) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hd
    have hderiv : HasDerivAt φ (⟪g x, v⟫ - ⟪y, v⟫) 0 := by
      simpa [φ, Function.comp_def, one_mul] using
        (hf0.comp_hasDerivAt (0 : ℝ) hpath).fun_sub ((hasDerivAt_id (0 : ℝ)).mul_const ⟪y, v⟫)
    rw [inner_sub_left, hmin.hasDerivAt_eq_zero hderiv]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp (hinner (g x - y)))).symm

/-- At `x` where convex `f : H → ℝ` has gradient `g x`, `f⋆ (g x) = ⟪x, g x⟫ - f x`. -/
theorem fenchelConjugate_coe_grad_eq {f : H → ℝ} {g : H → H} {x : H}
    (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) (g x) =
      ((⟪x, g x⟫ - f x : ℝ) : EReal) := by
  have hsub : g x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x :=
    (mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf hd).mpr rfl
  simpa [innerₗ_apply_apply, EReal.coe_sub] using
    fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hsub

/-- Every gradient value `g x` of convex `f : H → ℝ` lies in `{y | f⋆ y ≠ ⊤}`. -/
theorem fenchelConjugate_coe_grad_ne_top {f : H → ℝ} {g : H → H} {x : H}
    (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) (g x) ≠ ⊤ := by
  rw [fenchelConjugate_coe_grad_eq hf hd]; exact EReal.coe_ne_top _

/-- Real-valued Fenchel conjugate identity at a gradient: `(f⋆ (g x)).toReal = ⟪x, g x⟫ - f x`. -/
theorem toReal_fenchelConjugate_coe_grad {f : H → ℝ} {g : H → H} {x : H}
    (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) (g x)).toReal = ⟪x, g x⟫ - f x := by
  rw [fenchelConjugate_coe_grad_eq hf hd, EReal.toReal_coe]

/-- Conjugate-subgradient inversion for convex `f : H → ℝ` with gradient `g x` at `x`:
`x ∈ ∂f⋆(y)` if and only if `g x = y`. -/
theorem mem_subdifferential_fenchelConjugate_coe_iff {f : H → ℝ} {g : H → H} {x y : H}
    (hf : ConvexOn ℝ univ f) (hd : HasFDerivAt f (innerSL ℝ (g x)) x) :
    x ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) y ↔
      g x = y := by
  have hsub : g x ∈ subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x :=
    (mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf hd).mpr rfl
  have hrec := mem_subdifferential_fenchelConjugate_iff (innerₗ H) (y := y)
    (fenchelConjugate_flip_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hsub)
  rw [flip_innerₗ_eq] at hrec
  rw [hrec, mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf hd, eq_comm]

end ConjugateFundamentals

/-! ### Conjugate strong convexity (Beck Theorem 5.26) and quadratic growth -/

section ConjugateStrongConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section StrongConvexGrowth

/-- **Constrained quadratic growth for strongly convex functions**: if `φ` is `m`-strongly convex on
a convex set `D` and `xStar ∈ D` minimizes `φ` on `D`, then
`m / 2 * ‖x - xStar‖ ^ 2 ≤ φ x - φ xStar` for every `x ∈ D`. -/
theorem _root_.StrongConvexOn.half_mul_norm_sub_sq_le_of_isMinOn {D : Set H} {m : ℝ} {φ : H → ℝ}
    (hφ : StrongConvexOn D m φ) {xStar : H} (hxStar : xStar ∈ D) (hmin : IsMinOn φ D xStar)
    {x : H} (hx : x ∈ D) :
    m / 2 * ‖x - xStar‖ ^ 2 ≤ φ x - φ xStar := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) * (m / 2 * ‖x - xStar‖ ^ 2) ≤ φ x - φ xStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hφ.2 hxStar hx (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmin_t : φ xStar ≤ φ ((1 - t) • xStar + t • x) :=
      hmin (hφ.1 hxStar hx (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t))
    simp only [smul_eq_mul, norm_sub_rev xStar x] at hconv
    exact le_of_mul_le_mul_left (by linarith : t * ((1 - t) * (m / 2 * ‖x - xStar‖ ^ 2)) ≤
      t * (φ x - φ xStar)) ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * (m / 2 * ‖x - xStar‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (m / 2 * ‖x - xStar‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

/-- **Constrained quadratic growth for strongly concave functions**: if `φ` is `m`-strongly concave
on a convex set `D` and `xStar ∈ D` maximizes `φ` on `D`, then
`m / 2 * ‖x - xStar‖ ^ 2 ≤ φ xStar - φ x` for every `x ∈ D`. -/
theorem _root_.StrongConcaveOn.half_mul_norm_sub_sq_le_of_isMaxOn {D : Set H} {m : ℝ} {φ : H → ℝ}
    (hφ : StrongConcaveOn D m φ) {xStar : H} (hxStar : xStar ∈ D) (hmax : IsMaxOn φ D xStar)
    {x : H} (hx : x ∈ D) :
    m / 2 * ‖x - xStar‖ ^ 2 ≤ φ xStar - φ x := by
  have hle := StrongConvexOn.half_mul_norm_sub_sq_le_of_isMinOn hφ.neg hxStar
    (fun _ hy ↦ neg_le_neg (hmax hy)) hx
  simp only [Pi.neg_apply] at hle; linarith

/-- Uniqueness of constrained minimizers of an `m`-strongly convex function (`0 < m`). -/
theorem _root_.StrongConvexOn.eq_of_isMinOn {D : Set H} {m : ℝ} {φ : H → ℝ}
    (hφ : StrongConvexOn D m φ) (hm : 0 < m) {x₁ x₂ : H}
    (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) (h₁ : IsMinOn φ D x₁) (h₂ : IsMinOn φ D x₂) :
    x₁ = x₂ := by
  have hle := hφ.half_mul_norm_sub_sq_le_of_isMinOn hx₂ h₂ hx₁
  have hφ_le : φ x₁ ≤ φ x₂ := h₁ hx₂
  have hsq : ‖x₁ - x₂‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

end StrongConvexGrowth

section BeckDuality

variable {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L) (hf : ConvexOn ℝ univ f)
  (hLip : HasLipschitzGrad L f g)
include hL hf hLip

/-- **Subgradient quadratic lower bound** for the conjugate of an `L`-smooth convex function
(`0 < L`): for every `x : H` and `y ∈ {y | f⋆ y ≠ ⊤}`,
`(f⋆ (g x)).toReal + ⟪x, y - g x⟫ + (1 / (2 * L)) * ‖y - g x‖ ^ 2 ≤ (f⋆ y).toReal`. -/
theorem toReal_fenchelConjugate_grad_add_inner_add_sq_le (x : H) {y : H}
    (hy : fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y ≠ ⊤) :
    (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) (g x)).toReal + ⟪x, y - g x⟫ +
      (1 / (2 * L)) * ‖y - g x‖ ^ 2 ≤
      (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal := by
  let x' : H := x + (1 / L) • (y - g x)
  have hfy := inner_sub_toReal_fenchelConjugate_le hy x'
  have hdesc := hLip.apply_le_add_inner_add_div_norm_sq x x'
  rw [show x' - x = (1 / L) • (y - g x) from add_sub_cancel_left x _] at hdesc
  have heq_gx := toReal_fenchelConjugate_coe_grad hf (hLip.hasFDerivAt x)
  have hinner :
      ⟪x', y⟫ - ⟪g x, (1 / L) • (y - g x)⟫ =
        ⟪x, g x⟫ + ⟪x, y - g x⟫ + (1 / L) * ‖y - g x‖ ^ 2 := by
    have h1 : ⟪x', y⟫ = ⟪x, y⟫ + ⟪(1 / L) • (y - g x), y⟫ := inner_add_left x _ y
    have h2 :
        ⟪(1 / L) • (y - g x), y⟫ - ⟪g x, (1 / L) • (y - g x)⟫ = (1 / L) * ‖y - g x‖ ^ 2 := by
      rw [real_inner_comm ((1 / L) • (y - g x)) (g x), ← inner_sub_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    have h3 : ⟪x, y⟫ = ⟪x, g x⟫ + ⟪x, y - g x⟫ := by rw [inner_sub_right]; ring
    linarith
  have hnorm : (L / 2) * ‖(1 / L) • (y - g x)‖ ^ 2 = (1 / (2 * L)) * ‖y - g x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hLne : L ≠ 0 := hL.ne'; field_simp
  have hhalves : (1 / L) * ‖y - g x‖ ^ 2 - (1 / (2 * L)) * ‖y - g x‖ ^ 2 =
      (1 / (2 * L)) * ‖y - g x‖ ^ 2 := by ring
  linarith

/-- **Subgradient quadratic lower bound** at any conjugate subgradient `x ∈ ∂f⋆(y₀)`: for every
`y ∈ {y | f⋆ y ≠ ⊤}`,
`(f⋆ y₀).toReal + ⟪x, y - y₀⟫ + (1 / (2 * L)) * ‖y - y₀‖ ^ 2 ≤ (f⋆ y).toReal`. -/
theorem toReal_fenchelConjugate_add_inner_add_sq_le_of_mem_subdifferential {x y₀ y : H}
    (hx : x ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))) y₀)
    (hy : fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y ≠ ⊤) :
    (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y₀).toReal + ⟪x, y - y₀⟫ +
      (1 / (2 * L)) * ‖y - y₀‖ ^ 2 ≤
      (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal := by
  have hgx : g x = y₀ :=
    (mem_subdifferential_fenchelConjugate_coe_iff hf (hLip.hasFDerivAt x)).mp hx
  subst hgx
  exact toReal_fenchelConjugate_grad_add_inner_add_sq_le hL hf hLip x hy

/-- **Conjugate strong convexity of `L`-smooth convex functions (Beck Theorem 5.26)**:
`y ↦ (f⋆ y).toReal` is `(1 / L)`-strongly convex on `{y | f⋆ y ≠ ⊤}`. -/
theorem strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad :
    StrongConvexOn {y : H | fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y ≠ ⊤} (1 / L)
      (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal) := by
  let fConj : H → EReal := fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal))
  have hdom : Convex ℝ {y : H | fConj y ≠ ⊤} := convex_setOf_fenchelConjugate_coe_ne_top f
  refine ⟨hdom, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let w : H := a • y₁ + b • y₂
  have hfw : ((fConj w).toReal : EReal) = fConj w :=
    coe_toReal_fenchelConjugate_coe (hdom hy₁ hy₂ ha hb hab)
  apply le_of_forall_pos_lt_add
  intro ε hε
  have hex : ∃ x : H, (((fConj w).toReal - ε : ℝ) : EReal) < ((⟪x, w⟫ - f x : ℝ) : EReal) := by
    by_contra! hle
    exact not_lt_of_ge (fenchelConjugate_le (innerₗ H) fun x ↦ by
      simpa only [innerₗ_apply_apply, EReal.coe_sub] using hle x)
      (hfw ▸ EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε))
  obtain ⟨x, hx⟩ := hex
  rw [EReal.coe_lt_coe_iff] at hx
  have h₁ := toReal_fenchelConjugate_grad_add_inner_add_sq_le hL hf hLip x hy₁
  have h₂ := toReal_fenchelConjugate_grad_add_inner_add_sq_le hL hf hLip x hy₂
  have hgx := toReal_fenchelConjugate_coe_grad hf (hLip.hasFDerivAt x)
  change (fConj (g x)).toReal = ⟪x, g x⟫ - f x at hgx
  change (fConj (g x)).toReal + ⟪x, y₁ - g x⟫ + (1 / (2 * L)) * ‖y₁ - g x‖ ^ 2 ≤ (fConj y₁).toReal
    at h₁
  change (fConj (g x)).toReal + ⟪x, y₂ - g x⟫ + (1 / (2 * L)) * ‖y₂ - g x‖ ^ 2 ≤ (fConj y₂).toReal
    at h₂
  rw [hgx] at h₁ h₂
  have hw_sub : w - g x = a • (y₁ - g x) + b • (y₂ - g x) := by
    calc a • y₁ + b • y₂ - g x = a • y₁ + b • y₂ - (a + b) • g x := by rw [hab, one_smul]
      _ = a • (y₁ - g x) + b • (y₂ - g x) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hvar :
      a * ‖y₁ - g x‖ ^ 2 + b * ‖y₂ - g x‖ ^ 2 - a * b * ‖y₁ - y₂‖ ^ 2 = ‖w - g x‖ ^ 2 := by
    let u₁ : H := y₁ - g x; let u₂ : H := y₂ - g x
    rw [hw_sub, show y₁ - y₂ = u₁ - u₂ by dsimp [u₁, u₂]; abel, norm_add_sq_real,
      norm_sub_sq_real u₁ u₂, norm_smul, norm_smul, real_inner_smul_left, inner_smul_right,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow, mul_pow]
    obtain rfl := eq_sub_of_add_eq' hab; ring
  have hcomb_inner : a * ⟪x, y₁ - g x⟫ + b * ⟪x, y₂ - g x⟫ = ⟪x, w - g x⟫ := by
    rw [hw_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hinner_xw : ⟪x, g x⟫ - f x + ⟪x, w - g x⟫ = ⟪x, w⟫ - f x := by rw [inner_sub_right]; ring
  have hsum_ab : a * (⟪x, g x⟫ - f x) + b * (⟪x, g x⟫ - f x) = ⟪x, g x⟫ - f x := by
    rw [← add_mul, hab, one_mul]
  have hnorm_lin :
      a * ((1 / (2 * L)) * ‖y₁ - g x‖ ^ 2) + b * ((1 / (2 * L)) * ‖y₂ - g x‖ ^ 2) =
        (1 / (2 * L)) * ‖w - g x‖ ^ 2 + a * b * ((1 / (2 * L)) * ‖y₁ - y₂‖ ^ 2) := by
    linear_combination (1 / (2 * L)) * hvar
  have hnn : 0 ≤ (1 / (2 * L)) * ‖w - g x‖ ^ 2 := by positivity
  have ha₁ := mul_le_mul_of_nonneg_left h₁ ha
  have hb₂ := mul_le_mul_of_nonneg_left h₂ hb
  rw [show (1 / L) / 2 = 1 / (2 * L) by ring]
  linarith

/-- Dual strong concavity form: `y ↦ -(f⋆ y).toReal` is `(1 / L)`-strongly concave on
`{y | f⋆ y ≠ ⊤}`. -/
theorem strongConcaveOn_neg_toReal_fenchelConjugate_of_hasLipschitzGrad :
    StrongConcaveOn {y : H | fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y ≠ ⊤} (1 / L)
      (fun y ↦ -(fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal) :=
  (strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad hL hf hLip).neg

private lemma strongConvexOn_toReal_fenchelConjugate_subset {D : Set H} (hD_conv : Convex ℝ D)
    (hD_sub : D ⊆ {y : H | fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y ≠ ⊤}) :
    StrongConvexOn D (1 / L)
      (fun w ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) w).toReal) :=
  ⟨hD_conv, fun _ hu _ hv _ _ ha hb hab ↦
    (strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad hL hf hLip).2
      (hD_sub hu) (hD_sub hv) ha hb hab⟩

/-- **Quadratic growth for minimizing the conjugate** over any convex subset
`D ⊆ {y | f⋆ y ≠ ⊤}`: if `yStar ∈ D` minimizes `(f⋆ ·).toReal` on `D`, then
`(1 / (2 * L)) * ‖y - yStar‖ ^ 2 ≤ (f⋆ y).toReal - (f⋆ yStar).toReal` for all `y ∈ D`. -/
theorem quadratic_growth_toReal_fenchelConjugate_of_isMinOn {D : Set H} (hD_conv : Convex ℝ D)
    (hD_sub : D ⊆ {y : H | fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y ≠ ⊤})
    {yStar : H} (hyStar : yStar ∈ D)
    (hmin : IsMinOn (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal)
      D yStar)
    {y : H} (hy : y ∈ D) :
    (1 / (2 * L)) * ‖y - yStar‖ ^ 2 ≤
      (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal -
        (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) yStar).toReal := by
  simpa only [show (1 / L) / 2 = 1 / (2 * L) by ring] using
    (strongConvexOn_toReal_fenchelConjugate_subset hL hf hLip hD_conv
      hD_sub).half_mul_norm_sub_sq_le_of_isMinOn hyStar hmin hy

/-- Uniqueness of minimizers of `(f⋆ ·).toReal` over any convex subset `D ⊆ {y | f⋆ y ≠ ⊤}`. -/
theorem eq_of_isMinOn_toReal_fenchelConjugate {D : Set H} (hD_conv : Convex ℝ D)
    (hD_sub : D ⊆ {y : H | fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y ≠ ⊤})
    {y₁ y₂ : H} (hy₁ : y₁ ∈ D) (hy₂ : y₂ ∈ D)
    (h₁ : IsMinOn (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal) D y₁)
    (h₂ : IsMinOn (fun y ↦ (fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal) D y₂) :
    y₁ = y₂ :=
  (strongConvexOn_toReal_fenchelConjugate_subset hL hf hLip hD_conv hD_sub).eq_of_isMinOn
    (one_div_pos.mpr hL) hy₁ hy₂ h₁ h₂

/-- **Quadratic growth for maximizing `-(f⋆ ·).toReal`** over any convex subset
`D ⊆ {y | f⋆ y ≠ ⊤}`. -/
theorem quadratic_growth_neg_toReal_fenchelConjugate_of_isMaxOn {D : Set H} (hD_conv : Convex ℝ D)
    (hD_sub : D ⊆ {y : H | fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y ≠ ⊤})
    {yStar : H} (hyStar : yStar ∈ D)
    (hmax : IsMaxOn (fun y ↦ -(fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal)
      D yStar)
    {y : H} (hy : y ∈ D) :
    (1 / (2 * L)) * ‖y - yStar‖ ^ 2 ≤
      -(fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) yStar).toReal -
        (-(fenchelConjugate (innerₗ H) (fun z ↦ (f z : EReal)) y).toReal) := by
  have hle := quadratic_growth_toReal_fenchelConjugate_of_isMinOn hL hf hLip hD_conv hD_sub
    hyStar (fun _ hw ↦ neg_le_neg_iff.mp (hmax hw)) hy
  linarith

end BeckDuality

end ConjugateStrongConvexity

/-! ### Interior continuity of conjugate in finite dimensions -/

section InteriorContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- In finite dimensions, `y ↦ (f⋆ y).toReal` is locally Lipschitz on `interior {y | f⋆ y ≠ ⊤}`. -/
theorem locallyLipschitzOn_toReal_fenchelConjugate_interior (f : H → ℝ) :
    LocallyLipschitzOn
      (interior {y : H | fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊤})
      (fun y ↦ (fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal) :=
  (convexOn_toReal_fenchelConjugate_coe f).locallyLipschitzOn_interior

/-- In finite dimensions, `y ↦ (f⋆ y).toReal` is continuous on `interior {y | f⋆ y ≠ ⊤}`. -/
theorem continuousOn_toReal_fenchelConjugate_interior (f : H → ℝ) :
    ContinuousOn (fun y ↦ (fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal)
      (interior {y : H | fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊤}) :=
  (convexOn_toReal_fenchelConjugate_coe f).continuousOn_interior

/-- In finite dimensions, `y ↦ (f⋆ y).toReal` is continuous at every
`y₀ ∈ interior {y | f⋆ y ≠ ⊤}`. -/
theorem continuousAt_toReal_fenchelConjugate_of_mem_interior {f : H → ℝ} {y₀ : H}
    (hy₀ : y₀ ∈ interior {y : H | fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊤}) :
    ContinuousAt (fun y ↦ (fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal) y₀ :=
  (continuousOn_toReal_fenchelConjugate_interior f).continuousAt (isOpen_interior.mem_nhds hy₀)

/-- In finite dimensions, when `{y | f⋆ y ≠ ⊤} = Set.univ`, `y ↦ (f⋆ y).toReal` is globally
continuous. -/
theorem continuous_toReal_fenchelConjugate_of_effectiveDomain_eq_univ {f : H → ℝ}
    (hdom : {y : H | fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y ≠ ⊤} = univ) :
    Continuous (fun y ↦ (fenchelConjugate (innerₗ H) (fun x ↦ (f x : EReal)) y).toReal) :=
  continuous_iff_continuousAt.mpr fun y ↦
    continuousAt_toReal_fenchelConjugate_of_mem_interior
      (by rw [hdom, interior_univ]; exact mem_univ y)

end InteriorContinuity

/-! ### Convex metric projections and projected gradient convergence -/

section ProjectedGradient

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Variational characterization of a metric projection `P : H → H` onto a subset `C : Set H`:
for every `z : H`, `P z ∈ C` and `⟪z - P z, y - P z⟫ ≤ 0` for all `y ∈ C`. -/
def IsConvexProj (C : Set H) (P : H → H) : Prop :=
  ∀ z : H, P z ∈ C ∧ ∀ y ∈ C, ⟪z - P z, y - P z⟫ ≤ 0

/-- Defining formula for `TauCeti.IsConvexProj`. -/
theorem isConvexProj_def (C : Set H) (P : H → H) :
    IsConvexProj C P = ∀ z : H, P z ∈ C ∧ ∀ y ∈ C, ⟪z - P z, y - P z⟫ ≤ 0 := rfl

@[simp, grind =]
theorem isConvexProj_iff {C : Set H} {P : H → H} :
    IsConvexProj C P ↔ ∀ z : H, P z ∈ C ∧ ∀ y ∈ C, ⟪z - P z, y - P z⟫ ≤ 0 := Iff.rfl

namespace IsConvexProj

/-- The image of any point under a convex projection onto `C` lies in `C`. -/
theorem mem {C : Set H} {P : H → H} (hP : IsConvexProj C P) (z : H) : P z ∈ C := (hP z).1

/-- Variational obtuse-angle inequality for a convex projection onto `C`. -/
theorem inner_nonpos {C : Set H} {P : H → H} (hP : IsConvexProj C P) (z : H) {y : H}
    (hy : y ∈ C) : ⟪z - P z, y - P z⟫ ≤ 0 := (hP z).2 y hy

/-- Pointwise characterization of a convex projection value `P z = w` for `w ∈ C`. -/
theorem eq_iff {C : Set H} {P : H → H} (hP : IsConvexProj C P) {z w : H} (hw : w ∈ C) :
    P z = w ↔ ∀ y ∈ C, ⟪z - w, y - w⟫ ≤ 0 := by
  refine ⟨by rintro rfl y hy; exact hP.inner_nonpos z hy, fun hw_var ↦ ?_⟩
  have h₁ : ⟪z - P z, w - P z⟫ ≤ 0 := hP.inner_nonpos z hw
  have h₂ : ⟪w - z, w - P z⟫ ≤ 0 := by
    have := hw_var (P z) (hP.mem z)
    rwa [← neg_sub w z, ← neg_sub w (P z), inner_neg_neg] at this
  have h₃ : ⟪w - P z, w - P z⟫ ≤ 0 := by
    have hadd : ⟪z - P z, w - P z⟫ + ⟪w - z, w - P z⟫ = ⟪w - P z, w - P z⟫ := by
      rw [← inner_add_left]; congr 1; abel
    linarith
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm h₃ real_inner_self_nonneg))).symm

/-- A convex projection fixes every point of `C`. -/
theorem eq_of_mem {C : Set H} {P : H → H} (hP : IsConvexProj C P) {x : H} (hx : x ∈ C) :
    P x = x := (hP.eq_iff hx).mpr fun _ _ ↦ by simp

/-- Uniqueness of the convex projection map onto `C`. -/
theorem unique {C : Set H} {P₁ P₂ : H → H} (h₁ : IsConvexProj C P₁) (h₂ : IsConvexProj C P₂) :
    P₁ = P₂ :=
  funext fun z ↦ (h₁.eq_iff (h₂.mem z)).mpr fun _ hy ↦ h₂.inner_nonpos z hy

private lemma inner_sub_proj_nonneg {C : Set H} {P : H → H} (hP : IsConvexProj C P) (x y : H) :
    0 ≤ ⟪(x - P x) - (y - P y), P x - P y⟫ := by
  have hx : ⟪x - P x, P y - P x⟫ ≤ 0 := hP.inner_nonpos x (hP.mem y)
  have hy : ⟪y - P y, P x - P y⟫ ≤ 0 := hP.inner_nonpos y (hP.mem x)
  rw [inner_sub_left]; rw [← neg_sub (P x) (P y), inner_neg_right] at hx; linarith

/-- **Firm nonexpansiveness**: `‖P x - P y‖ ^ 2 + ‖(x - P x) - (y - P y)‖ ^ 2 ≤ ‖x - y‖ ^ 2`. -/
theorem firmlyNonexpansive {C : Set H} {P : H → H} (hP : IsConvexProj C P) (x y : H) :
    ‖P x - P y‖ ^ 2 + ‖(x - P x) - (y - P y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hcross := hP.inner_sub_proj_nonneg x y
  rw [real_inner_comm] at hcross
  rw [show x - y = (P x - P y) + ((x - P x) - (y - P y)) by abel, norm_add_sq_real]; linarith

/-- Inner-product form of firm nonexpansiveness: `‖P x - P y‖ ^ 2 ≤ ⟪x - y, P x - P y⟫`. -/
theorem norm_sub_sq_le_inner {C : Set H} {P : H → H} (hP : IsConvexProj C P) (x y : H) :
    ‖P x - P y‖ ^ 2 ≤ ⟪x - y, P x - P y⟫ := by
  have hcross := hP.inner_sub_proj_nonneg x y
  rw [show x - y = (P x - P y) + ((x - P x) - (y - P y)) by abel, inner_add_left,
    real_inner_self_eq_norm_sq]; linarith

/-- Every convex metric projection is `1`-Lipschitz (nonexpansive). -/
theorem lipschitzWith {C : Set H} {P : H → H} (hP : IsConvexProj C P) : LipschitzWith 1 P :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hsq : ‖P x - P y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      linarith [hP.firmlyNonexpansive x y, sq_nonneg ‖(x - P x) - (y - P y)‖]
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Every convex metric projection is continuous. -/
theorem continuous {C : Set H} {P : H → H} (hP : IsConvexProj C P) : Continuous P :=
  hP.lipschitzWith.continuous

end IsConvexProj

/-- One projected gradient step `T(x) = P (x - γ • g x)` with projection `P`, gradient `g`, and
step size `γ`. -/
def projGradStep (P : H → H) (g : H → H) (γ : ℝ) (x : H) : H := P (x - γ • g x)

/-- Defining formula for `TauCeti.projGradStep`. -/
theorem projGradStep_def (P : H → H) (g : H → H) (γ : ℝ) (x : H) :
    projGradStep P g γ x = P (x - γ • g x) := rfl

@[simp, grind =]
theorem projGradStep_apply (P : H → H) (g : H → H) (γ : ℝ) (x : H) :
    projGradStep P g γ x = P (x - γ • g x) := rfl

/-- Continuity of `projGradStep P g γ` whenever `P` is a convex projection and `g` is continuous. -/
theorem continuous_projGradStep {C : Set H} {P g : H → H} (hP : IsConvexProj C P)
    (hg : Continuous g) (γ : ℝ) : Continuous (projGradStep P g γ) :=
  hP.continuous.comp (continuous_id.sub (continuous_const.smul hg))

/-- First-order variational inequality characterization of constrained optimality for a globally
convex differentiable function `f : H → ℝ` on a convex set `C`. -/
theorem isMinOn_iff_forall_inner_grad_nonneg {C : Set H} (hC : Convex ℝ C) {f : H → ℝ}
    {g : H → H} (hf : ConvexOn ℝ univ f) {xStar : H} (hxStar : xStar ∈ C)
    (hd : HasFDerivAt f (innerSL ℝ (g xStar)) xStar) :
    IsMinOn f C xStar ↔ ∀ y ∈ C, 0 ≤ ⟪g xStar, y - xStar⟫ := by
  refine ⟨fun hmin y hy ↦ ?_, fun hvar y hy ↦ by
    change f xStar ≤ f y; linarith [hf.add_inner_le_of_hasFDerivAt hd y, hvar y hy]⟩
  let φ : ℝ → ℝ := fun t ↦ f (xStar + t • (y - xStar))
  have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • (y - xStar)) (y - xStar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - xStar)).const_add xStar
  have hf0 : HasFDerivAt f (innerSL ℝ (g xStar)) (xStar + (0 : ℝ) • (y - xStar)) := by
    simpa only [zero_smul, add_zero] using hd
  have hderiv : HasDerivAt φ ⟪g xStar, y - xStar⟫ 0 := by
    simpa [φ, Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
  have hslope : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪g xStar, y - xStar⟫) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hderiv.hasDerivWithinAt
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hmem : xStar + t • (y - xStar) ∈ C := by
    rw [show xStar + t • (y - xStar) = (1 - t) • xStar + t • y by module]
    exact hC hxStar hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  simp only [slope_def_field, φ, sub_zero, zero_smul, add_zero]
  exact div_nonneg (sub_nonneg.mpr (hmin hmem)) ht.1.le

/-- Fixed-point optimality characterization (without pre-assuming `xStar ∈ C`): for `0 < γ`,
`projGradStep P g γ xStar = xStar` if and only if `xStar ∈ C ∧ IsMinOn f C xStar`. -/
theorem projGradStep_eq_self_iff_mem_and_isMinOn {C : Set H} (hC : Convex ℝ C) {P : H → H}
    (hP : IsConvexProj C P) {f : H → ℝ} {g : H → H} (hf : ConvexOn ℝ univ f)
    {xStar : H} (hd : HasFDerivAt f (innerSL ℝ (g xStar)) xStar) {γ : ℝ} (hγ : 0 < γ) :
    projGradStep P g γ xStar = xStar ↔ xStar ∈ C ∧ IsMinOn f C xStar := by
  constructor
  · intro hfix
    have hxStar : xStar ∈ C := by rw [← hfix]; exact hP.mem _
    refine ⟨hxStar, (isMinOn_iff_forall_inner_grad_nonneg hC hf hxStar hd).mpr fun y hy ↦ ?_⟩
    have hvar := (hP.eq_iff hxStar).mp hfix y hy
    rw [show xStar - γ • g xStar - xStar = -(γ • g xStar) by abel, inner_neg_left,
      real_inner_smul_left] at hvar
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ γ * ⟪g xStar, y - xStar⟫) hγ
  · rintro ⟨hxStar, hmin⟩
    have hvar := (isMinOn_iff_forall_inner_grad_nonneg hC hf hxStar hd).mp hmin
    refine (hP.eq_iff hxStar).mpr fun y hy ↦ ?_
    rw [show xStar - γ • g xStar - xStar = -(γ • g xStar) by abel, inner_neg_left,
      real_inner_smul_left]
    linarith [mul_nonneg hγ.le (hvar y hy)]

/-- Fixed-point optimality characterization at `xStar ∈ C`: for `0 < γ`,
`projGradStep P g γ xStar = xStar ↔ IsMinOn f C xStar`. -/
theorem projGradStep_eq_self_iff_isMinOn {C : Set H} (hC : Convex ℝ C) {P : H → H}
    (hP : IsConvexProj C P) {f : H → ℝ} {g : H → H} (hf : ConvexOn ℝ univ f)
    {xStar : H} (hxStar : xStar ∈ C) (hd : HasFDerivAt f (innerSL ℝ (g xStar)) xStar)
    {γ : ℝ} (hγ : 0 < γ) :
    projGradStep P g γ xStar = xStar ↔ IsMinOn f C xStar := by
  rw [projGradStep_eq_self_iff_mem_and_isMinOn hC hP hf hd hγ]
  exact ⟨And.right, fun h ↦ ⟨hxStar, h⟩⟩

/-- **Baillon–Haddad cocoercivity** for `HasLipschitzGrad L f g` on any real inner product space
(including `L = 0`): `‖g y - g x‖ ^ 2 ≤ L * ⟪g y - g x, y - x⟫`. -/
theorem HasLipschitzGrad.norm_grad_sub_sq_le_mul_inner {L : ℝ} {f : H → ℝ} {g : H → H}
    (hLip : HasLipschitzGrad L f g) (hf : ConvexOn ℝ univ f) (x y : H) :
    ‖g y - g x‖ ^ 2 ≤ L * ⟪g y - g x, y - x⟫ := by
  have hbreg (u v : H) : ‖g v - g u‖ ^ 2 ≤ 2 * L * (f v - f u - ⟪g u, v - u⟫) := by
    let φ : H → ℝ := fun z ↦ f z - ⟪g u, z⟫
    have hφ_lip : HasLipschitzGrad L φ (fun z ↦ g z - g u) := by
      refine ⟨hLip.nonneg, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
      · have hsub := (hLip.hasFDerivAt z).sub (innerSL ℝ (g u)).hasFDerivAt
        rwa [show innerSL ℝ (g z) - innerSL ℝ (g u) = innerSL ℝ (g z - g u) by ext w; simp] at hsub
      · rw [show (g z₁ - g u) - (g z₂ - g u) = g z₁ - g z₂ by abel]; exact hLip.lipschitz z₁ z₂
    have hφ_min : IsMinOn φ univ u := fun z _ ↦ by
      change φ u ≤ φ z
      have htan := hf.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt u) z
      simp only [φ, inner_sub_right] at htan ⊢; linarith
    have hbound := hφ_lip.norm_grad_sq_le_two_mul_sub_of_isMin hφ_min v
    rwa [show φ v - φ u = f v - f u - ⟪g u, v - u⟫ by simp only [φ, inner_sub_right]; ring]
      at hbound
  have h₁ := hbreg x y
  have h₂ := hbreg y x
  rw [norm_sub_rev (g x) (g y)] at h₂
  have hsum : (f y - f x - ⟪g x, y - x⟫) + (f x - f y - ⟪g y, x - y⟫) = ⟪g y - g x, y - x⟫ := by
    rw [← neg_sub y x, inner_neg_right, inner_sub_left]; ring
  have hadd : 2 * ‖g y - g x‖ ^ 2 ≤ 2 * L * ⟪g y - g x, y - x⟫ := by rw [← hsum]; linarith
  linarith

section FejerAnalysis

variable {C : Set H} (hC : Convex ℝ C) {P : H → H} (hP : IsConvexProj C P)
  {L : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L) (hf : ConvexOn ℝ univ f)
  (hLip : HasLipschitzGrad L f g) {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 2 / L)
include hC hP hL hf hLip hγ_pos hγ_lt

/-- **One-step Fejér contraction** for projected gradient descent with step size `0 < γ < 2 / L`:
there exists `c > 0` such that for every `x : H` and every constrained minimizer `xStar ∈ C`,
`‖projGradStep P g γ x - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - c * ‖projGradStep P g γ x - x‖ ^ 2`. -/
theorem exists_fejer_contraction_projGradStep :
    ∃ c > 0, ∀ (x xStar : H), xStar ∈ C → IsMinOn f C xStar →
      ‖projGradStep P g γ x - xStar‖ ^ 2 ≤
        ‖x - xStar‖ ^ 2 - c * ‖projGradStep P g γ x - x‖ ^ 2 := by
  have hγL_lt : γ * L < 2 := (lt_div_iff₀ hL).mp hγ_lt
  let θ : ℝ := 1 - γ * L / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt_one : θ < 1 := by
    have hpos : 0 < γ * L / 2 := by positivity
    dsimp only [θ]; linarith
  have h1_sub_θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt_one
  let c : ℝ := θ / (2 - θ)
  have hc_pos : 0 < c := div_pos hθ_pos (by linarith)
  refine ⟨c, hc_pos, fun x xStar hxStar hmin ↦ ?_⟩
  have hfix : P (xStar - γ • g xStar) = xStar :=
    (projGradStep_eq_self_iff_isMinOn hC hP hf hxStar (hLip.hasFDerivAt xStar) hγ_pos).mpr hmin
  let y₁ : H := x - γ • g x; let y₂ : H := xStar - γ • g xStar
  let xPlus : H := projGradStep P g γ x; let gDiff : H := g x - g xStar
  have hfne : ‖xPlus - xStar‖ ^ 2 + ‖(y₁ - xPlus) - (y₂ - xStar)‖ ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
    simpa only [xPlus, projGradStep_apply, y₁, y₂, hfix] using hP.firmlyNonexpansive y₁ y₂
  have hy_sq : ‖y₁ - y₂‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - (2 * γ * θ / L) * ‖gDiff‖ ^ 2 := by
    rw [show y₁ - y₂ = (x - xStar) - γ • gDiff by dsimp only [y₁, y₂, gDiff]; module,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
    have hdiv : (1 / L) * ‖gDiff‖ ^ 2 ≤ ⟪x - xStar, gDiff⟫ := by
      rw [real_inner_comm, one_div_mul_eq_div]
      exact (div_le_iff₀' hL).mpr (hLip.norm_grad_sub_sq_le_mul_inner hf xStar x)
    have h2γ := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * γ)
    have hcoef :
        2 * γ * (1 / L * ‖gDiff‖ ^ 2) - γ ^ 2 * ‖gDiff‖ ^ 2 = (2 * γ * θ / L) * ‖gDiff‖ ^ 2 := by
      dsimp only [θ]; have hLne : L ≠ 0 := hL.ne'; field_simp
    linarith
  let u : H := (y₁ - xPlus) - (y₂ - xStar); let s : H := xPlus - x
  have hs_bound : ‖s‖ ^ 2 ≤ (1 / θ) * ‖u‖ ^ 2 + (1 / (1 - θ)) * (γ ^ 2 * ‖gDiff‖ ^ 2) := by
    have hnorm_s : ‖s‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, γ • gDiff⟫ + ‖γ • gDiff‖ ^ 2 := by
      rw [show s = -(u + γ • gDiff) by dsimp only [s, u, y₁, y₂, gDiff]; module,
        norm_neg, norm_add_sq_real]
    have hcs :
        2 * ⟪u, γ • gDiff⟫ ≤ ((1 - θ) / θ) * ‖u‖ ^ 2 + (θ / (1 - θ)) * ‖γ • gDiff‖ ^ 2 := by
      have h1 : 2 * ⟪u, γ • gDiff⟫ ≤ 2 * (‖u‖ * ‖γ • gDiff‖) := by
        linarith [real_inner_le_norm u (γ • gDiff)]
      have hprod_pos : 0 < θ * (1 - θ) := mul_pos hθ_pos h1_sub_θ_pos
      have hmul_rhs :
          (((1 - θ) / θ) * ‖u‖ ^ 2 + (θ / (1 - θ)) * ‖γ • gDiff‖ ^ 2) * (θ * (1 - θ)) =
            (1 - θ) ^ 2 * ‖u‖ ^ 2 + θ ^ 2 * ‖γ • gDiff‖ ^ 2 := by
        field_simp [hθ_pos.ne', h1_sub_θ_pos.ne']
      refine le_of_mul_le_mul_right ?_ hprod_pos
      rw [hmul_rhs]
      nlinarith [sq_nonneg ((1 - θ) * ‖u‖ - θ * ‖γ • gDiff‖),
        mul_le_mul_of_nonneg_right h1 hprod_pos.le]
    have h1 : 1 + (1 - θ) / θ = 1 / θ := by field_simp [hθ_pos.ne']; ring
    have h2 : 1 + θ / (1 - θ) = 1 / (1 - θ) := by field_simp [h1_sub_θ_pos.ne']; ring
    have hgnorm : ‖γ • gDiff‖ ^ 2 = γ ^ 2 * ‖gDiff‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
    calc ‖s‖ ^ 2
        ≤ ‖u‖ ^ 2 + (((1 - θ) / θ) * ‖u‖ ^ 2 + (θ / (1 - θ)) * ‖γ • gDiff‖ ^ 2) +
            ‖γ • gDiff‖ ^ 2 := by linarith
      _ = (1 + (1 - θ) / θ) * ‖u‖ ^ 2 + (1 + θ / (1 - θ)) * ‖γ • gDiff‖ ^ 2 := by ring
      _ = (1 / θ) * ‖u‖ ^ 2 + (1 / (1 - θ)) * (γ ^ 2 * ‖gDiff‖ ^ 2) := by rw [h1, h2, hgnorm]
  have hc_u : c * (1 / θ) ≤ 1 := by
    dsimp only [c]; rw [div_mul_eq_mul_div, mul_one_div_cancel hθ_pos.ne', div_le_one (by linarith)]
    linarith
  have hc_g : c * (1 / (1 - θ)) * γ ^ 2 ≤ 2 * γ * θ / L := by
    have h2_sub_pos : 0 < 2 - θ := by linarith
    have hmul_eq1 : (c * (1 / (1 - θ)) * γ ^ 2) * (L * (2 - θ) * (1 - θ)) = γ ^ 2 * L * θ := by
      dsimp only [c]; field_simp [h2_sub_pos.ne', h1_sub_θ_pos.ne']
    have hmul_eq2 : (2 * γ * θ / L) * (L * (2 - θ) * (1 - θ)) = γ ^ 2 * L * θ * (2 - θ) := by
      have hlhs : (2 * γ * θ / L) * (L * (2 - θ) * (1 - θ)) = 2 * γ * θ * (2 - θ) * (1 - θ) := by
        field_simp [hL.ne']
      rw [hlhs, show 1 - θ = γ * L / 2 by dsimp only [θ]; ring]; ring
    refine le_of_mul_le_mul_right ?_ (mul_pos (mul_pos hL h2_sub_pos) h1_sub_θ_pos)
    rw [hmul_eq1, hmul_eq2]
    nlinarith [mul_nonneg (by positivity : 0 ≤ γ ^ 2 * L) hθ_pos.le]
  have hyoung : c * ‖s‖ ^ 2 ≤ ‖u‖ ^ 2 + (2 * γ * θ / L) * ‖gDiff‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hs_bound hc_pos.le, sq_nonneg ‖u‖, sq_nonneg ‖gDiff‖]
  linarith

/-- **Fejér monotonicity of projected gradient iterates** with respect to the constrained minimizer
set `{x ∈ C | IsMinOn f C x}` for any step size `0 < γ < 2 / L`. -/
theorem isFejerMonotone_projGradIter (x₀ : H) :
    Metric.IsFejerMonotone {x ∈ C | IsMinOn f C x} (fun k ↦ (projGradStep P g γ)^[k] x₀) := by
  obtain ⟨c, hc_pos, hstep⟩ := exists_fejer_contraction_projGradStep hC hP hL hf hLip hγ_pos hγ_lt
  rw [Metric.isFejerMonotone_iff]
  rintro xStar ⟨hxStar, hmin⟩ k
  rw [Function.iterate_succ_apply', dist_eq_norm, dist_eq_norm]
  have hsq := hstep ((projGradStep P g γ)^[k] x₀) xStar hxStar hmin
  have hle : ‖projGradStep P g γ ((projGradStep P g γ)^[k] x₀) - xStar‖ ^ 2 ≤
      ‖(projGradStep P g γ)^[k] x₀ - xStar‖ ^ 2 := by
    nlinarith [sq_nonneg ‖projGradStep P g γ ((projGradStep P g γ)^[k] x₀) -
      (projGradStep P g γ)^[k] x₀‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hle)

/-- **Vanishing step residuals** for projected gradient descent: whenever a constrained minimizer
exists in `C` and `0 < γ < 2 / L`, `‖x_{k + 1} - x_k‖ → 0`. -/
theorem tendsto_norm_projGradIter_succ_sub_zero
    (hAttain : ∃ xStar ∈ C, IsMinOn f C xStar) (x₀ : H) :
    Tendsto (fun k ↦ ‖(projGradStep P g γ)^[k + 1] x₀ - (projGradStep P g γ)^[k] x₀‖)
      atTop (𝓝 0) := by
  obtain ⟨c, hc_pos, hstep⟩ := exists_fejer_contraction_projGradStep hC hP hL hf hLip hγ_pos hγ_lt
  obtain ⟨xStar, hxStar, hmin⟩ := hAttain
  let xSeq : ℕ → H := fun k ↦ (projGradStep P g γ)^[k] x₀
  have hqf := quasi_fejer_additive
    (u := fun k ↦ ‖xSeq k - xStar‖ ^ 2)
    (b := fun k ↦ c * ‖xSeq (k + 1) - xSeq k‖ ^ 2)
    (ε := fun _ ↦ (0 : ℝ))
    (fun k ↦ sq_nonneg _) (fun k ↦ mul_nonneg hc_pos.le (sq_nonneg _)) (fun _ ↦ le_rfl)
    (fun k ↦ by
      simpa only [xSeq, Function.iterate_succ_apply', add_zero] using
        hstep (xSeq k) xStar hxStar hmin)
    summable_zero
  have hsq_lim : Tendsto (fun k ↦ ‖xSeq (k + 1) - xSeq k‖ ^ 2) atTop (𝓝 0) := by
    have hdiv := hqf.2.1.div_const c; rw [zero_div] at hdiv
    exact hdiv.congr fun k ↦ by field_simp [hc_pos.ne']
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

end FejerAnalysis

end InnerProduct

section HilbertProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Existence of the convex metric projection**: every nonempty closed convex subset `C` of a
real Hilbert space admits a map `P : H → H` satisfying `IsConvexProj C P`. -/
theorem exists_isConvexProj {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) : ∃ P : H → H, IsConvexProj C P := by
  have hex : ∀ z : H, ∃ p ∈ C, ∀ y ∈ C, ⟪z - p, y - p⟫ ≤ 0 := fun z ↦ by
    obtain ⟨p, hpC, hinf⟩ :=
      exists_norm_eq_iInf_of_complete_convex hC_ne hC_closed.isComplete hC_conv z
    exact ⟨p, hpC, (norm_eq_iInf_iff_real_inner_le_zero hC_conv hpC).mp hinf⟩
  exact ⟨fun z ↦ (hex z).choose, fun z ↦ (hex z).choose_spec⟩

end HilbertProjection

section FiniteDimensionalConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Global iterate convergence of projected gradient descent (Beck Theorem 10.24 / Opial–Fejér)**:
in a finite-dimensional real inner product space, for a convex set `C`, convex projection `P`,
globally convex `L`-smooth function `f` (`0 < L`), and step size `0 < γ < 2 / L`, if `f` attains a
minimum on `C`, then from every `x₀` the iterates `(projGradStep P g γ)^[k] x₀` converge to a
minimizer `xStar ∈ C`. -/
theorem exists_isMinOn_and_tendsto_projGradIter {C : Set H} (hC : Convex ℝ C) {P : H → H}
    (hP : IsConvexProj C P) {L : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hLip : HasLipschitzGrad L f g)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < 2 / L)
    (hAttain : ∃ xStar ∈ C, IsMinOn f C xStar) (x₀ : H) :
    ∃ xStar ∈ C, IsMinOn f C xStar ∧
      Tendsto (fun k ↦ (projGradStep P g γ)^[k] x₀) atTop (𝓝 xStar) := by
  let T : H → H := projGradStep P g γ
  let xSeq : ℕ → H := fun k ↦ T^[k] x₀
  have hfejer := isFejerMonotone_projGradIter hC hP hL hf hLip hγ_pos hγ_lt x₀
  have hres := tendsto_norm_projGradIter_succ_sub_zero hC hP hL hf hLip hγ_pos hγ_lt hAttain x₀
  obtain ⟨xStar₀, hxStar₀, hmin₀⟩ := hAttain
  have hball : ∀ k : ℕ, xSeq k ∈ Metric.closedBall xStar₀ (dist (xSeq 0) xStar₀) := fun k ↦
    Metric.mem_closedBall.mpr (hfejer.dist_le_of_le ⟨hxStar₀, hmin₀⟩ (Nat.zero_le k))
  obtain ⟨xLim, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall xStar₀ (dist (xSeq 0) xStar₀)).tendsto_subseq hball
  have hT_subseq : Tendsto (fun j ↦ T (xSeq (φ j))) atTop (𝓝 (T xLim)) :=
    ((continuous_projGradStep hP hLip.continuous_grad γ).tendsto xLim).comp hφ_lim
  have hres_subseq : Tendsto (fun j ↦ T (xSeq (φ j)) - xSeq (φ j)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (hres.comp hφ_mono.tendsto_atTop).congr fun j ↦ by
      simp [xSeq, T, Function.iterate_succ_apply']
  have hT_lim : Tendsto (fun j ↦ T (xSeq (φ j))) atTop (𝓝 xLim) := by
    have hadd := hres_subseq.add hφ_lim; rw [zero_add] at hadd
    exact hadd.congr fun j ↦ sub_add_cancel _ _
  have ⟨hxLim_mem, hxLim_min⟩ : xLim ∈ C ∧ IsMinOn f C xLim :=
    (projGradStep_eq_self_iff_mem_and_isMinOn hC hP hf (hLip.hasFDerivAt xLim) hγ_pos).mp
      (tendsto_nhds_unique hT_subseq hT_lim)
  obtain ⟨l, -, hl⟩ := hfejer.exists_tendsto_dist ⟨hxLim_mem, hxLim_min⟩
  have hl_zero : l = 0 := tendsto_nhds_unique (hl.comp hφ_mono.tendsto_atTop)
    (tendsto_iff_dist_tendsto_zero.mp hφ_lim)
  rw [hl_zero] at hl
  exact ⟨xLim, hxLim_mem, hxLim_min, tendsto_iff_dist_tendsto_zero.mpr hl⟩

end FiniteDimensionalConvergence

end ProjectedGradient

/-! ### Nontrivial positive and negative separation witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The scaled quadratic `(L / 2) * ‖x‖ ^ 2` (`0 ≤ L`) has `L`-Lipschitz gradient `x ↦ L • x`. -/
theorem hasLipschitzGrad_half_mul_norm_sq {L : ℝ} (hL : 0 ≤ L) :
    HasLipschitzGrad L (fun x : H ↦ (L / 2) * ‖x‖ ^ 2) (fun x : H ↦ L • x) := by
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hmul := ((hasLipschitzGrad_half_norm_sq (E := H)).hasFDerivAt x).const_mul L
    have hfun : (fun z : H ↦ L * (‖z‖ ^ 2 / 2)) = fun z ↦ (L / 2) * ‖z‖ ^ 2 := by ext z; ring
    have hderiv : L • innerSL ℝ (id x) = innerSL ℝ (L • x) := by ext w; simp
    rwa [hfun, hderiv] at hmul
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hL]

/-- The scaled quadratic `(L / 2) * ‖x‖ ^ 2` (`0 ≤ L`) is convex on `Set.univ`. -/
theorem convexOn_half_mul_norm_sq {L : ℝ} (hL : 0 ≤ L) :
    ConvexOn ℝ univ (fun x : H ↦ (L / 2) * ‖x‖ ^ 2) := by
  have hquad : StrongConvexOn (univ : Set H) L (fun x : H ↦ (L / 2) * ‖x‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    simpa only [sub_self] using convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := H))
  exact hquad.convexOn fun r ↦ by positivity

/-- Exact Legendre–Fenchel conjugate of `(L / 2) * ‖x‖ ^ 2` (`0 < L`):
`f⋆(y) = (1 / (2 * L)) * ‖y‖ ^ 2`. -/
theorem fenchelConjugate_half_mul_norm_sq {L : ℝ} (hL : 0 < L) (y : H) :
    fenchelConjugate (innerₗ H) (fun x : H ↦ (((L / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) y =
      (((1 / (2 * L)) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  let x : H := (1 / L) • y
  have hgx : L • x = y := by dsimp only [x]; rw [smul_smul, mul_one_div_cancel hL.ne', one_smul]
  have heq := fenchelConjugate_coe_grad_eq (convexOn_half_mul_norm_sq (H := H) hL.le)
    ((hasLipschitzGrad_half_mul_norm_sq (H := H) hL.le).hasFDerivAt x)
  rw [hgx] at heq; rw [heq]; congr 1
  dsimp only [x]
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hL), mul_pow]
  have hLne : L ≠ 0 := hL.ne'; field_simp; ring

private lemma toReal_fenchelConjugate_half_mul_norm_sq {L : ℝ} (hL : 0 < L) (y : H) :
    (fenchelConjugate (innerₗ H) (fun x : H ↦ (((L / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) y).toReal =
      (1 / (2 * L)) * ‖y‖ ^ 2 := by
  rw [fenchelConjugate_half_mul_norm_sq hL y, EReal.toReal_coe]

/-- Positive sharpness witness: the real Fenchel conjugate of `(L / 2) * ‖x‖ ^ 2` (`0 < L`) is
`(1 / L)`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_toReal_fenchelConjugate_half_mul_norm_sq {L : ℝ} (hL : 0 < L) :
    StrongConvexOn (univ : Set H) (1 / L)
      (fun y : H ↦ (fenchelConjugate (innerₗ H)
        (fun x : H ↦ (((L / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) y).toReal) := by
  have hdom :
      {y : H | fenchelConjugate (innerₗ H) (fun x : H ↦ (((L / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) y ≠ ⊤} =
        univ := by
    ext y
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    rw [fenchelConjugate_half_mul_norm_sq hL y]
    exact EReal.coe_ne_top _
  rw [← hdom]
  exact strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad hL
    (convexOn_half_mul_norm_sq hL.le) (hasLipschitzGrad_half_mul_norm_sq hL.le)

/-- Negative sharpness witness: on any nontrivial real inner product space, the real Fenchel
conjugate of `(L / 2) * ‖x‖ ^ 2` (`0 < L`) is NOT `m`-strongly convex for any `m > 1 / L`. -/
theorem not_strongConvexOn_toReal_fenchelConjugate_half_mul_norm_sq_of_gt [Nontrivial H]
    {L m : ℝ} (hL : 0 < L) (hm : 1 / L < m) :
    ¬ StrongConvexOn (univ : Set H) m
      (fun y : H ↦ (fenchelConjugate (innerₗ H)
        (fun x : H ↦ (((L / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) y).toReal) := by
  intro hsc
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hineq := hsc.2 (mem_univ (0 : H)) (mem_univ v) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [toReal_fenchelConjugate_half_mul_norm_sq hL, smul_zero, zero_add, zero_sub, norm_neg,
    smul_eq_mul, norm_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    at hineq
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have h1 : (1 / (2 * L)) * (1 / 2 * ‖v‖) ^ 2 = (1 / (8 * L)) * ‖v‖ ^ 2 := by ring
  have h2 :
      1 / 2 * ((1 / (2 * L)) * (0 : ℝ) ^ 2) + 1 / 2 * ((1 / (2 * L)) * ‖v‖ ^ 2) -
        1 / 2 * (1 / 2) * (m / 2 * ‖v‖ ^ 2) = (1 / (4 * L) - m / 8) * ‖v‖ ^ 2 := by ring
  rw [h1, h2] at hineq
  have hcoef : 1 / (8 * L) ≤ 1 / (4 * L) - m / 8 := le_of_mul_le_mul_right hineq hv_sq
  have hLne : L ≠ 0 := hL.ne'
  have heq : 8 * (1 / (4 * L) - 1 / (8 * L)) = 1 / L := by field_simp; ring
  linarith

/-- Positive witness for `TauCeti.IsConvexProj`: `id` is the convex projection onto `Set.univ`. -/
theorem isConvexProj_univ : IsConvexProj (univ : Set H) id := fun z ↦ by simp

/-- Negative witness for `TauCeti.IsConvexProj`: on a nontrivial real inner product space, `id`
is not a convex projection onto `{0}`. -/
theorem not_isConvexProj_singleton_zero_id [Nontrivial H] :
    ¬ IsConvexProj ({0} : Set H) id := fun h ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact hv (mem_singleton_iff.mp (h.mem v))

/-- Closed-form iterates of unconstrained gradient descent on `f(x) = (L / 2) * ‖x‖ ^ 2`:
`(projGradStep id (fun x ↦ L • x) γ)^[k] x₀ = (1 - γ * L) ^ k • x₀`. -/
theorem projGradStep_id_smul_iterate (L γ : ℝ) (x₀ : H) (k : ℕ) :
    (projGradStep id (fun x : H ↦ L • x) γ)^[k] x₀ = (1 - γ * L) ^ k • x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, projGradStep_apply, id_eq, smul_smul, smul_smul]
    calc (1 - γ * L) ^ k • x₀ - (γ * L * (1 - γ * L) ^ k) • x₀
        = ((1 - γ * L) ^ k - γ * L * (1 - γ * L) ^ k) • x₀ := (sub_smul _ _ x₀).symm
      _ = (1 - γ * L) ^ (k + 1) • x₀ := by congr 1; ring

/-- Convergence witness for projected gradient descent on `f(x) = (L / 2) * ‖x‖ ^ 2` (`0 < L`) with
step size `γ = 1 / L`: iterates converge to `0` from every `x₀`. -/
theorem tendsto_projGradIter_half_mul_norm_sq_inv {L : ℝ} (hL : 0 < L) (x₀ : H) :
    Tendsto (fun k ↦ (projGradStep id (fun x : H ↦ L • x) (1 / L))^[k] x₀) atTop (𝓝 0) := by
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_
  rw [projGradStep_id_smul_iterate, one_div_mul_cancel hL.ne', sub_self,
    zero_pow (Nat.one_le_iff_ne_zero.mp hk), zero_smul]

/-- Divergence witness for projected gradient descent on `f(x) = (L / 2) * ‖x‖ ^ 2` (`0 < L`) with
oversized step size `γ = 3 / L`: whenever `x₀ ≠ 0`, the iterates diverge (have no limit). -/
theorem not_exists_tendsto_projGradIter_half_mul_norm_sq_three_div {L : ℝ} (hL : 0 < L)
    {x₀ : H} (hx₀ : x₀ ≠ 0) :
    ¬ ∃ xLim : H,
      Tendsto (fun k ↦ (projGradStep id (fun x : H ↦ L • x) (3 / L))^[k] x₀) atTop (𝓝 xLim) := by
  rintro ⟨xLim, hlim⟩
  have hnorm_eq : ∀ k : ℕ,
      ‖(projGradStep id (fun x : H ↦ L • x) (3 / L))^[k] x₀‖ = (2 : ℝ) ^ k * ‖x₀‖ := fun k ↦ by
    rw [projGradStep_id_smul_iterate, show 1 - (3 / L) * L = -2 by field_simp [hL.ne']; ring,
      norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_of_pos two_pos]
  have hdiv_lim : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop (𝓝 (‖xLim‖ / ‖x₀‖)) :=
    ((hlim.norm.congr hnorm_eq).div_const ‖x₀‖).congr fun k ↦
      mul_div_cancel_right₀ _ (norm_pos_iff.mpr hx₀).ne'
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    (‖xLim‖ / ‖x₀‖) hdiv_lim

/-- Unit-smoothness (`L = 1`) convergence witness for `f(x) = (1 / 2) * ‖x‖ ^ 2` with `γ = 1`. -/
theorem tendsto_projGradIter_half_norm_sq_one (x₀ : H) :
    Tendsto (fun k ↦ (projGradStep id (fun x : H ↦ x) 1)^[k] x₀) atTop (𝓝 0) := by
  simpa only [one_div_one, one_smul] using
    tendsto_projGradIter_half_mul_norm_sq_inv (H := H) (L := 1) zero_lt_one x₀

/-- Unit-smoothness (`L = 1`) divergence witness for `f(x) = (1 / 2) * ‖x‖ ^ 2` with `γ = 3` and
`x₀ ≠ 0`. -/
theorem not_exists_tendsto_projGradIter_half_norm_sq_three {x₀ : H} (hx₀ : x₀ ≠ 0) :
    ¬ ∃ xLim : H,
      Tendsto (fun k ↦ (projGradStep id (fun x : H ↦ x) 3)^[k] x₀) atTop (𝓝 xLim) := by
  simpa only [div_one, one_smul] using
    not_exists_tendsto_projGradIter_half_mul_norm_sq_three_div (H := H) (L := 1) zero_lt_one hx₀

end Witnesses

end TauCeti

end
