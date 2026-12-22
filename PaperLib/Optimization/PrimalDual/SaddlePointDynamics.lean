/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Control.ProjectedLaSalle
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Global Saddle Points and Continuous-Time Primal-Dual Saddle-Point Dynamics

Global min-max saddle points, global (strict) convex-concavity, first-order optimality
characterizations, and global asymptotic convergence of continuous-time gradient descent-ascent
saddle-point dynamics on real inner product spaces.

## Main declarations

* **Saddle points & convex-concavity**: `Optimization.IsGlobalSaddlePoint`,
  `Optimization.isGlobalSaddlePoint_def`, `Optimization.isGlobalSaddlePoint_iff`,
  `Optimization.IsConvexConcave`, `Optimization.isConvexConcave_def`,
  `Optimization.isConvexConcave_iff`, `Optimization.IsStrictlyConvexConcave`,
  `Optimization.isStrictlyConvexConcave_def`, `Optimization.isStrictlyConvexConcave_iff`.
* **First-order characterizations**:
  `Optimization.hasGradientAt_fst_eq_zero_of_isGlobalSaddlePoint`,
  `Optimization.hasGradientAt_snd_eq_zero_of_isGlobalSaddlePoint`,
  `Optimization.isGlobalSaddlePoint_of_hasGradientAt`,
  `Optimization.isGlobalSaddlePoint_iff_hasGradientAt`.
* **Saddle-point dynamics convergence**: `Optimization.tendsto_saddlePointDynamics`.
* **Concrete witnesses**: `Optimization.bilinearQuadraticSaddlePoint_witness`,
  `Optimization.not_tendsto_saddlePointDynamics_without_strictness`.

## References

* Zehui Lu, Shaoshuai Mou, *Distributed Optimization under Edge Agreements: A Continuous-Time
  Algorithm*, arXiv:2305.17240 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Optimization

section Definitions

variable {E₁ : Type*} {E₂ : Type*}

/-- A point `(xStar, yStar) ∈ E₁ × E₂` is a *global min-max saddle point* of `F : E₁ → E₂ → ℝ`
if `F xStar y ≤ F xStar yStar ≤ F x yStar` for all `x ∈ E₁` and `y ∈ E₂`. -/
@[expose] def IsGlobalSaddlePoint (F : E₁ → E₂ → ℝ) (xStar : E₁) (yStar : E₂) : Prop :=
  (∀ y : E₂, F xStar y ≤ F xStar yStar) ∧ (∀ x : E₁, F xStar yStar ≤ F x yStar)

lemma isGlobalSaddlePoint_def (F : E₁ → E₂ → ℝ) (xStar : E₁) (yStar : E₂) :
    IsGlobalSaddlePoint F xStar yStar =
      ((∀ y : E₂, F xStar y ≤ F xStar yStar) ∧ (∀ x : E₁, F xStar yStar ≤ F x yStar)) := rfl

@[simp, grind =]
lemma isGlobalSaddlePoint_iff {F : E₁ → E₂ → ℝ} {xStar : E₁} {yStar : E₂} :
    IsGlobalSaddlePoint F xStar yStar ↔
      (∀ y : E₂, F xStar y ≤ F xStar yStar) ∧ (∀ x : E₁, F xStar yStar ≤ F x yStar) := Iff.rfl

/-- A bivariate functional `F : E₁ → E₂ → ℝ` is *globally convex-concave* if `x ↦ F x y` is
convex on `E₁` for every `y ∈ E₂` and `y ↦ F x y` is concave on `E₂` for every `x ∈ E₁`. -/
@[expose] def IsConvexConcave [AddCommMonoid E₁] [Module ℝ E₁] [AddCommMonoid E₂] [Module ℝ E₂]
    (F : E₁ → E₂ → ℝ) : Prop :=
  (∀ y : E₂, ConvexOn ℝ univ (fun x ↦ F x y)) ∧ (∀ x : E₁, ConcaveOn ℝ univ (fun y ↦ F x y))

lemma isConvexConcave_def [AddCommMonoid E₁] [Module ℝ E₁] [AddCommMonoid E₂] [Module ℝ E₂]
    (F : E₁ → E₂ → ℝ) :
    IsConvexConcave F =
      ((∀ y : E₂, ConvexOn ℝ univ (fun x ↦ F x y)) ∧
        (∀ x : E₁, ConcaveOn ℝ univ (fun y ↦ F x y))) := rfl

@[simp, grind =]
lemma isConvexConcave_iff [AddCommMonoid E₁] [Module ℝ E₁] [AddCommMonoid E₂] [Module ℝ E₂]
    {F : E₁ → E₂ → ℝ} :
    IsConvexConcave F ↔
      (∀ y : E₂, ConvexOn ℝ univ (fun x ↦ F x y)) ∧
        (∀ x : E₁, ConcaveOn ℝ univ (fun y ↦ F x y)) := Iff.rfl

/-- A bivariate functional `F : E₁ → E₂ → ℝ` is *globally strictly convex-concave* if it is
globally convex-concave and either `x ↦ F x y` is strictly convex for all `y ∈ E₂` or
`y ↦ F x y` is strictly concave for all `x ∈ E₁`. -/
@[expose] def IsStrictlyConvexConcave [AddCommMonoid E₁] [Module ℝ E₁] [AddCommMonoid E₂]
    [Module ℝ E₂] (F : E₁ → E₂ → ℝ) : Prop :=
  IsConvexConcave F ∧
    ((∀ y : E₂, StrictConvexOn ℝ univ (fun x ↦ F x y)) ∨
      (∀ x : E₁, StrictConcaveOn ℝ univ (fun y ↦ F x y)))

lemma isStrictlyConvexConcave_def [AddCommMonoid E₁] [Module ℝ E₁] [AddCommMonoid E₂] [Module ℝ E₂]
    (F : E₁ → E₂ → ℝ) :
    IsStrictlyConvexConcave F =
      (IsConvexConcave F ∧
        ((∀ y : E₂, StrictConvexOn ℝ univ (fun x ↦ F x y)) ∨
          (∀ x : E₁, StrictConcaveOn ℝ univ (fun y ↦ F x y)))) := rfl

@[simp, grind =]
lemma isStrictlyConvexConcave_iff [AddCommMonoid E₁] [Module ℝ E₁] [AddCommMonoid E₂] [Module ℝ E₂]
    {F : E₁ → E₂ → ℝ} :
    IsStrictlyConvexConcave F ↔
      IsConvexConcave F ∧
        ((∀ y : E₂, StrictConvexOn ℝ univ (fun x ↦ F x y)) ∨
          (∀ x : E₁, StrictConcaveOn ℝ univ (fun y ↦ F x y))) := Iff.rfl

theorem IsStrictlyConvexConcave.isConvexConcave
    [AddCommMonoid E₁] [Module ℝ E₁] [AddCommMonoid E₂] [Module ℝ E₂]
    {F : E₁ → E₂ → ℝ} (hF : IsStrictlyConvexConcave F) : IsConvexConcave F :=
  hF.1

end Definitions

section FirstOrder

variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

private lemma hasGradientAt_neg {f : E₂ → ℝ} {g x : E₂} (hg : HasGradientAt f g x) :
    HasGradientAt (-f) (-g) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (by simpa [map_neg] using (hasGradientAt_iff_hasFDerivAt_innerSL.mp hg).neg)

private lemma hasDerivAt_directional_of_hasGradientAt {f : E₁ → ℝ} {g x v : E₁}
    (hg : HasGradientAt f g x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) ⟪g, v⟫_ℝ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfd : HasFDerivAt f (innerSL ℝ g) (x + (0 : ℝ) • v) := by
    simpa using hasGradientAt_iff_hasFDerivAt_innerSL.mp hg
  exact hfd.comp_hasDerivAt 0 hline

private lemma nonneg_inner_of_isMin_of_hasGradientAt {f : E₁ → ℝ} {g x : E₁}
    (hmin : ∀ y : E₁, f x ≤ f y) (hg : HasGradientAt f g x) (v : E₁) :
    0 ≤ ⟪g, v⟫_ℝ := by
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, v⟫_ℝ) := by
    simpa using (hasDerivAt_directional_of_hasGradientAt hg).tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) ≤ t⁻¹ • (f (x + t • v) - f x) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (hmin (x + t • v)))
  exact ge_of_tendsto htend hbound

private lemma le_add_inner_of_convexOn_of_hasGradientAt {f : E₁ → ℝ} {g x : E₁}
    (hf : ConvexOn ℝ univ f) (hg : HasGradientAt f g x) (y : E₁) :
    f x + ⟪g, y - x⟫_ℝ ≤ f y := by
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • (y - x)) - f x))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, y - x⟫_ℝ) := by
    simpa using (hasDerivAt_directional_of_hasGradientAt hg).tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (f (x + t • (y - x)) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    have hconv : f ((1 - t) • x + t • y) ≤ (1 - t) • f x + t • f y :=
      hf.2 trivial trivial (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
    rw [smul_eq_mul, inv_mul_le_iff₀ ht.1]
    linarith
  linarith [le_of_tendsto htend hbound]

private lemma strict_lt_add_inner_of_strictConvexOn_of_hasGradientAt {f : E₁ → ℝ} {g x y : E₁}
    (hf : StrictConvexOn ℝ univ f) (hg : HasGradientAt f g x) (hyx : y ≠ x) :
    f x + ⟪g, y - x⟫_ℝ < f y := by
  have htan : f x + ⟪g, ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) - x⟫_ℝ ≤
      f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) :=
    le_add_inner_of_convexOn_of_hasGradientAt hf.convexOn hg _
  have hsub : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) - x = (1 / 2 : ℝ) • (y - x) := by module
  have hstrict : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) < (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f y :=
    hf.2 trivial trivial hyx.symm (by norm_num) (by norm_num) (by norm_num)
  rw [hsub, inner_smul_right] at htan
  linarith

private lemma add_inner_le_of_concaveOn_of_hasGradientAt {f : E₂ → ℝ} {g x : E₂}
    (hf : ConcaveOn ℝ univ f) (hg : HasGradientAt f g x) (y : E₂) :
    f y ≤ f x + ⟪g, y - x⟫_ℝ := by
  have h := le_add_inner_of_convexOn_of_hasGradientAt hf.neg (hasGradientAt_neg hg) y
  dsimp only [Pi.neg_apply] at h
  rw [inner_neg_left] at h
  linarith

private lemma add_inner_lt_of_strictConcaveOn_of_hasGradientAt {f : E₂ → ℝ} {g x y : E₂}
    (hf : StrictConcaveOn ℝ univ f) (hg : HasGradientAt f g x) (hyx : y ≠ x) :
    f y < f x + ⟪g, y - x⟫_ℝ := by
  have h := strict_lt_add_inner_of_strictConvexOn_of_hasGradientAt hf.neg (hasGradientAt_neg hg) hyx
  dsimp only [Pi.neg_apply] at h
  rw [inner_neg_left] at h
  linarith

omit [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] in
/-- At any global saddle point `(xStar, yStar)` of `F`, any primal gradient of `x ↦ F x yStar`
at `xStar` vanishes. -/
theorem hasGradientAt_fst_eq_zero_of_isGlobalSaddlePoint {F : E₁ → E₂ → ℝ}
    {xStar : E₁} {yStar : E₂} (hsaddle : IsGlobalSaddlePoint F xStar yStar) {g₁ : E₁}
    (hg₁ : HasGradientAt (fun x ↦ F x yStar) g₁ xStar) : g₁ = 0 := by
  have hpos := nonneg_inner_of_isMin_of_hasGradientAt hsaddle.2 hg₁ g₁
  have hneg := nonneg_inner_of_isMin_of_hasGradientAt hsaddle.2 hg₁ (-g₁)
  rw [inner_neg_right] at hneg
  exact inner_self_eq_zero.mp (le_antisymm (neg_nonneg.mp hneg) hpos)

omit [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁] in
/-- At any global saddle point `(xStar, yStar)` of `F`, any dual gradient of `y ↦ F xStar y`
at `yStar` vanishes. -/
theorem hasGradientAt_snd_eq_zero_of_isGlobalSaddlePoint {F : E₁ → E₂ → ℝ}
    {xStar : E₁} {yStar : E₂} (hsaddle : IsGlobalSaddlePoint F xStar yStar) {g₂ : E₂}
    (hg₂ : HasGradientAt (fun y ↦ F xStar y) g₂ yStar) : g₂ = 0 := by
  have hmin : ∀ y : E₂, (-fun v ↦ F xStar v) yStar ≤ (-fun v ↦ F xStar v) y := fun y ↦
    neg_le_neg (hsaddle.1 y)
  have hpos := nonneg_inner_of_isMin_of_hasGradientAt hmin (hasGradientAt_neg hg₂) g₂
  have hneg := nonneg_inner_of_isMin_of_hasGradientAt hmin (hasGradientAt_neg hg₂) (-g₂)
  rw [inner_neg_left] at hpos
  rw [inner_neg_right, inner_neg_left, neg_neg] at hneg
  exact inner_self_eq_zero.mp (le_antisymm (neg_nonneg.mp hpos) hneg)

/-- Under global convex-concavity, vanishing primal and dual gradients at `(xStar, yStar)` imply
that `(xStar, yStar)` is a global saddle point. -/
theorem isGlobalSaddlePoint_of_hasGradientAt {F : E₁ → E₂ → ℝ} (hcc : IsConvexConcave F)
    {xStar : E₁} {yStar : E₂}
    (hg₁ : HasGradientAt (fun x ↦ F x yStar) 0 xStar)
    (hg₂ : HasGradientAt (fun y ↦ F xStar y) 0 yStar) :
    IsGlobalSaddlePoint F xStar yStar := by
  refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · have h := add_inner_le_of_concaveOn_of_hasGradientAt (hcc.2 xStar) hg₂ y
    simpa using h
  · have h := le_add_inner_of_convexOn_of_hasGradientAt (hcc.1 yStar) hg₁ x
    simpa using h

/-- Under global convex-concavity, `(xStar, yStar)` is a global saddle point if and only if the
primal and dual partial gradients both vanish at `(xStar, yStar)`. -/
theorem isGlobalSaddlePoint_iff_hasGradientAt {F : E₁ → E₂ → ℝ} (hcc : IsConvexConcave F)
    {xStar : E₁} {yStar : E₂} {g₁ : E₁} {g₂ : E₂}
    (hg₁ : HasGradientAt (fun x ↦ F x yStar) g₁ xStar)
    (hg₂ : HasGradientAt (fun y ↦ F xStar y) g₂ yStar) :
    IsGlobalSaddlePoint F xStar yStar ↔ g₁ = 0 ∧ g₂ = 0 := by
  refine ⟨fun hs ↦ ⟨hasGradientAt_fst_eq_zero_of_isGlobalSaddlePoint hs hg₁,
      hasGradientAt_snd_eq_zero_of_isGlobalSaddlePoint hs hg₂⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact isGlobalSaddlePoint_of_hasGradientAt hcc hg₁ hg₂

end FirstOrder

section Dynamics

variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

private def saddleField (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂)
    (z : WithLp 2 (E₁ × E₂)) : WithLp 2 (E₁ × E₂) :=
  WithLp.toLp 2 (-gx z.fst z.snd, gy z.fst z.snd)

private def saddleDissipation (F : E₁ → E₂ → ℝ) (xStar : E₁) (yStar : E₂)
    (z : WithLp 2 (E₁ × E₂)) : ℝ :=
  (F xStar yStar - F xStar z.snd) + (F z.fst yStar - F xStar yStar)

private lemma inner_saddleField_le_neg_saddleDissipation {F : E₁ → E₂ → ℝ}
    {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} (hcc : IsConvexConcave F)
    (hgx : ∀ x y, HasGradientAt (fun u ↦ F u y) (gx x y) x)
    (hgy : ∀ x y, HasGradientAt (fun v ↦ F x v) (gy x y) y)
    (xStar : E₁) (yStar : E₂) (z : WithLp 2 (E₁ × E₂)) :
    ⟪z - WithLp.toLp 2 (xStar, yStar), saddleField gx gy z⟫_ℝ ≤
      -saddleDissipation F xStar yStar z := by
  have h1 : F z.fst z.snd + ⟪gx z.fst z.snd, xStar - z.fst⟫_ℝ ≤ F xStar z.snd :=
    le_add_inner_of_convexOn_of_hasGradientAt (hcc.1 z.snd) (hgx z.fst z.snd) xStar
  have h2 : F z.fst yStar ≤ F z.fst z.snd + ⟪gy z.fst z.snd, yStar - z.snd⟫_ℝ :=
    add_inner_le_of_concaveOn_of_hasGradientAt (hcc.2 z.fst) (hgy z.fst z.snd) yStar
  have hinner :
      ⟪z - WithLp.toLp 2 (xStar, yStar), saddleField gx gy z⟫_ℝ =
        ⟪gx z.fst z.snd, xStar - z.fst⟫_ℝ + ⟪gy z.fst z.snd, z.snd - yStar⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_toLp, saddleField, Prod.fst_sub, Prod.snd_sub]
    rw [inner_neg_right]
    change -⟪z.fst - xStar, gx z.fst z.snd⟫_ℝ + ⟪z.snd - yStar, gy z.fst z.snd⟫_ℝ =
      ⟪gx z.fst z.snd, xStar - z.fst⟫_ℝ + ⟪gy z.fst z.snd, z.snd - yStar⟫_ℝ
    rw [real_inner_comm (gx z.fst z.snd) (z.fst - xStar), ← inner_neg_right, neg_sub,
      real_inner_comm (gy z.fst z.snd) (z.snd - yStar)]
  have h2' : ⟪gy z.fst z.snd, z.snd - yStar⟫_ℝ ≤ F z.fst z.snd - F z.fst yStar := by
    have : ⟪gy z.fst z.snd, z.snd - yStar⟫_ℝ = -⟪gy z.fst z.snd, yStar - z.snd⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  rw [hinner]
  dsimp [saddleDissipation]
  linarith

/-- **Global asymptotic convergence of continuous-time saddle-point dynamics**: on proper real
inner product spaces `E₁, E₂`, if `F : E₁ → E₂ → ℝ` is continuous and globally strictly
convex-concave with continuous partial gradients `gx, gy` and at least one global saddle point,
then every trajectory `(x(t), y(t))` of `ẋ = -gx(x, y)`, `ẏ = gy(x, y)` on `[0, ∞)` converges
as `t → +∞` to a global saddle point `(xStar, yStar)` of `F`. -/
theorem tendsto_saddlePointDynamics [ProperSpace E₁] [ProperSpace E₂]
    {F : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hF : Continuous (Function.uncurry F))
    (hstrict : IsStrictlyConvexConcave F)
    (hgx_cont : Continuous (Function.uncurry gx))
    (hgy_cont : Continuous (Function.uncurry gy))
    (hgx : ∀ x y, HasGradientAt (fun u ↦ F u y) (gx x y) x)
    (hgy : ∀ x y, HasGradientAt (fun v ↦ F x v) (gy x y) y)
    (hex : ∃ x0 y0, IsGlobalSaddlePoint F x0 y0)
    {x : ℝ → E₁} {y : ℝ → E₂}
    (hx_deriv : ∀ t ≥ 0, HasDerivAt x (-gx (x t) (y t)) t)
    (hy_deriv : ∀ t ≥ 0, HasDerivAt y (gy (x t) (y t)) t) :
    ∃ xStar : E₁, ∃ yStar : E₂, IsGlobalSaddlePoint F xStar yStar ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto y atTop (𝓝 yStar) := by
  obtain ⟨x0, y0, hs0⟩ := hex
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  have : ProperSpace (WithLp 2 (E₁ × E₂)) := by
    refine ⟨fun z0 r ↦ ?_⟩
    have hsub : e '' Metric.closedBall z0 r ⊆
        Metric.closedBall (e z0) (‖(e : WithLp 2 (E₁ × E₂) →L[ℝ] E₁ × E₂)‖ * max r 0) := by
      rintro _ ⟨w, hw, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
      rw [← map_sub]
      exact (e.toContinuousLinearMap.le_opNorm (w - z0)).trans
        (mul_le_mul_of_nonneg_left (hw.trans (le_max_left r 0)) (norm_nonneg _))
    have hcomp : IsCompact (e '' Metric.closedBall z0 r) :=
      (isCompact_closedBall _ _).of_isClosed_subset
        (e.toHomeomorph.isClosedMap _ Metric.isClosed_closedBall) hsub
    simpa [Set.preimage_image_eq _ e.injective] using
      e.toHomeomorph.isProperMap.isCompact_preimage hcomp
  let z : ℝ → WithLp 2 (E₁ × E₂) := fun t ↦ WithLp.toLp 2 (x t, y t)
  have hfield_cont : Continuous (saddleField gx gy) := by
    have h1 : Continuous (fun w : WithLp 2 (E₁ × E₂) ↦ -gx (e w).1 (e w).2) :=
      (hgx_cont.comp ((continuous_fst.comp e.continuous).prodMk
        (continuous_snd.comp e.continuous))).neg
    have h2 : Continuous (fun w : WithLp 2 (E₁ × E₂) ↦ gy (e w).1 (e w).2) :=
      hgy_cont.comp ((continuous_fst.comp e.continuous).prodMk
        (continuous_snd.comp e.continuous))
    exact e.symm.continuous.comp (h1.prodMk h2)
  have hz_deriv : ∀ t ≥ 0, HasDerivAt z (saddleField gx gy (z t)) t := fun t ht ↦
    e.symm.hasFDerivAt.comp_hasDerivAt t ((hx_deriv t ht).prodMk (hy_deriv t ht))
  have hdiss_cont : Continuous (saddleDissipation F x0 y0) := by
    have h1 : Continuous (fun w : WithLp 2 (E₁ × E₂) ↦ F x0 (e w).2) :=
      hF.comp (continuous_const.prodMk (continuous_snd.comp e.continuous))
    have h2 : Continuous (fun w : WithLp 2 (E₁ × E₂) ↦ F (e w).1 y0) :=
      hF.comp ((continuous_fst.comp e.continuous).prodMk continuous_const)
    exact (continuous_const.sub h1).add (h2.sub continuous_const)
  have hdiss_nonneg : ∀ w, 0 ≤ saddleDissipation F x0 y0 w := fun w ↦ by
    dsimp [saddleDissipation]
    linarith [hs0.1 w.snd, hs0.2 w.fst]
  have hdiss_le : ∀ w,
      ⟪w - WithLp.toLp 2 (x0, y0), saddleField gx gy w⟫_ℝ ≤ -saddleDissipation F x0 y0 w :=
    inner_saddleField_le_neg_saddleDissipation hstrict.1 hgx hgy x0 y0
  have hlyap : ∀ zBar : WithLp 2 (E₁ × E₂), saddleField gx gy zBar = 0 →
      ∀ w, ⟪w - zBar, saddleField gx gy w⟫_ℝ ≤ 0 := by
    intro zBar hzBar w
    have hcomp : -gx zBar.fst zBar.snd = 0 ∧ gy zBar.fst zBar.snd = 0 := by
      have := congrArg WithLp.ofLp hzBar
      simpa [saddleField] using this
    have hsBar : IsGlobalSaddlePoint F zBar.fst zBar.snd :=
      isGlobalSaddlePoint_of_hasGradientAt hstrict.1
        (by simpa [neg_eq_zero.mp hcomp.1] using hgx zBar.fst zBar.snd)
        (by simpa [hcomp.2] using hgy zBar.fst zBar.snd)
    have h1 := inner_saddleField_le_neg_saddleDissipation hstrict.1 hgx hgy
      zBar.fst zBar.snd w
    have h2 : 0 ≤ saddleDissipation F zBar.fst zBar.snd w := by
      dsimp [saddleDissipation]
      linarith [hsBar.1 w.snd, hsBar.2 w.fst]
    have hzBar_eq : WithLp.toLp 2 (zBar.fst, zBar.snd) = zBar := rfl
    rw [hzBar_eq] at h1
    linarith
  have heq_zero : ∀ z_tilde : ℝ → WithLp 2 (E₁ × E₂),
      (∀ t ≥ 0, HasDerivAt z_tilde (saddleField gx gy (z_tilde t)) t) →
      (∀ t ≥ 0, saddleDissipation F x0 y0 (z_tilde t) = 0) →
      saddleField gx gy (z_tilde 0) = 0 := by
    intro z_tilde hzt hWt
    let xt : ℝ → E₁ := fun t ↦ (z_tilde t).fst
    let yt : ℝ → E₂ := fun t ↦ (z_tilde t).snd
    have hxt_deriv : ∀ t ≥ 0, HasDerivAt xt (-gx (xt t) (yt t)) t := fun t ht ↦
      (ContinuousLinearMap.fst ℝ E₁ E₂ ∘L e.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t
        (hzt t ht)
    have hyt_deriv : ∀ t ≥ 0, HasDerivAt yt (gy (xt t) (yt t)) t := fun t ht ↦
      (ContinuousLinearMap.snd ℝ E₁ E₂ ∘L e.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t
        (hzt t ht)
    have hF_eq : ∀ t ≥ 0, F x0 (yt t) = F x0 y0 ∧ F (xt t) y0 = F x0 y0 := by
      intro t ht
      have h0 := hWt t ht
      dsimp [saddleDissipation] at h0
      have h1 := hs0.1 (yt t)
      have h2 := hs0.2 (xt t)
      constructor <;> linarith
    rcases hstrict.2 with hstrict_x | hstrict_y
    · have hxt_eq : ∀ t ≥ 0, xt t = x0 := by
        intro t ht
        by_contra hne
        have hg0 : gx x0 y0 = 0 :=
          hasGradientAt_fst_eq_zero_of_isGlobalSaddlePoint hs0 (hgx x0 y0)
        have hlt := strict_lt_add_inner_of_strictConvexOn_of_hasGradientAt
          (hstrict_x y0) (hgx x0 y0) hne
        rw [hg0, inner_zero_left, add_zero, (hF_eq t ht).2] at hlt
        exact lt_irrefl _ hlt
      have hgx_pos : ∀ t > 0, gx x0 (yt t) = 0 := by
        intro t ht
        have hd1 : HasDerivAt xt (-gx x0 (yt t)) t := by
          simpa [hxt_eq t ht.le] using hxt_deriv t ht.le
        have hd2 : HasDerivAt (fun _ : ℝ ↦ x0) 0 t := hasDerivAt_const t x0
        have heq_on : Set.EqOn xt (fun _ : ℝ ↦ x0) (Ioi 0) := fun s hs ↦ hxt_eq s hs.le
        have hder_eq : -gx x0 (yt t) = 0 :=
          (hd1.congr_of_eventuallyEq
            (heq_on.eventuallyEq_of_mem (Ioi_mem_nhds ht)).symm).unique hd2
        exact neg_eq_zero.mp hder_eq
      have hgx0 : gx x0 (yt 0) = 0 := by
        have hcont_yt : ContinuousAt yt 0 := (hyt_deriv 0 le_rfl).continuousAt
        have hcont_g : ContinuousAt (fun t ↦ gx x0 (yt t)) 0 :=
          hgx_cont.continuousAt.comp (continuousAt_const.prodMk hcont_yt)
        have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), gx x0 (yt t) = 0 := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact hgx_pos t ht
        exact tendsto_nhds_unique hcont_g.continuousWithinAt
          (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
      have hs_lim : IsGlobalSaddlePoint F x0 (yt 0) := by
        refine ⟨fun v ↦ ?_, fun u ↦ ?_⟩
        · rw [(hF_eq 0 le_rfl).1]
          exact hs0.1 v
        · have h := le_add_inner_of_convexOn_of_hasGradientAt (hstrict.1.1 (yt 0))
            (by simpa [hgx0] using hgx x0 (yt 0)) u
          simpa using h
      have hgy0 : gy x0 (yt 0) = 0 :=
        hasGradientAt_snd_eq_zero_of_isGlobalSaddlePoint hs_lim (hgy x0 (yt 0))
      apply WithLp.ofLp_injective
      change (-gx (xt 0) (yt 0), gy (xt 0) (yt 0)) = (0, 0)
      rw [hxt_eq 0 le_rfl, hgx0, hgy0, neg_zero]
    · have hyt_eq : ∀ t ≥ 0, yt t = y0 := by
        intro t ht
        by_contra hne
        have hg0 : gy x0 y0 = 0 :=
          hasGradientAt_snd_eq_zero_of_isGlobalSaddlePoint hs0 (hgy x0 y0)
        have hlt := add_inner_lt_of_strictConcaveOn_of_hasGradientAt
          (hstrict_y x0) (hgy x0 y0) hne
        rw [hg0, inner_zero_left, add_zero, (hF_eq t ht).1] at hlt
        exact lt_irrefl _ hlt
      have hgy_pos : ∀ t > 0, gy (xt t) y0 = 0 := by
        intro t ht
        have hd1 : HasDerivAt yt (gy (xt t) y0) t := by
          simpa [hyt_eq t ht.le] using hyt_deriv t ht.le
        have hd2 : HasDerivAt (fun _ : ℝ ↦ y0) 0 t := hasDerivAt_const t y0
        have heq_on : Set.EqOn yt (fun _ : ℝ ↦ y0) (Ioi 0) := fun s hs ↦ hyt_eq s hs.le
        exact (hd1.congr_of_eventuallyEq
          (heq_on.eventuallyEq_of_mem (Ioi_mem_nhds ht)).symm).unique hd2
      have hgy0 : gy (xt 0) y0 = 0 := by
        have hcont_xt : ContinuousAt xt 0 := (hxt_deriv 0 le_rfl).continuousAt
        have hcont_g : ContinuousAt (fun t ↦ gy (xt t) y0) 0 :=
          hgy_cont.continuousAt.comp (hcont_xt.prodMk continuousAt_const)
        have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), gy (xt t) y0 = 0 := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact hgy_pos t ht
        exact tendsto_nhds_unique hcont_g.continuousWithinAt
          (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
      have hs_lim : IsGlobalSaddlePoint F (xt 0) y0 := by
        refine ⟨fun v ↦ ?_, fun u ↦ ?_⟩
        · have h := add_inner_le_of_concaveOn_of_hasGradientAt (hstrict.1.2 (xt 0))
            (by simpa [hgy0] using hgy (xt 0) y0) v
          simpa using h
        · rw [(hF_eq 0 le_rfl).2]
          exact hs0.2 u
      have hgx0 : gx (xt 0) y0 = 0 :=
        hasGradientAt_fst_eq_zero_of_isGlobalSaddlePoint hs_lim (hgx (xt 0) y0)
      apply WithLp.ofLp_injective
      change (-gx (xt 0) (yt 0), gy (xt 0) (yt 0)) = (0, 0)
      rw [hyt_eq 0 le_rfl, hgx0, hgy0, neg_zero]
  obtain ⟨zBar, hzBar_eq, hz_tendsto⟩ :=
    PaperLib.Optimization.tendsto_of_unconstrainedLaSalle hfield_cont hz_deriv
    (v := WithLp.toLp 2 (x0, y0)) hdiss_cont hdiss_nonneg hdiss_le heq_zero hlyap
  have hcomp : -gx zBar.fst zBar.snd = 0 ∧ gy zBar.fst zBar.snd = 0 := by
    have := congrArg WithLp.ofLp hzBar_eq
    simpa [saddleField] using this
  have hsBar : IsGlobalSaddlePoint F zBar.fst zBar.snd :=
    isGlobalSaddlePoint_of_hasGradientAt hstrict.1
      (by simpa [neg_eq_zero.mp hcomp.1] using hgx zBar.fst zBar.snd)
      (by simpa [hcomp.2] using hgy zBar.fst zBar.snd)
  refine ⟨zBar.fst, zBar.snd, hsBar, ?_, ?_⟩
  · exact ((ContinuousLinearMap.fst ℝ E₁ E₂ ∘L e.toContinuousLinearMap).continuous.tendsto
      zBar).comp hz_tendsto
  · exact ((ContinuousLinearMap.snd ℝ E₁ E₂ ∘L e.toContinuousLinearMap).continuous.tendsto
      zBar).comp hz_tendsto

end Dynamics

section ConcreteWitnesses

/-- **Positive witness**: for `F(x, y) = (1/2) x^2 + x y` on `ℝ × ℝ`, `F` is globally strictly
convex-concave (`x ↦ F(x, y)` has strong convexity modulus `1`), `(0, 0)` is the unique global
saddle point, and any trajectory `(x(t), y(t))` of `ẋ = -(x + y)`, `ẏ = x` converges to `(0, 0)`
by `tendsto_saddlePointDynamics`. -/
theorem bilinearQuadraticSaddlePoint_witness :
    let F : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x ^ 2 + x * y
    IsStrictlyConvexConcave F ∧
      IsGlobalSaddlePoint F 0 0 ∧
      (∀ x y : ℝ, IsGlobalSaddlePoint F x y → x = 0 ∧ y = 0) ∧
      (∀ x y : ℝ → ℝ, (∀ t ≥ 0, HasDerivAt x (-(x t + y t)) t) →
        (∀ t ≥ 0, HasDerivAt y (x t) t) →
        Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0)) := by
  intro F
  have hconv_x : ∀ y : ℝ, ConvexOn ℝ univ (fun x ↦ F x y) := fun y ↦
    ((Even.convexOn_pow (by decide : Even 2)).smul (by norm_num)).add
      ((LinearMap.mulRight ℝ y).convexOn convex_univ)
  have hconc_y : ∀ x : ℝ, ConcaveOn ℝ univ (fun y ↦ F x y) := fun x ↦
    (concaveOn_const ((1 / 2 : ℝ) * x ^ 2) convex_univ).add
      ((LinearMap.mulLeft ℝ x).concaveOn convex_univ)
  have hstrict_x : ∀ y : ℝ, StrictConvexOn ℝ univ (fun x ↦ F x y) := fun y ↦ by
    have hsq : StrictConvexOn ℝ univ (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) :=
      (strictConvexOn_iff_strictMono_deriv (g := fun x ↦ x) fun x ↦ by
        have hd : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (u * u))
            ((1 / 2 : ℝ) * (1 * x + x * 1)) x :=
          ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (1 / 2 : ℝ)
        convert hd using 2 <;> ring).mpr strictMono_id
    exact hsq.add_convexOn ((LinearMap.mulRight ℝ y).convexOn convex_univ)
  have hstrict : IsStrictlyConvexConcave F := ⟨⟨hconv_x, hconc_y⟩, Or.inl hstrict_x⟩
  have hs0 : IsGlobalSaddlePoint F 0 0 := by
    refine ⟨fun y ↦ by simp [F], fun x ↦ ?_⟩
    dsimp [F]
    nlinarith [sq_nonneg x]
  have hgx : ∀ x y : ℝ, HasGradientAt (fun u ↦ F u y) (x + y) x := fun x y ↦ by
    refine HasDerivAt.hasGradientAt' ?_
    have hd : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (u * u) + u * y)
        ((1 / 2 : ℝ) * (1 * x + x * 1) + 1 * y) x :=
      (((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (1 / 2 : ℝ)).add
        ((hasDerivAt_id x).mul_const y)
    convert hd using 2 <;> ring
  have hgy : ∀ x y : ℝ, HasGradientAt (fun v ↦ F x v) x y := fun x y ↦ by
    refine HasDerivAt.hasGradientAt' ?_
    have hd : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 + x * v) (0 + x * 1) y :=
      (hasDerivAt_const y ((1 / 2 : ℝ) * x ^ 2)).add ((hasDerivAt_id y).const_mul x)
    convert hd using 2; ring
  have huniq : ∀ x y : ℝ, IsGlobalSaddlePoint F x y → x = 0 ∧ y = 0 := by
    intro x y hs
    have hgrad :=
      (isGlobalSaddlePoint_iff_hasGradientAt ⟨hconv_x, hconc_y⟩ (hgx x y) (hgy x y)).mp hs
    exact ⟨hgrad.2, by linarith⟩
  refine ⟨hstrict, hs0, huniq, fun x y hx hy ↦ ?_⟩
  have hF_cont : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    fun_prop
  have hgx_cont : Continuous (Function.uncurry (fun u v : ℝ ↦ u + v)) := by
    unfold Function.uncurry
    fun_prop
  have hgy_cont : Continuous (Function.uncurry (fun (u : ℝ) (_ : ℝ) ↦ u)) := by
    unfold Function.uncurry
    fun_prop
  obtain ⟨xStar, yStar, hsBar, hxT, hyT⟩ :=
    tendsto_saddlePointDynamics hF_cont hstrict hgx_cont hgy_cont hgx hgy ⟨0, 0, hs0⟩ hx hy
  obtain ⟨rfl, rfl⟩ := huniq xStar yStar hsBar
  exact ⟨hxT, hyT⟩

/-- **Negative witness (strictness is essential)**: for the purely bilinear functional
`F(x, y) = x y` on `ℝ × ℝ`, `F` is globally convex-concave with global saddle point `(0, 0)`, yet
the harmonic oscillator trajectory `x(t) = cos t`, `y(t) = sin t` solves `ẋ = -y`, `ẏ = x` and
never converges to `(0, 0)` (or any limit). -/
theorem not_tendsto_saddlePointDynamics_without_strictness :
    let F : ℝ → ℝ → ℝ := fun x y ↦ x * y
    IsConvexConcave F ∧
      IsGlobalSaddlePoint F 0 0 ∧
      (∀ t : ℝ, HasDerivAt Real.cos (-Real.sin t) t) ∧
      (∀ t : ℝ, HasDerivAt Real.sin (Real.cos t) t) ∧
      ¬ ∃ xStar : ℝ, Tendsto Real.cos atTop (𝓝 xStar) := by
  intro F
  refine ⟨⟨fun y ↦ (LinearMap.mulRight ℝ y).convexOn convex_univ,
      fun x ↦ (LinearMap.mulLeft ℝ x).concaveOn convex_univ⟩,
    ⟨fun y ↦ by simp [F], fun x ↦ by simp [F]⟩,
    Real.hasDerivAt_cos, Real.hasDerivAt_sin, ?_⟩
  rintro ⟨xStar, hlim⟩
  have h2pi : Tendsto (fun n : ℕ ↦ Real.cos ((2 * Real.pi) * n)) atTop (𝓝 xStar) :=
    hlim.comp (tendsto_natCast_atTop_atTop.const_mul_atTop Real.two_pi_pos)
  have hpi : Tendsto (fun n : ℕ ↦ Real.cos (Real.pi + (2 * Real.pi) * n)) atTop (𝓝 xStar) :=
    hlim.comp (tendsto_atTop_add_const_left atTop Real.pi
      (tendsto_natCast_atTop_atTop.const_mul_atTop Real.two_pi_pos))
  have h1 : ∀ n : ℕ, Real.cos ((2 * Real.pi) * n) = 1 := fun n ↦ by
    simpa [mul_comm] using Real.cos_nat_mul_two_pi n
  have hneg1 : ∀ n : ℕ, Real.cos (Real.pi + (2 * Real.pi) * n) = -1 := fun n ↦ by
    rw [Real.cos_add, Real.cos_pi, Real.sin_pi, h1 n]
    ring
  have h2pi' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 xStar) := h2pi.congr h1
  have hpi' : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 xStar) := hpi.congr hneg1
  have hx1 : xStar = 1 :=
    tendsto_nhds_unique h2pi' (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))
  have hxneg1 : xStar = -1 :=
    tendsto_nhds_unique hpi' (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 (-1)))
  linarith

end ConcreteWitnesses

end Optimization
