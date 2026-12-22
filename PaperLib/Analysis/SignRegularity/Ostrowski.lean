module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.Topology.Order.LeftRightLim

/-!
# Ostrowski's Mid-Convex Continuity Theorem and Multiplicative Cauchy Equations on `(0, ∞)`

This module establishes Ostrowski's continuity theorem for monotone and antitone mid-convex
functions on `ℝ`, its multiplicative counterpart on `(0, ∞)` for multiplicatively mid-convex
functions, zero/nowhere-zero propagation for nonnegative monotone or antitone multiplicatively
mid-convex functions on `(0, ∞)`, and the power-function classification of multiplicative and
scaled-multiplicative maps on `(0, ∞)` continuous at a single positive point.

## Main declarations

* `Real.IsMidConvex`, `Real.isMidConvex_def`, `Real.isMidConvex_iff`,
  `Real.IsMidConvex.comp_neg`, `Real.IsMidConvex.add`, `Real.IsMidConvex.const_mul`,
  `ConvexOn.isMidConvex`:
  midpoint convexity `g ((x + y) / 2) ≤ (g x + g y) / 2` on `ℝ` and algebraic closure properties.
* `Real.continuous_of_monotone_isMidConvex`, `Real.continuous_of_antitone_isMidConvex`:
  Ostrowski's continuity theorem for monotone or antitone mid-convex functions on `ℝ`.
* `Real.IsMulMidConvexOnIoi`, `Real.isMulMidConvexOnIoi_def`, `Real.isMulMidConvexOnIoi_iff`,
  `Real.IsMulMidConvexOnIoi.comp_inv`, `Real.IsMulMidConvexOnIoi.sq_le`,
  `Real.isMulMidConvexOnIoi_iff_sq_le`, `Real.isMidConvex_log_comp_exp_iff`: multiplicative
  mid-convexity `f (√(x * y)) ≤ √(f x * f y)` on `Set.Ioi (0 : ℝ)`, its squared inequality
  characterization for nonnegative profiles, and logarithmic-exponential conjugacy to additive
  mid-convexity.
* `Real.continuousOn_Ioi_of_monotoneOn_isMulMidConvexOnIoi`,
  `Real.continuousOn_Ioi_of_monotoneOn_sq_le`,
  `Real.continuousOn_Ioi_of_antitoneOn_isMulMidConvexOnIoi`,
  `Real.continuousOn_Ioi_of_antitoneOn_sq_le`: Ostrowski's 1929 theorem that positive monotone or
  antitone multiplicatively mid-convex functions on `(0, ∞)` are continuous on `(0, ∞)`.
* `Real.eq_zero_on_Ioi_or_pos_on_Ioi_of_monotoneOn_mulMidConvex`,
  `Real.eq_zero_on_Ioi_or_pos_on_Ioi_of_monotoneOn_isMulMidConvexOnIoi`,
  `Real.eq_zero_on_Ioi_or_pos_on_Ioi_of_antitoneOn_mulMidConvex`,
  `Real.eq_zero_on_Ioi_or_pos_on_Ioi_of_antitoneOn_isMulMidConvexOnIoi`: zero/nowhere-zero
  dichotomy on `(0, ∞)` for nonnegative monotone or antitone multiplicatively mid-convex functions.
* `Real.eq_mul_rpow_of_continuousAt_mul`, `Real.eq_mul_rpow_of_continuousOn_Ioi_mul`,
  `Real.eq_mul_rpow_of_continuousAt_mul_scaled`: power-function classification
  `f x = f 1 * x ^ α` and scaled classification `f x = (f a / a ^ α) * x ^ α` on `(0, ∞)` from
  continuity at a single positive point.
* `Real.isMidConvex_sq`, `Real.exists_monotone_not_isMidConvex`,
  `Real.isMulMidConvexOnIoi_rpow_two`, `Real.exists_monotoneOn_pos_not_isMulMidConvexOnIoi`:
  non-vacuity and sharpness witnesses.

## References

* Projesh Nath Choudhury, Shivangi Yadav, *Entrywise preservers of sign regularity*,
  arXiv:2509.17902 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Real

/-! ### Additive Mid-Convexity and Ostrowski Continuity on `ℝ` -/

/-- A function `g : ℝ → ℝ` is *mid-convex* (Jensen convex) if
`g ((x + y) / 2) ≤ (g x + g y) / 2` for all `x, y : ℝ`. -/
def IsMidConvex (g : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, g ((x + y) / 2) ≤ (g x + g y) / 2

/-- Definitional equality for `Real.IsMidConvex`. -/
theorem isMidConvex_def (g : ℝ → ℝ) :
    IsMidConvex g = ∀ x y : ℝ, g ((x + y) / 2) ≤ (g x + g y) / 2 :=
  rfl

/-- Midpoint inequality characterization of `Real.IsMidConvex`. -/
@[simp, grind =]
theorem isMidConvex_iff {g : ℝ → ℝ} :
    IsMidConvex g ↔ ∀ x y : ℝ, g ((x + y) / 2) ≤ (g x + g y) / 2 :=
  Iff.rfl

/-- Precomposing a mid-convex function on `ℝ` with negation preserves mid-convexity. -/
theorem IsMidConvex.comp_neg {g : ℝ → ℝ} (hg : IsMidConvex g) :
    IsMidConvex (fun x ↦ g (-x)) := fun x y ↦ by
  have h := hg (-x) (-y)
  rwa [show (-x + -y) / 2 = -((x + y) / 2) by ring] at h

/-- Pointwise sums of mid-convex functions on `ℝ` are mid-convex. -/
theorem IsMidConvex.add {g₁ g₂ : ℝ → ℝ} (h₁ : IsMidConvex g₁) (h₂ : IsMidConvex g₂) :
    IsMidConvex (fun x ↦ g₁ x + g₂ x) := fun x y ↦ by
  linarith [h₁ x y, h₂ x y]

/-- Nonnegative scalar multiples of mid-convex functions on `ℝ` are mid-convex. -/
theorem IsMidConvex.const_mul {g : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg : IsMidConvex g) :
    IsMidConvex (fun x ↦ c * g x) := fun x y ↦ by
  have h := mul_le_mul_of_nonneg_left (hg x y) hc
  linarith

/-- Every `ℝ`-convex function on `Set.univ` is mid-convex. -/
theorem _root_.ConvexOn.isMidConvex {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) :
    IsMidConvex g := fun x y ↦ by
  have h := @hg.2 x (mem_univ x) y (mem_univ y) (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  simpa only [smul_eq_mul, show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 by ring,
    show (1 / 2 : ℝ) * g x + (1 / 2 : ℝ) * g y = (g x + g y) / 2 by ring] using h

/-- **Ostrowski Continuity for Monotone Mid-Convex Functions.** Every monotone mid-convex function
`g : ℝ → ℝ` is continuous on `ℝ`. -/
theorem continuous_of_monotone_isMidConvex {g : ℝ → ℝ} (hmono : Monotone g)
    (hmid : IsMidConvex g) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim]
  refine le_antisymm (hmono.leftLim_le_rightLim le_rfl) ?_
  have h1 : Tendsto (fun h : ℝ ↦ g (x + h)) (𝓝[>] 0) (𝓝 (rightLim g x)) := by
    have hmap : Tendsto (fun h : ℝ ↦ x + h) (𝓝[>] 0) (𝓝[>] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun h : ℝ ↦ x + h) := continuous_const.add continuous_id
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        simp only [mem_Ioi]
        linarith
    exact (hmono.tendsto_rightLim x).comp hmap
  have h2 : Tendsto (fun h : ℝ ↦ g (x + 2 * h)) (𝓝[>] 0) (𝓝 (rightLim g x)) := by
    have hmap : Tendsto (fun h : ℝ ↦ 2 * h) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun h : ℝ ↦ 2 * h) := continuous_const.mul continuous_id
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        simp only [mem_Ioi]
        linarith
    exact h1.comp hmap
  have h_ineq : ∀ h : ℝ, 2 * g (x + h) - g (x + 2 * h) ≤ g x := fun h ↦ by
    have hm := hmid x (x + 2 * h)
    rw [show (x + (x + 2 * h)) / 2 = x + h by ring] at hm
    linarith
  have htend : Tendsto (fun h : ℝ ↦ 2 * g (x + h) - g (x + 2 * h)) (𝓝[>] 0) (𝓝 (rightLim g x)) := by
    simpa [two_mul] using (h1.const_mul 2).sub h2
  have hright_le_gx : rightLim g x ≤ g x :=
    le_of_tendsto htend (Eventually.of_forall h_ineq)
  have h3 : Tendsto (fun h : ℝ ↦ g (x - h)) (𝓝[>] 0) (𝓝 (leftLim g x)) := by
    have hmap : Tendsto (fun h : ℝ ↦ x - h) (𝓝[>] 0) (𝓝[<] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun h : ℝ ↦ x - h) := continuous_const.sub continuous_id
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        simp only [mem_Iio]
        linarith
    exact (hmono.tendsto_leftLim x).comp hmap
  have h4 : Tendsto (fun h : ℝ ↦ (g (x - h) + g (x + h)) / 2) (𝓝[>] 0)
      (𝓝 ((leftLim g x + rightLim g x) / 2)) :=
    (h3.add h1).div_const 2
  have hgx_le_avg : g x ≤ (leftLim g x + rightLim g x) / 2 := by
    refine ge_of_tendsto h4 (Eventually.of_forall fun h ↦ ?_)
    have hm := hmid (x - h) (x + h)
    rwa [show (x - h + (x + h)) / 2 = x by ring] at hm
  linarith

/-- **Ostrowski Continuity for Antitone Mid-Convex Functions.** Every antitone mid-convex function
`g : ℝ → ℝ` is continuous on `ℝ`. -/
theorem continuous_of_antitone_isMidConvex {g : ℝ → ℝ} (hanti : Antitone g)
    (hmid : IsMidConvex g) : Continuous g := by
  have hmono : Monotone (fun x ↦ g (-x)) := fun x y hxy ↦ hanti (neg_le_neg hxy)
  have hc : Continuous (fun x ↦ g (-x)) :=
    continuous_of_monotone_isMidConvex hmono hmid.comp_neg
  have hcomp : Continuous (fun x ↦ g (- -x)) := hc.comp continuous_neg
  simpa only [neg_neg] using hcomp

/-! ### Multiplicative Mid-Convexity on `(0, ∞)` and Ostrowski's Theorem (1929) -/

/-- A function `f : ℝ → ℝ` is *multiplicatively mid-convex* on `(0, ∞)` if
`f (√(x * y)) ≤ √(f x * f y)` for all `x > 0` and `y > 0`. -/
def IsMulMidConvexOnIoi (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f (√(x * y)) ≤ √(f x * f y)

/-- Definitional equality for `Real.IsMulMidConvexOnIoi`. -/
theorem isMulMidConvexOnIoi_def (f : ℝ → ℝ) :
    IsMulMidConvexOnIoi f = ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f (√(x * y)) ≤ √(f x * f y) :=
  rfl

/-- Geometric-mean inequality characterization of `Real.IsMulMidConvexOnIoi`. -/
@[simp, grind =]
theorem isMulMidConvexOnIoi_iff {f : ℝ → ℝ} :
    IsMulMidConvexOnIoi f ↔ ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f (√(x * y)) ≤ √(f x * f y) :=
  Iff.rfl

/-- Precomposing a multiplicatively mid-convex function on `(0, ∞)` with inversion `x ↦ x⁻¹`
preserves `Real.IsMulMidConvexOnIoi`. -/
theorem IsMulMidConvexOnIoi.comp_inv {f : ℝ → ℝ} (hf : IsMulMidConvexOnIoi f) :
    IsMulMidConvexOnIoi (fun x ↦ f x⁻¹) := fun x y hx hy ↦ by
  have h := hf (inv_pos.mpr hx) (inv_pos.mpr hy)
  rwa [← mul_inv, Real.sqrt_inv] at h

/-- For a function `f` that is nonnegative on `(0, ∞)`, multiplicative mid-convexity implies the
squared geometric-mean inequality `f (√(x * y)) ^ 2 ≤ f x * f y` for all `x, y > 0`. -/
theorem IsMulMidConvexOnIoi.sq_le {f : ℝ → ℝ} (hf : IsMulMidConvexOnIoi f)
    (hnn : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ f x) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f (√(x * y)) ^ 2 ≤ f x * f y := by
  have hxy : 0 < √(x * y) := Real.sqrt_pos.mpr (mul_pos hx hy)
  exact (Real.le_sqrt (hnn hxy) (mul_nonneg (hnn hx) (hnn hy))).mp (hf hx hy)

/-- When `f` is nonnegative on `(0, ∞)`, `Real.IsMulMidConvexOnIoi f` is equivalent to the squared
inequality `f (√(x * y)) ^ 2 ≤ f x * f y` for all `x, y > 0`. -/
theorem isMulMidConvexOnIoi_iff_sq_le {f : ℝ → ℝ} (hnn : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ f x) :
    IsMulMidConvexOnIoi f ↔ ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f (√(x * y)) ^ 2 ≤ f x * f y :=
  ⟨fun hf _ _ hx hy ↦ hf.sq_le hnn hx hy,
    fun hsq _ _ hx hy ↦ Real.le_sqrt_of_sq_le (hsq hx hy)⟩

/-- For a strictly positive profile `f` on `(0, ∞)`, additive mid-convexity of
`t ↦ Real.log (f (Real.exp t))` is equivalent to multiplicative mid-convexity of `f` on `(0, ∞)`. -/
theorem isMidConvex_log_comp_exp_iff {f : ℝ → ℝ} (hpos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < f x) :
    IsMidConvex (fun t ↦ Real.log (f (Real.exp t))) ↔ IsMulMidConvexOnIoi f := by
  have hsqrt_exp : ∀ s t : ℝ, √(Real.exp s * Real.exp t) = Real.exp ((s + t) / 2) := fun s t ↦ by
    rw [← Real.exp_add, Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _),
      sq, ← Real.exp_add, add_halves]
  constructor
  · intro hmid x y hx hy
    have h : Real.log (f (Real.exp ((Real.log x + Real.log y) / 2))) ≤
        (Real.log (f (Real.exp (Real.log x))) + Real.log (f (Real.exp (Real.log y)))) / 2 :=
      hmid (Real.log x) (Real.log y)
    have hexp_xy : Real.exp ((Real.log x + Real.log y) / 2) = √(x * y) := by
      rw [← hsqrt_exp, Real.exp_log hx, Real.exp_log hy]
    rw [hexp_xy, Real.exp_log hx, Real.exp_log hy] at h
    have hfx : 0 < f x := hpos hx
    have hfy : 0 < f y := hpos hy
    have hfxy : 0 < f (√(x * y)) := hpos (Real.sqrt_pos.mpr (mul_pos hx hy))
    have hlog_rhs : (Real.log (f x) + Real.log (f y)) / 2 = Real.log (√(f x * f y)) := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow (mul_pos hfx hfy), Real.log_mul hfx.ne' hfy.ne']
      ring
    rw [hlog_rhs] at h
    exact (Real.log_le_log_iff hfxy (Real.sqrt_pos.mpr (mul_pos hfx hfy))).mp h
  · intro hmul s t
    have hs : 0 < Real.exp s := Real.exp_pos s
    have ht : 0 < Real.exp t := Real.exp_pos t
    have h := hmul hs ht
    rw [hsqrt_exp] at h
    have hfs : 0 < f (Real.exp s) := hpos hs
    have hft : 0 < f (Real.exp t) := hpos ht
    have hfst : 0 < f (Real.exp ((s + t) / 2)) := hpos (Real.exp_pos _)
    have hlog := (Real.log_le_log_iff hfst (Real.sqrt_pos.mpr (mul_pos hfs hft))).mpr h
    rw [Real.sqrt_eq_rpow, Real.log_rpow (mul_pos hfs hft), Real.log_mul hfs.ne' hft.ne'] at hlog
    dsimp only
    linarith

/-- **Ostrowski's Multiplicative Mid-Convex Continuity Theorem (1929).** Every strictly positive
function `f : ℝ → ℝ` on `(0, ∞)` that is monotone on `(0, ∞)` and multiplicatively mid-convex on
`(0, ∞)` is continuous on `(0, ∞)`. -/
theorem continuousOn_Ioi_of_monotoneOn_isMulMidConvexOnIoi {f : ℝ → ℝ}
    (hpos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < f x) (hmono : MonotoneOn f (Ioi 0))
    (hmul : IsMulMidConvexOnIoi f) : ContinuousOn f (Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (f (Real.exp t))
  have hg_mono : Monotone g := fun s t hst ↦
    Real.log_le_log (hpos (Real.exp_pos s))
      (hmono (Real.exp_pos s) (Real.exp_pos t) (Real.exp_le_exp.mpr hst))
  have hg_mid : IsMidConvex g := (isMidConvex_log_comp_exp_iff hpos).mpr hmul
  have hg_cont : Continuous g := continuous_of_monotone_isMidConvex hg_mono hg_mid
  have hcomp : ContinuousOn (fun x ↦ Real.exp (g (Real.log x))) (Ioi 0) :=
    (Real.continuous_exp.comp hg_cont).comp_continuousOn
      (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx)
  refine hcomp.congr fun x hx ↦ ?_
  dsimp [g]
  rw [Real.exp_log hx, Real.exp_log (hpos hx)]

/-- Squared-inequality form of Ostrowski's 1929 theorem for strictly positive monotone functions on
`(0, ∞)`. -/
theorem continuousOn_Ioi_of_monotoneOn_sq_le {f : ℝ → ℝ}
    (hpos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < f x) (hmono : MonotoneOn f (Ioi 0))
    (hsq : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f (√(x * y)) ^ 2 ≤ f x * f y) :
    ContinuousOn f (Ioi 0) :=
  continuousOn_Ioi_of_monotoneOn_isMulMidConvexOnIoi hpos hmono
    ((isMulMidConvexOnIoi_iff_sq_le fun _ hx ↦ (hpos hx).le).mpr hsq)

/-- **Ostrowski's Multiplicative Mid-Convex Continuity Theorem (Antitone Case).** Every strictly
positive function `f : ℝ → ℝ` on `(0, ∞)` that is antitone on `(0, ∞)` and multiplicatively
mid-convex on `(0, ∞)` is continuous on `(0, ∞)`. -/
theorem continuousOn_Ioi_of_antitoneOn_isMulMidConvexOnIoi {f : ℝ → ℝ}
    (hpos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < f x) (hanti : AntitoneOn f (Ioi 0))
    (hmul : IsMulMidConvexOnIoi f) : ContinuousOn f (Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (f (Real.exp t))
  have hg_anti : Antitone g := fun s t hst ↦
    Real.log_le_log (hpos (Real.exp_pos t))
      (hanti (Real.exp_pos s) (Real.exp_pos t) (Real.exp_le_exp.mpr hst))
  have hg_mid : IsMidConvex g := (isMidConvex_log_comp_exp_iff hpos).mpr hmul
  have hg_cont : Continuous g := continuous_of_antitone_isMidConvex hg_anti hg_mid
  have hcomp : ContinuousOn (fun x ↦ Real.exp (g (Real.log x))) (Ioi 0) :=
    (Real.continuous_exp.comp hg_cont).comp_continuousOn
      (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx)
  refine hcomp.congr fun x hx ↦ ?_
  dsimp [g]
  rw [Real.exp_log hx, Real.exp_log (hpos hx)]

/-- Squared-inequality form of Ostrowski's theorem for strictly positive antitone functions on
`(0, ∞)`. -/
theorem continuousOn_Ioi_of_antitoneOn_sq_le {f : ℝ → ℝ}
    (hpos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < f x) (hanti : AntitoneOn f (Ioi 0))
    (hsq : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f (√(x * y)) ^ 2 ≤ f x * f y) :
    ContinuousOn f (Ioi 0) :=
  continuousOn_Ioi_of_antitoneOn_isMulMidConvexOnIoi hpos hanti
    ((isMulMidConvexOnIoi_iff_sq_le fun _ hx ↦ (hpos hx).le).mpr hsq)

/-! ### Zero / Nowhere-Zero Dichotomy for Multiplicatively Mid-Convex Functions -/

/-- **Zero / Nowhere-Zero Propagation (Monotone Multiplicatively Mid-Convex Case).** If `f : ℝ → ℝ`
is nonnegative and monotone on `(0, ∞)` and satisfies `f (√(x * y)) ^ 2 ≤ f x * f y` for all
`x, y > 0`, then either `f` vanishes identically on `(0, ∞)` or `f` is strictly positive on
`(0, ∞)`. -/
theorem eq_zero_on_Ioi_or_pos_on_Ioi_of_monotoneOn_mulMidConvex {f : ℝ → ℝ}
    (hnn : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ f x) (hmono : MonotoneOn f (Ioi 0))
    (hsq : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f (√(x * y)) ^ 2 ≤ f x * f y) :
    (∀ x > 0, f x = 0) ∨ (∀ x > 0, 0 < f x) := by
  by_cases hzero : ∃ x₀ > 0, f x₀ = 0
  · left
    obtain ⟨x₀, hx₀, hfx₀⟩ := hzero
    have hstep : ∀ z > 0, f z = 0 → f (2 * z) = 0 := fun z hz hfz ↦ by
      have hz4 : 0 < 4 * z := by linarith
      have hmid_le := hsq hz hz4
      rw [hfz, zero_mul] at hmid_le
      have hsqrt_eq : √(z * (4 * z)) = 2 * z := by
        rw [show z * (4 * z) = (2 * z) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      rw [hsqrt_eq] at hmid_le
      exact sq_eq_zero_iff.mp (le_antisymm hmid_le (sq_nonneg _))
    have hiter : ∀ k : ℕ, f ((2 : ℝ) ^ k * x₀) = 0 := by
      intro k
      induction k with
      | zero => simpa using hfx₀
      | succ k ih =>
          have hkpos : 0 < (2 : ℝ) ^ k * x₀ := mul_pos (pow_pos two_pos k) hx₀
          have hnext := hstep ((2 : ℝ) ^ k * x₀) hkpos ih
          rwa [show 2 * ((2 : ℝ) ^ k * x₀) = (2 : ℝ) ^ (k + 1) * x₀ by ring] at hnext
    intro y hy
    obtain ⟨k, hk⟩ := exists_nat_gt (y / x₀)
    have hk_pow : (k : ℝ) < (2 : ℝ) ^ k := by
      exact_mod_cast k.lt_two_pow_self
    have hy_lt : y < (2 : ℝ) ^ k * x₀ := (div_lt_iff₀ hx₀).mp (hk.trans hk_pow)
    have hkpos : 0 < (2 : ℝ) ^ k * x₀ := mul_pos (pow_pos two_pos k) hx₀
    have hfy_le : f y ≤ f ((2 : ℝ) ^ k * x₀) :=
      hmono (mem_Ioi.mpr hy) (mem_Ioi.mpr hkpos) hy_lt.le
    exact le_antisymm (hfy_le.trans_eq (hiter k)) (hnn hy)
  · right
    push Not at hzero
    exact fun x hx ↦ lt_of_le_of_ne (hnn hx) (hzero x hx).symm

/-- `Real.IsMulMidConvexOnIoi` form of zero/nowhere-zero propagation for nonnegative monotone
functions on `(0, ∞)`. -/
theorem eq_zero_on_Ioi_or_pos_on_Ioi_of_monotoneOn_isMulMidConvexOnIoi {f : ℝ → ℝ}
    (hnn : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ f x) (hmono : MonotoneOn f (Ioi 0))
    (hmul : IsMulMidConvexOnIoi f) :
    (∀ x > 0, f x = 0) ∨ (∀ x > 0, 0 < f x) :=
  eq_zero_on_Ioi_or_pos_on_Ioi_of_monotoneOn_mulMidConvex hnn hmono fun _ _ hx hy ↦
    hmul.sq_le hnn hx hy

/-- **Zero / Nowhere-Zero Propagation (Antitone Multiplicatively Mid-Convex Case).** If `f : ℝ → ℝ`
is nonnegative and antitone on `(0, ∞)` and satisfies `f (√(x * y)) ^ 2 ≤ f x * f y` for all
`x, y > 0`, then either `f` vanishes identically on `(0, ∞)` or `f` is strictly positive on
`(0, ∞)`. -/
theorem eq_zero_on_Ioi_or_pos_on_Ioi_of_antitoneOn_mulMidConvex {f : ℝ → ℝ}
    (hnn : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ f x) (hanti : AntitoneOn f (Ioi 0))
    (hsq : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f (√(x * y)) ^ 2 ≤ f x * f y) :
    (∀ x > 0, f x = 0) ∨ (∀ x > 0, 0 < f x) := by
  let g : ℝ → ℝ := fun x ↦ f x⁻¹
  have hgnn : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ g x := fun _ hx ↦ hnn (inv_pos.mpr hx)
  have hgmono : MonotoneOn g (Ioi 0) := fun x hx y hy hxy ↦
    hanti (inv_pos.mpr hy) (inv_pos.mpr hx) (inv_anti₀ hx hxy)
  have hgsq : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → g (√(x * y)) ^ 2 ≤ g x * g y := fun x y hx hy ↦ by
    have h := hsq (inv_pos.mpr hx) (inv_pos.mpr hy)
    rwa [← mul_inv, Real.sqrt_inv] at h
  rcases eq_zero_on_Ioi_or_pos_on_Ioi_of_monotoneOn_mulMidConvex hgnn hgmono hgsq with hg0 | hgpos
  · left
    intro x hx
    simpa [g] using hg0 x⁻¹ (inv_pos.mpr hx)
  · right
    intro x hx
    simpa [g] using hgpos x⁻¹ (inv_pos.mpr hx)

/-- `Real.IsMulMidConvexOnIoi` form of zero/nowhere-zero propagation for nonnegative antitone
functions on `(0, ∞)`. -/
theorem eq_zero_on_Ioi_or_pos_on_Ioi_of_antitoneOn_isMulMidConvexOnIoi {f : ℝ → ℝ}
    (hnn : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ f x) (hanti : AntitoneOn f (Ioi 0))
    (hmul : IsMulMidConvexOnIoi f) :
    (∀ x > 0, f x = 0) ∨ (∀ x > 0, 0 < f x) :=
  eq_zero_on_Ioi_or_pos_on_Ioi_of_antitoneOn_mulMidConvex hnn hanti fun _ _ hx hy ↦
    hmul.sq_le hnn hx hy

/-! ### Multiplicative Cauchy Equations on `(0, ∞)` from Single-Point Continuity -/

/-- **Power-Function Classification on `(0, ∞)` from Single-Point Continuity.** If `f : ℝ → ℝ` is
strictly positive on `(0, ∞)`, continuous at a single point `a > 0`, and satisfies
`f (x * y) * f 1 = f x * f y` for all `x, y > 0`, then there exists `α : ℝ` such that
`f x = f 1 * x ^ α` for all `x > 0`. -/
theorem eq_mul_rpow_of_continuousAt_mul {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hpos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < f x) (hcont : ContinuousAt f a)
    (hmul : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f (x * y) * f 1 = f x * f y) :
    ∃ α : ℝ, ∀ x > 0, f x = f 1 * x ^ α := by
  have hf1_pos : 0 < f 1 := hpos zero_lt_one
  let φ : ℝ →+ ℝ :=
    { toFun := fun t ↦ Real.log (f (Real.exp t) / f 1)
      map_zero' := by rw [Real.exp_zero, div_self hf1_pos.ne', Real.log_one]
      map_add' := fun s t ↦ by
        have hs : 0 < Real.exp s := Real.exp_pos s
        have ht : 0 < Real.exp t := Real.exp_pos t
        have hdiv : f (Real.exp s * Real.exp t) / f 1 =
            (f (Real.exp s) / f 1) * (f (Real.exp t) / f 1) := by
          have hm := hmul hs ht
          field_simp [hf1_pos.ne']
          linarith
        rw [Real.exp_add, hdiv,
          Real.log_mul (div_pos (hpos hs) hf1_pos).ne' (div_pos (hpos ht) hf1_pos).ne'] }
  have hφ_cont : ContinuousAt φ (Real.log a) := by
    have hexp_cont : ContinuousAt (fun t ↦ f (Real.exp t) / f 1) (Real.log a) := by
      refine ContinuousAt.div_const ?_ (f 1)
      have h1 : ContinuousAt f (Real.exp (Real.log a)) := by rwa [Real.exp_log ha]
      exact ContinuousAt.comp (g := f) (f := Real.exp) h1 Real.continuous_exp.continuousAt
    have hdiv_ne : (fun t ↦ f (Real.exp t) / f 1) (Real.log a) ≠ 0 := by
      dsimp only
      rw [Real.exp_log ha]
      exact (div_pos (hpos ha) hf1_pos).ne'
    exact ContinuousAt.comp (g := Real.log) (f := fun t ↦ f (Real.exp t) / f 1)
      (Real.continuousAt_log hdiv_ne) hexp_cont
  refine ⟨φ 1, fun x hx ↦ ?_⟩
  have hlin := eq_mul_one_of_continuousAt hφ_cont (Real.log x)
  change Real.log (f (Real.exp (Real.log x)) / f 1) = φ 1 * Real.log x at hlin
  rw [Real.exp_log hx] at hlin
  have hdiv_pos : 0 < f x / f 1 := div_pos (hpos hx) hf1_pos
  have hexp := congrArg Real.exp hlin
  rw [Real.exp_log hdiv_pos, mul_comm (φ 1), ← Real.rpow_def_of_pos hx] at hexp
  have hfx := (div_eq_iff hf1_pos.ne').mp hexp
  linarith

/-- **Power-Function Classification on `(0, ∞)` from Continuity on `(0, ∞)`.** If `f : ℝ → ℝ` is
strictly positive on `(0, ∞)`, continuous on `Set.Ioi 0`, and satisfies
`f (x * y) * f 1 = f x * f y` for all `x, y > 0`, then there exists `α : ℝ` such that
`f x = f 1 * x ^ α` for all `x > 0`. -/
theorem eq_mul_rpow_of_continuousOn_Ioi_mul {f : ℝ → ℝ}
    (hpos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < f x) (hcont : ContinuousOn f (Ioi 0))
    (hmul : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f (x * y) * f 1 = f x * f y) :
    ∃ α : ℝ, ∀ x > 0, f x = f 1 * x ^ α :=
  eq_mul_rpow_of_continuousAt_mul zero_lt_one hpos
    (hcont.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)) hmul

/-- **Scaled Multiplicative Cauchy Classification on `(0, ∞)` from Single-Point Continuity.** If
`a > 0`, `f a ≠ 0`, `0 < f x / f a` for all `x > 0`, `f` is continuous at `a`, and
`f (a * x) * f (a * y) = f a * f (a * x * y)` for all `x, y > 0`, then there exists `α : ℝ` such
that `f x = (f a / a ^ α) * x ^ α` for all `x > 0`. -/
theorem eq_mul_rpow_of_continuousAt_mul_scaled {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hfa : f a ≠ 0)
    (hpos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < f x / f a) (hcont : ContinuousAt f a)
    (hmul : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → f (a * x) * f (a * y) = f a * f (a * x * y)) :
    ∃ α : ℝ, ∀ x > 0, f x = (f a / a ^ α) * x ^ α := by
  let g : ℝ → ℝ := fun x ↦ f (a * x) / f a
  have hg_pos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < g x := fun x hx ↦ hpos (mul_pos ha hx)
  have hg_one : g 1 = 1 := by simp [g, hfa]
  have hg_cont : ContinuousAt g 1 := by
    refine ContinuousAt.div_const ?_ (f a)
    have h1 : ContinuousAt f ((fun x ↦ a * x) 1) := by simpa using hcont
    exact ContinuousAt.comp (g := f) (f := fun x ↦ a * x) h1
      ((continuous_const.mul continuous_id).continuousAt)
  have hg_mul : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → g (x * y) * g 1 = g x * g y := fun x y hx hy ↦ by
    dsimp [g]
    rw [mul_one, div_self hfa, mul_one, ← mul_assoc a x y]
    have hm := hmul hx hy
    field_simp [hfa]
    linarith
  obtain ⟨α, hα⟩ := eq_mul_rpow_of_continuousAt_mul zero_lt_one hg_pos hg_cont hg_mul
  refine ⟨α, fun x hx ↦ ?_⟩
  have hxa : 0 < x / a := div_pos hx ha
  have hg_eval := hα (x / a) hxa
  rw [hg_one, one_mul, Real.div_rpow hx.le ha.le] at hg_eval
  dsimp [g] at hg_eval
  rw [mul_div_cancel₀ x ha.ne'] at hg_eval
  have hfx := (div_eq_iff hfa).mp hg_eval
  calc f x = x ^ α / a ^ α * f a := hfx
    _ = (f a / a ^ α) * x ^ α := by ring

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- The quadratic function `x ↦ x ^ 2` is mid-convex on `ℝ`. -/
theorem isMidConvex_sq : IsMidConvex (fun x : ℝ ↦ x ^ 2) := fun x y ↦ by
  have h : 0 ≤ (x - y) ^ 2 / 4 := div_nonneg (sq_nonneg (x - y)) (by norm_num)
  linarith

/-- Non-vacuity witness: there exists a monotone function `g : ℝ → ℝ` that is not mid-convex
(hence discontinuous monotone functions are genuinely excluded by `Real.IsMidConvex`). -/
theorem exists_monotone_not_isMidConvex :
    ∃ g : ℝ → ℝ, Monotone g ∧ ¬ IsMidConvex g ∧ ¬ Continuous g := by
  let g : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 1
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp [g]
    split_ifs with hx hy hy
    · exact le_rfl
    · norm_num
    · exfalso; exact hx (hxy.trans hy)
    · exact le_rfl
  · rw [isMidConvex_iff]
    push Not
    refine ⟨-1, 2, ?_⟩
    dsimp [g]
    norm_num
  · intro hc
    have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      hc.continuousAt.continuousWithinAt.tendsto
    have heq : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := tendsto_const_nhds
    have hcongr : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝[>] 0] g := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simp [g, not_le.mpr hx]
    have h01 : (1 : ℝ) = g 0 := tendsto_nhds_unique heq (hlim.congr' hcongr.symm)
    dsimp [g] at h01
    norm_num at h01

/-- The square map `x ↦ x ^ (2 : ℝ)` is multiplicatively mid-convex on `(0, ∞)` and continuous on
`(0, ∞)`. -/
theorem isMulMidConvexOnIoi_rpow_two :
    IsMulMidConvexOnIoi (fun x : ℝ ↦ x ^ (2 : ℝ)) ∧
      ContinuousOn (fun x : ℝ ↦ x ^ (2 : ℝ)) (Ioi 0) := by
  refine ⟨fun x y hx hy ↦ ?_, ?_⟩
  · have hxy : 0 ≤ x * y := (mul_pos hx hy).le
    dsimp only
    rw [Real.rpow_two, Real.rpow_two, Real.rpow_two, Real.sq_sqrt hxy,
      show x ^ 2 * y ^ 2 = (x * y) ^ 2 by ring, Real.sqrt_sq hxy]
  · have hfn : (fun x : ℝ ↦ x ^ (2 : ℝ)) = fun x : ℝ ↦ x ^ 2 := funext Real.rpow_two
    rw [hfn]
    exact (continuous_pow 2).continuousOn

/-- Sharpness witness on `(0, ∞)`: the step function `x ↦ if x ≤ 1 then 1 else 2` is strictly
positive and monotone on `(0, ∞)`, but neither multiplicatively mid-convex nor continuous on
`(0, ∞)`. -/
theorem exists_monotoneOn_pos_not_isMulMidConvexOnIoi :
    ∃ f : ℝ → ℝ, (∀ x > 0, 0 < f x) ∧ MonotoneOn f (Ioi 0) ∧
      ¬ IsMulMidConvexOnIoi f ∧ ¬ ContinuousOn f (Ioi 0) := by
  let f : ℝ → ℝ := fun x ↦ if x ≤ 1 then 1 else 2
  have hf_pos : ∀ x : ℝ, 0 < f x := fun x ↦ by
    dsimp [f]
    split_ifs <;> norm_num
  have hf_mono : Monotone f := by
    intro x y hxy
    dsimp [f]
    split_ifs with hx hy hy
    · exact le_rfl
    · norm_num
    · exfalso; exact hx (hxy.trans hy)
    · exact le_rfl
  refine ⟨f, fun x _ ↦ hf_pos x, hf_mono.monotoneOn (Ioi 0), ?_, ?_⟩
  · rw [isMulMidConvexOnIoi_iff]
    push Not
    refine ⟨1, 2, zero_lt_one, two_pos, ?_⟩
    dsimp [f]
    have hsqrt2_gt : ¬ √(1 * (2 : ℝ)) ≤ 1 := by
      rw [one_mul, not_le, Real.lt_sqrt zero_le_one]
      norm_num
    have hsqrt2_lt : √(1 * (2 : ℝ)) < 2 := by
      rw [one_mul, Real.sqrt_lt' two_pos]
      norm_num
    simp only [hsqrt2_gt, ↓reduceIte, le_rfl, show ¬ (2 : ℝ) ≤ 1 by norm_num]
    exact hsqrt2_lt
  · intro hc
    have hcont1 : ContinuousAt f 1 := hc.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
    have hlim : Tendsto f (𝓝[>] 1) (𝓝 (f 1)) := hcont1.continuousWithinAt.tendsto
    have heq : Tendsto (fun _ : ℝ ↦ (2 : ℝ)) (𝓝[>] 1) (𝓝 (2 : ℝ)) := tendsto_const_nhds
    have hcongr : (fun _ : ℝ ↦ (2 : ℝ)) =ᶠ[𝓝[>] 1] f := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      simp [f, not_le.mpr hx]
    have h12 : (2 : ℝ) = f 1 := tendsto_nhds_unique heq (hlim.congr' hcongr.symm)
    dsimp [f] at h12
    norm_num at h12

end Real
