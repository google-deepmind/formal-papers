module

public import PaperLib.Analysis.NormedSpace.FrechetSmoothness
public import PaperLib.Analysis.NormedSpace.SmulyanSmoothness
public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.Convex.Midpoint.Continuity
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.InnerProductSpace.Clarkson
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Power-Type Uniform Convexity, Metric Projections, and Fréchet Smoothness

This module develops power-type ($r$-)uniform convexity on real seminormed and normed vector spaces
(`NormedSpace.IsRUniformConvexWith`, `NormedSpace.IsRUniformConvex`,
`NormedSpace.HasMidpointRUniformConvexity`), quantitative equivalence with power-type lower
bounds on `TauCeti.modulusOfConvexity`, unique metric projections onto nonempty closed convex
subsets with quantitative $r$-uniformly convex projection inequalities (`NormedSpace.metricProj`),
and the explicit Fréchet derivative of the norm (`NormedSpace.IsUniformlySmooth.hasFDerivAt_norm`)
deduced from `NormedSpace.IsUniformlySmooth`, together with compatibility aliases onto
`NormedSpace.IsFrechetSmoothNorm`. Concrete realizations on `MeasureTheory.Lp`, `lp`, and `PiLp`
for $1 < p < \infty$ live in `PaperLib.Analysis.NormedSpace.LpPowerConvexity`.

## Main declarations

* `NormedSpace.IsRUniformConvexWith`, `NormedSpace.IsRUniformConvex`,
  `NormedSpace.HasMidpointRUniformConvexity`: definitions (`_def`, `_iff`, `mono`, `le_two`,
  midpoint equivalences, sharp $r = 2$ upgrade, `Submodule`/`LinearIsometryEquiv` transfers,
  inner-product identity).
* `NormedSpace.IsRUniformConvexWith.le_modulusOfConvexity`,
  `NormedSpace.IsRUniformConvexWith.uniformConvexSpace`,
  `NormedSpace.IsRUniformConvexWith.strictConvexSpace`,
  `NormedSpace.isRUniformConvexWith_of_sphere_modulus_bound`,
  `NormedSpace.isRUniformConvex_of_le_modulusOfConvexity`: power-type modulus equivalence.
* `NormedSpace.existsUnique_metricProj`, `NormedSpace.metricProj`,
  `NormedSpace.norm_sub_metricProj_rpow_add_le`,
  `NormedSpace.norm_metricProj_sub_metricProj_rpow_le`: metric projections and quantitative bounds.
* `NormedSpace.HasFrechetDiffNorm`, `NormedSpace.HasFrechetDiffNorm.toIsSmoothNorm`,
  `NormedSpace.IsUniformlySmooth.norm_add_sub_le`,
  `NormedSpace.IsUniformlySmooth.hasFDerivAt_norm`,
  `NormedSpace.IsUniformlySmooth.toHasFrechetDiffNorm`: Fréchet differentiability of the norm
  (factored onto `NormedSpace.IsFrechetSmoothNorm`) and quantitative uniform-smoothness error
  bound.

## References

* Arian Bërdëllima, Gabriele Steidl, *On $α$-Firmly Nonexpansive Operators in $r$-Uniformly
  Convex Spaces*, arXiv:2104.05304 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Real Set
open scoped Topology

namespace NormedSpace

/-! ### Power-type uniform convexity and two-point midpoint equivalence -/

section RUniformConvexity

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real seminormed space `E` is **$r$-uniformly convex with constant `c`** if `2 ≤ r`, `0 < c`,
and `‖(1 - w) • x + w • y‖ ^ r ≤ (1 - w) * ‖x‖ ^ r + w * ‖y‖ ^ r - c/2 * w * (1 - w) * ‖x - y‖ ^ r`
for all `w ∈ [0, 1]` and `x, y : E`. -/
@[expose] def IsRUniformConvexWith (r c : ℝ) : Prop :=
  2 ≤ r ∧ 0 < c ∧ ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ x y : E,
    ‖(1 - w) • x + w • y‖ ^ r ≤
      (1 - w) * ‖x‖ ^ r + w * ‖y‖ ^ r - c / 2 * w * (1 - w) * ‖x - y‖ ^ r

/-- A real seminormed space `E` is **$r$-uniformly convex** if it is $r$-uniformly convex with
some constant `c > 0`. -/
@[expose] def IsRUniformConvex (r : ℝ) : Prop :=
  ∃ c, IsRUniformConvexWith E r c

/-- A real seminormed space `E` satisfies **two-point midpoint $r$-uniform convexity with constant
`K`** if `2 ≤ r`, `0 < K`, and
`‖(2 : ℝ)⁻¹ • (x + y)‖ ^ r + (2 * K)⁻¹ ^ r * ‖x - y‖ ^ r ≤ (‖x‖ ^ r + ‖y‖ ^ r) / 2`
for all `x, y : E`. -/
@[expose] def HasMidpointRUniformConvexity (r K : ℝ) : Prop :=
  2 ≤ r ∧ 0 < K ∧ ∀ x y : E,
    ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ r + (2 * K)⁻¹ ^ r * ‖x - y‖ ^ r ≤ (‖x‖ ^ r + ‖y‖ ^ r) / 2

variable {E}

theorem isRUniformConvexWith_def (r c : ℝ) :
    IsRUniformConvexWith E r c ↔
      2 ≤ r ∧ 0 < c ∧ ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ x y : E,
        ‖(1 - w) • x + w • y‖ ^ r ≤
          (1 - w) * ‖x‖ ^ r + w * ‖y‖ ^ r - c / 2 * w * (1 - w) * ‖x - y‖ ^ r := Iff.rfl

@[simp, grind =]
theorem isRUniformConvexWith_iff {r c : ℝ} :
    IsRUniformConvexWith E r c ↔
      2 ≤ r ∧ 0 < c ∧ ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ x y : E,
        ‖(1 - w) • x + w • y‖ ^ r ≤
          (1 - w) * ‖x‖ ^ r + w * ‖y‖ ^ r - c / 2 * w * (1 - w) * ‖x - y‖ ^ r := Iff.rfl

theorem isRUniformConvex_def (r : ℝ) :
    IsRUniformConvex E r ↔ ∃ c, IsRUniformConvexWith E r c := Iff.rfl

@[simp, grind =]
theorem isRUniformConvex_iff {r : ℝ} :
    IsRUniformConvex E r ↔ ∃ c, IsRUniformConvexWith E r c := Iff.rfl

theorem hasMidpointRUniformConvexity_def (r K : ℝ) :
    HasMidpointRUniformConvexity E r K ↔
      2 ≤ r ∧ 0 < K ∧ ∀ x y : E,
        ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ r + (2 * K)⁻¹ ^ r * ‖x - y‖ ^ r ≤ (‖x‖ ^ r + ‖y‖ ^ r) / 2 :=
  Iff.rfl

@[simp, grind =]
theorem hasMidpointRUniformConvexity_iff {r K : ℝ} :
    HasMidpointRUniformConvexity E r K ↔
      2 ≤ r ∧ 0 < K ∧ ∀ x y : E,
        ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ r + (2 * K)⁻¹ ^ r * ‖x - y‖ ^ r ≤ (‖x‖ ^ r + ‖y‖ ^ r) / 2 :=
  Iff.rfl

/-- Decreasing the positive constant `c` preserves `IsRUniformConvexWith`. -/
theorem IsRUniformConvexWith.mono {r c₁ c₂ : ℝ} (h : IsRUniformConvexWith E r c₂)
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) : IsRUniformConvexWith E r c₁ := by
  refine ⟨h.1, hc₁, fun w hw x y ↦ (h.2.2 w hw x y).trans ?_⟩
  have hnonneg : 0 ≤ w * (1 - w) * ‖x - y‖ ^ r :=
    mul_nonneg (mul_nonneg hw.1 (sub_nonneg.mpr hw.2)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hle : c₁ / 2 * (w * (1 - w) * ‖x - y‖ ^ r) ≤ c₂ / 2 * (w * (1 - w) * ‖x - y‖ ^ r) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc zero_le_two) hnonneg
  linarith

/-- Increasing the positive constant `K` preserves `HasMidpointRUniformConvexity`. -/
theorem HasMidpointRUniformConvexity.mono {r K₁ K₂ : ℝ}
    (h : HasMidpointRUniformConvexity E r K₁) (hK : K₁ ≤ K₂) :
    HasMidpointRUniformConvexity E r K₂ := by
  have hK₂ : 0 < K₂ := lt_of_lt_of_le h.2.1 hK
  refine ⟨h.1, hK₂, fun x y ↦ le_trans ?_ (h.2.2 x y)⟩
  have hinv : (2 * K₂)⁻¹ ≤ (2 * K₁)⁻¹ :=
    inv_anti₀ (mul_pos zero_lt_two h.2.1) (mul_le_mul_of_nonneg_left hK zero_le_two)
  have hpow : (2 * K₂)⁻¹ ^ r ≤ (2 * K₁)⁻¹ ^ r :=
    Real.rpow_le_rpow (inv_nonneg.mpr (mul_pos zero_lt_two hK₂).le) hinv (by linarith [h.1])
  have hterm : (2 * K₂)⁻¹ ^ r * ‖x - y‖ ^ r ≤ (2 * K₁)⁻¹ ^ r * ‖x - y‖ ^ r :=
    mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (norm_nonneg _) _)
  linarith

/-- A two-point midpoint $r$-uniformity inequality with constant `c / 8` yields
`HasMidpointRUniformConvexity E r ((8 / c) ^ r⁻¹ / 2)`. -/
theorem hasMidpointRUniformConvexity_of_midpoint {r c : ℝ} (hr : 2 ≤ r) (hc : 0 < c)
    (hmid : ∀ x y : E,
      ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ r ≤ (‖x‖ ^ r + ‖y‖ ^ r) / 2 - c / 8 * ‖x - y‖ ^ r) :
    HasMidpointRUniformConvexity E r ((8 / c) ^ r⁻¹ / 2) := by
  have hr₀ : 0 < r := by linarith
  have hK : 0 < (8 / c) ^ r⁻¹ / 2 :=
    div_pos (Real.rpow_pos_of_pos (div_pos (by norm_num) hc) _) zero_lt_two
  refine ⟨hr, hK, fun x y ↦ ?_⟩
  have hpow : (2 * ((8 / c) ^ r⁻¹ / 2))⁻¹ ^ r = c / 8 := by
    rw [show 2 * ((8 / c) ^ r⁻¹ / 2) = (8 / c) ^ r⁻¹ by ring, Real.inv_rpow (by positivity),
      ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hr₀.ne', Real.rpow_one, inv_div]
  rw [hpow]; linarith [hmid x y]

/-- Every $r$-uniformly convex space with constant `c` satisfies two-point midpoint $r$-uniform
convexity with constant `K = (8 / c) ^ r⁻¹ / 2` (so `8 / (2 * K) ^ r = c`). -/
theorem IsRUniformConvexWith.hasMidpointRUniformConvexity {r c : ℝ}
    (h : IsRUniformConvexWith E r c) :
    HasMidpointRUniformConvexity E r ((8 / c) ^ r⁻¹ / 2) := by
  refine hasMidpointRUniformConvexity_of_midpoint h.1 h.2.1 fun x y ↦ ?_
  have hw := h.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩ x y
  have hcomb : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = (2 : ℝ)⁻¹ • (x + y) := by
    rw [show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ← smul_add]
  rw [hcomb] at hw; linarith

/-- Two-point midpoint $r$-uniform convexity with constant `K` implies $r$-uniform convexity with
constant `4 / (2 * K) ^ r` for all `r ≥ 2`. -/
theorem HasMidpointRUniformConvexity.isRUniformConvexWith {r K : ℝ}
    (h : HasMidpointRUniformConvexity E r K) :
    IsRUniformConvexWith E r (4 / (2 * K) ^ r) := by
  obtain ⟨hr, hK, hmid⟩ := h
  have h2K : 0 < 2 * K := mul_pos zero_lt_two hK
  have hc_pos : 0 < 4 / (2 * K) ^ r := div_pos (by norm_num) (Real.rpow_pos_of_pos h2K r)
  have hc_eq : 4 / (2 * K) ^ r / 2 = 2 * (2 * K)⁻¹ ^ r := by
    rw [Real.inv_rpow h2K.le, div_eq_mul_inv]; ring
  have hhalf : ∀ w ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ x y : E,
      ‖(1 - w) • x + w • y‖ ^ r ≤
        (1 - w) * ‖x‖ ^ r + w * ‖y‖ ^ r - 4 / (2 * K) ^ r / 2 * w * (1 - w) * ‖x - y‖ ^ r := by
    intro w hw x y
    have hcomb : (1 - w) • x + w • y = (1 - 2 * w) • x + (2 * w) • ((2 : ℝ)⁻¹ • (x + y)) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, show 2 * w * 2⁻¹ = w by ring]; module
    have hrpow := (TauCeti.convexOn_norm_rpow (E := E) (by linarith : 1 ≤ r)).2
      (Set.mem_univ x) (Set.mem_univ ((2 : ℝ)⁻¹ • (x + y)))
      (by linarith [hw.2] : 0 ≤ 1 - 2 * w) (by linarith [hw.1] : 0 ≤ 2 * w) (by ring)
    simp only [smul_eq_mul] at hrpow
    rw [hcomb]
    have hw_le : w * (1 - w) ≤ w := mul_le_of_le_one_right hw.1 (by linarith [hw.1])
    have hsub_nn : 0 ≤ ‖x - y‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
    have hterm : 4 / (2 * K) ^ r / 2 * w * (1 - w) * ‖x - y‖ ^ r ≤
        2 * w * ((2 * K)⁻¹ ^ r * ‖x - y‖ ^ r) := by
      rw [hc_eq]
      calc 2 * (2 * K)⁻¹ ^ r * w * (1 - w) * ‖x - y‖ ^ r
          = 2 * (2 * K)⁻¹ ^ r * (w * (1 - w)) * ‖x - y‖ ^ r := by ring
        _ ≤ 2 * (2 * K)⁻¹ ^ r * w * ‖x - y‖ ^ r := by gcongr
        _ = 2 * w * ((2 * K)⁻¹ ^ r * ‖x - y‖ ^ r) := by ring
    nlinarith [mul_le_mul_of_nonneg_left (hmid x y) (by linarith [hw.1] : 0 ≤ 2 * w)]
  refine ⟨hr, hc_pos, fun w hw x y ↦ ?_⟩
  rcases le_total w (1 / 2) with hw12 | hw12
  · exact hhalf w ⟨hw.1, hw12⟩ x y
  · have hswap := hhalf (1 - w) ⟨sub_nonneg.mpr hw.2, by linarith⟩ y x
    have hcomb : (1 - (1 - w)) • y + (1 - w) • x = (1 - w) • x + w • y := by
      rw [sub_sub_cancel]; abel
    rw [hcomb, norm_sub_rev] at hswap
    linarith [hswap, show 4 / (2 * K) ^ r / 2 * (1 - w) * (1 - (1 - w)) * ‖x - y‖ ^ r =
      4 / (2 * K) ^ r / 2 * w * (1 - w) * ‖x - y‖ ^ r by ring]

/-- **Sharp `r = 2` upgrade**: two-point midpoint $2$-uniform convexity with constant `K` implies
global $2$-uniform convexity with the sharp constant `8 / (2 * K) ^ 2` across all `w ∈ [0, 1]`. -/
theorem HasMidpointRUniformConvexity.isRUniformConvexWith_two {K : ℝ}
    (h : HasMidpointRUniformConvexity E 2 K) :
    IsRUniformConvexWith E 2 (8 / (2 * K) ^ 2) := by
  obtain ⟨_, hK, hmid⟩ := h
  have h2K : 0 < 2 * K := mul_pos zero_lt_two hK
  have hc_pos : 0 < 8 / (2 * K) ^ 2 := div_pos (by norm_num) (pow_pos h2K 2)
  refine ⟨le_rfl, hc_pos, fun w hw x y ↦ ?_⟩
  let c : ℝ := 8 / (2 * K) ^ 2
  let ψ : ℝ → ℝ := fun u ↦ ‖(1 - u) • x + u • y‖ ^ 2 + c / 2 * u * (1 - u) * ‖x - y‖ ^ 2
  have hψ_cont : Continuous ψ := by
    have hline : Continuous (fun u : ℝ ↦ (1 - u) • x + u • y) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact (hline.norm.pow 2).add (by fun_prop)
  have hψ_mid : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ψ (midpoint ℝ s t) ≤ (ψ s + ψ t) / 2 := by
    intro s _ t _
    let m : ℝ := (s + t) / 2
    have hm_eq : midpoint ℝ s t = m := by
      rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, ← div_eq_inv_mul]
    let u₁ : E := (1 - s) • x + s • y
    let u₂ : E := (1 - t) • x + t • y
    have hu_mid : (2 : ℝ)⁻¹ • (u₁ + u₂) = (1 - m) • x + m • y := by
      dsimp [u₁, u₂, m]; module
    have hu_sub : u₁ - u₂ = (t - s) • (x - y) := by dsimp [u₁, u₂]; module
    have hmid_u := hmid u₁ u₂
    simp only [Real.rpow_two] at hmid_u
    rw [hu_mid, hu_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hmid_u
    have hα_c : ((2 * K)⁻¹) ^ 2 = c / 8 := by dsimp [c]; rw [inv_pow]; ring
    rw [hα_c] at hmid_u
    have hquad : m * (1 - m) - (s - t) ^ 2 / 4 = (s * (1 - s) + t * (1 - t)) / 2 := by
      dsimp [m]; ring
    have hmul := congrArg (fun z ↦ c / 2 * z * ‖x - y‖ ^ 2) hquad
    rw [hm_eq]; dsimp [ψ]; linarith
  have hchord := TauCeti.le_chord_of_midpoint hψ_cont.continuousOn.upperSemicontinuousOn hψ_mid hw
  have hψ0 : ψ 0 = ‖x‖ ^ 2 := by simp [ψ]
  have hψ1 : ψ 1 = ‖y‖ ^ 2 := by simp [ψ]
  rw [hψ0, hψ1] at hchord
  simp only [Real.rpow_two]; dsimp [ψ, c] at hchord; linarith

end RUniformConvexity

section NormedBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In any nontrivial $r$-uniformly convex real normed space, the constant `c` satisfies `c ≤ 2`. -/
theorem IsRUniformConvexWith.le_two [Nontrivial E] {r c : ℝ}
    (h : IsRUniformConvexWith E r c) : c ≤ 2 := by
  by_contra hc2
  push Not at hc2
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let w : ℝ := (c - 2) / (2 * c)
  have hc_pos : 0 < c := h.2.1
  have hw_pos : 0 < w := div_pos (by linarith) (by positivity)
  have hw_lt : w < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hineq := h.2.2 w ⟨hw_pos.le, hw_lt.le⟩ 0 u
  simp only [norm_zero, Real.zero_rpow (by linarith [h.1] : r ≠ 0), mul_zero, zero_add,
    smul_zero, zero_sub, norm_neg, hu, Real.one_rpow, mul_one] at hineq
  rw [norm_smul, Real.norm_of_nonneg hw_pos.le, hu, mul_one] at hineq
  have h0_le : 0 ≤ w ^ r := Real.rpow_nonneg hw_pos.le r
  have hw_rhs : w - c / 2 * w * (1 - w) < 0 := by
    have hval : 1 - c / 2 * (1 - w) = (2 - c) / 4 := by
      dsimp [w]; field_simp [hc_pos.ne']; ring
    rw [show w - c / 2 * w * (1 - w) = w * (1 - c / 2 * (1 - w)) by ring, hval]
    exact mul_neg_of_pos_of_neg hw_pos (by linarith)
  linarith

end NormedBounds

section IsometryAndInnerProduct

/-- Every submodule of an $r$-uniformly convex real seminormed space inherits the same constant. -/
theorem _root_.Submodule.isRUniformConvexWith {R E : Type*} [SMul ℝ R] [Ring R]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Module R E] [IsScalarTower ℝ R E]
    (s : Submodule R E) {r c : ℝ} (h : IsRUniformConvexWith E r c) :
    IsRUniformConvexWith s r c :=
  ⟨h.1, h.2.1, fun w hw x y ↦ h.2.2 w hw (x : E) (y : E)⟩

/-- Every submodule of a space with `HasMidpointRUniformConvexity` inherits the same constant. -/
theorem _root_.Submodule.hasMidpointRUniformConvexity {R E : Type*} [SMul ℝ R] [Ring R]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Module R E] [IsScalarTower ℝ R E]
    (s : Submodule R E) {r K : ℝ} (h : HasMidpointRUniformConvexity E r K) :
    HasMidpointRUniformConvexity s r K :=
  ⟨h.1, h.2.1, fun x y ↦ h.2.2 (x : E) (y : E)⟩

/-- Real-linear isometric embeddings pull back `IsRUniformConvexWith`. -/
theorem _root_.LinearIsometry.isRUniformConvexWith {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗᵢ[ℝ] F) {r c : ℝ}
    (h : IsRUniformConvexWith F r c) : IsRUniformConvexWith E r c := by
  refine ⟨h.1, h.2.1, fun w hw x y ↦ ?_⟩
  simpa only [← map_smul, ← map_add, ← map_sub, f.norm_map] using h.2.2 w hw (f x) (f y)

/-- Real-linear isometric embeddings pull back `HasMidpointRUniformConvexity`. -/
theorem _root_.LinearIsometry.hasMidpointRUniformConvexity {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗᵢ[ℝ] F) {r K : ℝ}
    (h : HasMidpointRUniformConvexity F r K) : HasMidpointRUniformConvexity E r K := by
  refine ⟨h.1, h.2.1, fun x y ↦ ?_⟩
  simpa only [← map_smul, ← map_add, ← map_sub, f.norm_map] using h.2.2 (f x) (f y)

/-- Real-linear isometric equivalences preserve `IsRUniformConvexWith`. -/
theorem _root_.LinearIsometryEquiv.isRUniformConvexWith_iff {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E ≃ₗᵢ[ℝ] F) {r c : ℝ} :
    IsRUniformConvexWith E r c ↔ IsRUniformConvexWith F r c :=
  ⟨f.symm.toLinearIsometry.isRUniformConvexWith, f.toLinearIsometry.isRUniformConvexWith⟩

/-- Real-linear isometric equivalences preserve `HasMidpointRUniformConvexity`. -/
theorem _root_.LinearIsometryEquiv.hasMidpointRUniformConvexity_iff {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E ≃ₗᵢ[ℝ] F) {r K : ℝ} :
    HasMidpointRUniformConvexity E r K ↔ HasMidpointRUniformConvexity F r K :=
  ⟨f.symm.toLinearIsometry.hasMidpointRUniformConvexity,
    f.toLinearIsometry.hasMidpointRUniformConvexity⟩

end IsometryAndInnerProduct

end NormedSpace

namespace InnerProductSpace

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact weighted quadratic identity in a real inner product space:
`‖(1 - w) • x + w • y‖ ^ 2 = (1 - w) * ‖x‖ ^ 2 + w * ‖y‖ ^ 2 - w * (1 - w) * ‖x - y‖ ^ 2`. -/
theorem norm_one_sub_smul_add_smul_sq_real (w : ℝ) (x y : H) :
    ‖(1 - w) • x + w • y‖ ^ 2 =
      (1 - w) * ‖x‖ ^ 2 + w * ‖y‖ ^ 2 - w * (1 - w) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real, mul_pow, mul_pow,
    sq_abs, sq_abs]
  ring

/-- Every real inner product space is $2$-uniformly convex with the sharp constant `c = 2`. -/
theorem isRUniformConvexWith_two_two : NormedSpace.IsRUniformConvexWith H 2 2 := by
  refine ⟨le_rfl, two_pos, fun w _ x y ↦ ?_⟩
  simp only [Real.rpow_two]
  rw [norm_one_sub_smul_add_smul_sq_real]
  ring_nf; rfl

/-- Every real inner product space satisfies two-point midpoint $2$-uniform convexity with constant
`K = 1`. -/
theorem hasMidpointRUniformConvexity_two_one :
    NormedSpace.HasMidpointRUniformConvexity H 2 1 := by
  refine ⟨le_rfl, one_pos, fun x y ↦ ?_⟩
  simp only [Real.rpow_two]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hpar := parallelogram_law_with_norm ℝ x y
  nlinarith [hpar]

end InnerProductSpace

/-! ### Quantitative equivalence with power-type modulus of convexity -/

namespace NormedSpace

section ModulusEquivalence

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- An $r$-uniformly convex space with constant `c` admits the power-type lower bound
`(ε / C) ^ r ≤ TauCeti.modulusOfConvexity E (2 * ε)` for `ε ∈ (0, 1]`, with
`C = max 1 ((2 * r / c) ^ r⁻¹)`. -/
theorem IsRUniformConvexWith.le_modulusOfConvexity {r c : ℝ} (h : IsRUniformConvexWith E r c)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    (ε / max 1 ((2 * r / c) ^ r⁻¹)) ^ r ≤ TauCeti.modulusOfConvexity E (2 * ε) := by
  obtain ⟨hr, hc, hineq⟩ := h
  have hr₀ : 0 < r := by linarith
  set C : ℝ := max 1 ((2 * r / c) ^ r⁻¹)
  have hC_ge_one : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge_one
  have h2rc_pos : 0 < 2 * r / c := div_pos (mul_pos zero_lt_two hr₀) hc
  have hCr : 2 * r / c ≤ C ^ r := by
    calc 2 * r / c = ((2 * r / c) ^ r⁻¹) ^ r := by
          rw [← Real.rpow_mul h2rc_pos.le, inv_mul_cancel₀ hr₀.ne', Real.rpow_one]
      _ ≤ C ^ r := Real.rpow_le_rpow (Real.rpow_nonneg h2rc_pos.le _) (le_max_right _ _) hr₀.le
  have hpow_le_one : (ε / C) ^ r ≤ 1 :=
    Real.rpow_le_one (div_nonneg hε.1.le hC_pos.le) ((div_le_one hC_pos).mpr (hε.2.trans hC_ge_one))
      hr₀.le
  rw [TauCeti.le_modulusOfConvexity_iff]
  refine ⟨hpow_le_one, fun x y hx hy hxy ↦ ?_⟩
  have hmid := hineq (1 / 2) ⟨by norm_num, by norm_num⟩ x y
  have hcomb : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = (2 : ℝ)⁻¹ • (x + y) := by
    rw [show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ← smul_add]
  rw [hcomb] at hmid
  set u : ℝ := ‖x + y‖ / 2
  have hu_norm : ‖(2 : ℝ)⁻¹ • (x + y)‖ = u := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  have hx_pow : ‖x‖ ^ r ≤ 1 := Real.rpow_le_one (norm_nonneg x) hx hr₀.le
  have hy_pow : ‖y‖ ^ r ≤ 1 := Real.rpow_le_one (norm_nonneg y) hy hr₀.le
  have h2_pow : (4 : ℝ) ≤ (2 : ℝ) ^ r := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ r := Real.rpow_le_rpow_of_exponent_le one_le_two hr
  have h2e_pow : 4 * ε ^ r ≤ (2 * ε) ^ r := by
    rw [Real.mul_rpow zero_le_two hε.1.le]
    exact mul_le_mul_of_nonneg_right h2_pow (Real.rpow_nonneg hε.1.le r)
  have hu_pow : u ^ r ≤ 1 - c / 2 * ε ^ r := by
    rw [hu_norm] at hmid
    have hcoeff : c / 2 * (1 / 2 : ℝ) * (1 - 1 / 2) = c / 8 := by ring
    rw [hcoeff] at hmid
    have hc8 : c / 8 * (4 * ε ^ r) ≤ c / 8 * ‖x - y‖ ^ r :=
      mul_le_mul_of_nonneg_left
        (h2e_pow.trans (Real.rpow_le_rpow (by linarith [hε.1]) hxy hr₀.le)) (by positivity)
    linarith
  have htan := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow (p := r) (u := u) (v := 1)
    (by linarith) (div_nonneg (norm_nonneg _) zero_le_two) zero_le_one
  rw [Real.one_rpow, Real.one_rpow, mul_one] at htan
  have h1u : c / (2 * r) * ε ^ r ≤ 1 - u := by
    have h1r : c / 2 * ε ^ r ≤ r * (1 - u) := by linarith
    have hdiv := (div_le_iff₀ hr₀).mpr (by linarith : c / 2 * ε ^ r ≤ (1 - u) * r)
    linarith [show (c / 2 * ε ^ r) / r = c / (2 * r) * ε ^ r by ring]
  have hC_bound : (ε / C) ^ r ≤ c / (2 * r) * ε ^ r := by
    rw [Real.div_rpow hε.1.le hC_pos.le, div_eq_mul_inv, mul_comm (ε ^ r) (C ^ r)⁻¹]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε.1.le r)
    calc (C ^ r)⁻¹ ≤ (2 * r / c)⁻¹ := inv_anti₀ h2rc_pos hCr
      _ = c / (2 * r) := by rw [inv_div]
  exact hC_bound.trans h1u

/-- Every $r$-uniformly convex real seminormed space is a `UniformConvexSpace`. -/
theorem IsRUniformConvexWith.uniformConvexSpace {r c : ℝ} (h : IsRUniformConvexWith E r c) :
    UniformConvexSpace E := by
  rw [TauCeti.uniformConvexSpace_iff_modulusOfConvexity_pos]
  intro ε hε
  let C : ℝ := max 1 ((2 * r / c) ^ r⁻¹)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ε₀ : ℝ := min (ε / 2) 1
  have hε₀ : ε₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min (half_pos hε) zero_lt_one, min_le_right _ _⟩
  exact (Real.rpow_pos_of_pos (div_pos hε₀.1 hC_pos) r).trans_le
    ((h.le_modulusOfConvexity hε₀).trans
      (TauCeti.monotone_modulusOfConvexity E (by linarith [min_le_left (ε / 2) 1])))

/-- Every $r$-uniformly convex real seminormed space (`IsRUniformConvex E r`) is a
`UniformConvexSpace`. -/
theorem IsRUniformConvex.uniformConvexSpace {r : ℝ} (h : IsRUniformConvex E r) :
    UniformConvexSpace E :=
  let ⟨_, hc⟩ := h
  hc.uniformConvexSpace

/-- Every $r$-uniformly convex real normed space is strictly convex. -/
theorem IsRUniformConvexWith.strictConvexSpace {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {r c : ℝ} (h : IsRUniformConvexWith F r c) : StrictConvexSpace ℝ F :=
  let _ : UniformConvexSpace F := h.uniformConvexSpace
  inferInstance

private lemma clarkson_real_midpoint {r : ℝ} (hr : 2 ≤ r) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 + t) / 2) ^ r + ((1 - t) / 2) ^ r ≤ (1 + t ^ r) / 2 := by
  have hcl := TauCeti.norm_add_rpow_add_norm_sub_rpow_le hr (1 : ℝ) t
  rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg ht0,
    Real.norm_of_nonneg (by linarith : 0 ≤ 1 + t),
    Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t), Real.one_rpow] at hcl
  have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    calc (2 : ℝ) ^ r = (2 : ℝ) ^ (1 + (r - 1)) := by ring_nf
      _ = 2 ^ (1 : ℝ) * 2 ^ (r - 1) := Real.rpow_add zero_lt_two 1 (r - 1)
      _ = 2 * 2 ^ (r - 1) := by rw [Real.rpow_one]
  rw [Real.div_rpow (by linarith) zero_le_two, Real.div_rpow (by linarith) zero_le_two,
    ← add_div, div_le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two r) zero_lt_two, h2r]
  linarith

private lemma unit_sphere_midpoint_rpow_bound {r C : ℝ} (hr : 2 ≤ r) (hC : 0 < C)
    (hsphere : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      2 * ε ≤ ‖u - v‖ → ‖u + v‖ / 2 ≤ 1 - (ε / C) ^ r)
    {x y : E} (hyx : ‖y‖ ≤ ‖x‖) :
    ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ r + 2⁻¹ * (16 * max C 1)⁻¹ ^ r * ‖x - y‖ ^ r ≤
      (‖x‖ ^ r + ‖y‖ ^ r) / 2 := by
  set C₁ : ℝ := max C 1
  have hC₁_ge : 1 ≤ C₁ := le_max_right _ _
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge
  have hC_le : C ≤ C₁ := le_max_left _ _
  have hr₀ : 0 < r := by linarith
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · have hy0 : ‖y‖ = 0 := le_antisymm (hyx.trans hx0.symm.le) (norm_nonneg y)
    have hadd0 : ‖(2 : ℝ)⁻¹ • (x + y)‖ = 0 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        le_antisymm ((norm_add_le x y).trans (by rw [← hx0, hy0, add_zero])) (norm_nonneg _),
        mul_zero]
    have hsub0 : ‖x - y‖ = 0 :=
      le_antisymm ((norm_sub_le x y).trans (by rw [← hx0, hy0, add_zero])) (norm_nonneg _)
    rw [hadd0, hsub0, ← hx0, hy0, Real.zero_rpow hr₀.ne']
    norm_num
  · let x' : E := ‖x‖⁻¹ • x
    let y' : E := ‖x‖⁻¹ • y
    have hx'_norm : ‖x'‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    let t : ℝ := ‖y'‖
    have ht0 : 0 ≤ t := norm_nonneg _
    have ht1 : t ≤ 1 := by
      dsimp [t, y']
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_le_iff₀ hx_pos,
        mul_one]
      exact hyx
    let d : ℝ := ‖x' - y'‖
    have hd0 : 0 ≤ d := norm_nonneg _
    have hd2 : d ≤ 2 := by
      calc d ≤ ‖x'‖ + ‖y'‖ := norm_sub_le _ _
        _ = 1 + t := by rw [hx'_norm]
        _ ≤ 2 := by linarith
    let M : ℝ := ‖(2 : ℝ)⁻¹ • (x' + y')‖
    have hM0 : 0 ≤ M := norm_nonneg _
    have hM_eq : M = ‖x' + y'‖ / 2 := by
      rw [show M = ‖(2 : ℝ)⁻¹ • (x' + y')‖ from rfl, norm_smul,
        Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    have hM_le : M ≤ (1 + t) / 2 := by
      calc M = ‖x' + y'‖ / 2 := hM_eq
        _ ≤ (‖x'‖ + ‖y'‖) / 2 := div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
        _ = (1 + t) / 2 := by rw [hx'_norm]
    have hmain' : M ^ r + 2⁻¹ * (16 * C₁)⁻¹ ^ r * d ^ r ≤ (1 + t ^ r) / 2 := by
      rcases eq_or_lt_of_le hd0 with hd_eq | hd_pos
      · rw [← hd_eq, Real.zero_rpow hr₀.ne', mul_zero, add_zero]
        calc M ^ r ≤ ((1 + t) / 2) ^ r := Real.rpow_le_rpow hM0 hM_le hr₀.le
          _ ≤ (1 + t ^ r) / 2 := by
              have h := clarkson_real_midpoint hr ht0 ht1
              linarith [Real.rpow_nonneg (by linarith : 0 ≤ (1 - t) / 2) r]
      · by_cases hcase : d / 4 ≤ 1 - t
        · have hα_le : 2⁻¹ * (16 * C₁)⁻¹ ^ r * d ^ r ≤ ((1 - t) / 2) ^ r := by
            have hd8_pow : (d / 8) ^ r ≤ ((1 - t) / 2) ^ r :=
              Real.rpow_le_rpow (by positivity) (by linarith : d / 8 ≤ (1 - t) / 2) hr₀.le
            have hc_le : (16 * C₁)⁻¹ ≤ 8⁻¹ :=
              inv_anti₀ (by norm_num) (by linarith : (8 : ℝ) ≤ 16 * C₁)
            have hcpow : (16 * C₁)⁻¹ ^ r ≤ 8⁻¹ ^ r :=
              Real.rpow_le_rpow (by positivity) hc_le hr₀.le
            calc 2⁻¹ * (16 * C₁)⁻¹ ^ r * d ^ r
                ≤ 1 * 8⁻¹ ^ r * d ^ r := by gcongr; linarith
              _ = (d / 8) ^ r := by
                    rw [one_mul, mul_comm, Real.div_rpow hd0 (by norm_num), div_eq_mul_inv,
                      Real.inv_rpow (by norm_num)]
              _ ≤ ((1 - t) / 2) ^ r := hd8_pow
          calc M ^ r + 2⁻¹ * (16 * C₁)⁻¹ ^ r * d ^ r
              ≤ ((1 + t) / 2) ^ r + ((1 - t) / 2) ^ r :=
                add_le_add (Real.rpow_le_rpow hM0 hM_le hr₀.le) hα_le
            _ ≤ (1 + t ^ r) / 2 := clarkson_real_midpoint hr ht0 ht1
        · push Not at hcase
          have ht_gt : 1 / 2 < t := by linarith
          have ht_pos : 0 < t := lt_trans (by norm_num) ht_gt
          let yhat : E := t⁻¹ • y'
          have hyhat_norm : ‖yhat‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le),
              inv_mul_cancel₀ ht_pos.ne']
          have hyhat_dist : ‖yhat - y'‖ = 1 - t := by
            have hsub : yhat - y' = (t⁻¹ - 1) • y' := by rw [sub_smul, one_smul]
            rw [hsub, norm_smul,
              Real.norm_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ ht_pos).mpr ht1))]
            change (t⁻¹ - 1) * t = 1 - t
            field_simp [ht_pos.ne']
          have hsep : 2 * (d / 4) ≤ ‖x' - yhat‖ := by
            have htri : d ≤ ‖x' - yhat‖ + ‖yhat - y'‖ := by
              simpa [sub_add_sub_cancel, norm_sub_rev yhat y'] using
                norm_sub_le (x' - yhat) (y' - yhat)
            linarith
          have hsph := hsphere x' yhat hx'_norm hyhat_norm (d / 4)
            ⟨by linarith, by linarith⟩ hsep
          let Δ : ℝ := (d / (4 * C₁)) ^ r
          have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos (div_pos hd_pos (by positivity)) r
          have hΔ_le_half_pow : Δ ≤ (2⁻¹ : ℝ) ^ r := by
            apply Real.rpow_le_rpow (by positivity) _ hr₀.le
            rw [div_le_iff₀ (by positivity)]; linarith
          have hΔ_le_C : Δ ≤ (d / 4 / C) ^ r := by
            apply Real.rpow_le_rpow (by positivity) _ hr₀.le
            rw [show d / (4 * C₁) = (d / 4) / C₁ by ring]
            exact div_le_div_of_nonneg_left (by positivity) hC hC_le
          have hsph' : ‖x' + yhat‖ / 2 ≤ 1 - Δ := hsph.trans (by linarith)
          have hsum_comb : x' + y' = (1 - t) • x' + t • (x' + yhat) := by
            have hty : t • yhat = y' := smul_inv_smul₀ ht_pos.ne' y'
            rw [sub_smul, one_smul, smul_add, hty]; abel
          let A : ℝ := (1 + t) / 2
          have hA_gt : 3 / 4 < A := by dsimp [A]; linarith
          have hM_bound : M ≤ A - Δ / 2 := by
            have htri : ‖x' + y'‖ ≤ (1 - t) * ‖x'‖ + t * ‖x' + yhat‖ := by
              rw [hsum_comb]
              calc ‖(1 - t) • x' + t • (x' + yhat)‖
                  ≤ ‖(1 - t) • x'‖ + ‖t • (x' + yhat)‖ := norm_add_le _ _
                _ = (1 - t) * ‖x'‖ + t * ‖x' + yhat‖ := by
                    rw [norm_smul (1 - t) x', norm_smul t (x' + yhat),
                      Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht_pos.le]
            have hM_le1 : M ≤ (1 - t) / 2 + t * (1 - Δ) := by
              rw [hM_eq, hx'_norm, mul_one] at *
              linarith [mul_le_mul_of_nonneg_left hsph' ht_pos.le]
            have hM_le2 : (1 - t) / 2 + t * (1 - Δ) ≤ A - Δ / 2 := by
              have ht_Δ : (1 / 2 : ℝ) * Δ ≤ t * Δ := mul_le_mul_of_nonneg_right ht_gt.le hΔ_pos.le
              dsimp [A]; linarith
            exact hM_le1.trans hM_le2
          have hAr_gap : 2⁻¹ * (16 * C₁)⁻¹ ^ r * d ^ r ≤ A ^ r - M ^ r := by
            have hα_Δ : 2⁻¹ * (16 * C₁)⁻¹ ^ r * d ^ r = 2⁻¹ * (4⁻¹ : ℝ) ^ r * Δ := by
              dsimp [Δ]
              rw [Real.div_rpow hd0 (by positivity), Real.inv_rpow (by positivity),
                Real.inv_rpow (by norm_num), Real.mul_rpow (by norm_num) hC₁_pos.le,
                show (16 : ℝ) = 4 * 4 by norm_num, Real.mul_rpow zero_le_four zero_le_four,
                Real.mul_rpow zero_le_four hC₁_pos.le]
              field_simp [(Real.rpow_pos_of_pos zero_lt_four r).ne',
                (Real.rpow_pos_of_pos hC₁_pos r).ne']
            rw [hα_Δ]
            by_cases hM_half : M ≤ A / 2
            · have hM_pow : M ^ r ≤ (A / 2) ^ r := Real.rpow_le_rpow hM0 hM_half hr₀.le
              have hA2_pow : (A / 2) ^ r ≤ A ^ r / 4 := by
                rw [Real.div_rpow (by linarith : 0 ≤ A) zero_le_two]
                have h2r : (4 : ℝ) ≤ (2 : ℝ) ^ r := by
                  calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
                    _ ≤ (2 : ℝ) ^ r := Real.rpow_le_rpow_of_exponent_le one_le_two hr
                exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) r)
                  (by norm_num) h2r
              have hA_pow : (2⁻¹ : ℝ) ^ r ≤ A ^ r :=
                Real.rpow_le_rpow (by norm_num) (by linarith) hr₀.le
              have h4r_le : (4⁻¹ : ℝ) ^ r ≤ 1 :=
                Real.rpow_le_one (by norm_num) (by norm_num) hr₀.le
              calc 2⁻¹ * (4⁻¹ : ℝ) ^ r * Δ
                  ≤ 2⁻¹ * 1 * (2⁻¹ : ℝ) ^ r := by gcongr
                _ ≤ 3 / 4 * A ^ r := by linarith
                _ ≤ A ^ r - M ^ r := by linarith
            · push Not at hM_half
              have hM_gt : (4⁻¹ : ℝ) < M := by linarith
              have htan := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow (p := r)
                (u := A) (v := M) (by linarith) (by linarith) hM0
              have hM_pow1 : (4⁻¹ : ℝ) ^ r ≤ r * M ^ (r - 1) := by
                have hM_pow_sub : (4⁻¹ : ℝ) ^ (r - 1) ≤ M ^ (r - 1) :=
                  Real.rpow_le_rpow (by norm_num) hM_gt.le (by linarith)
                have h4_le : (4⁻¹ : ℝ) ^ r ≤ (4⁻¹ : ℝ) ^ (r - 1) :=
                  Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
                calc (4⁻¹ : ℝ) ^ r ≤ 1 * (4⁻¹ : ℝ) ^ (r - 1) := by simpa using h4_le
                  _ ≤ r * M ^ (r - 1) := mul_le_mul (by linarith) hM_pow_sub (by positivity)
                      (by positivity)
              have hmul_gap : 2⁻¹ * (4⁻¹ : ℝ) ^ r * Δ ≤ r * M ^ (r - 1) * (A - M) := by
                calc 2⁻¹ * (4⁻¹ : ℝ) ^ r * Δ ≤ 2⁻¹ * (r * M ^ (r - 1)) * Δ := by gcongr
                  _ = r * M ^ (r - 1) * (Δ / 2) := by ring
                  _ ≤ r * M ^ (r - 1) * (A - M) := by gcongr; linarith
              linarith
          have hA_pow_le : A ^ r ≤ (1 + t ^ r) / 2 := by
            have h := clarkson_real_midpoint hr ht0 ht1
            linarith [Real.rpow_nonneg (by linarith : 0 ≤ (1 - t) / 2) r]
          linarith
    have hscale : ‖x‖ ^ r * (M ^ r + 2⁻¹ * (16 * C₁)⁻¹ ^ r * d ^ r) ≤
        ‖x‖ ^ r * ((1 + t ^ r) / 2) :=
      mul_le_mul_of_nonneg_left hmain' (Real.rpow_nonneg hx_pos.le r)
    have hlhs1 : ‖x‖ ^ r * M ^ r = ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ r := by
      rw [← Real.mul_rpow hx_pos.le hM0]
      congr 1; rw [hM_eq]; dsimp [x', y']
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [hx_pos.ne']
    have hlhs2 : ‖x‖ ^ r * (2⁻¹ * (16 * C₁)⁻¹ ^ r * d ^ r) =
        2⁻¹ * (16 * C₁)⁻¹ ^ r * ‖x - y‖ ^ r := by
      rw [show ‖x‖ ^ r * (2⁻¹ * (16 * C₁)⁻¹ ^ r * d ^ r) =
        2⁻¹ * (16 * C₁)⁻¹ ^ r * (‖x‖ ^ r * d ^ r) by ring, ← Real.mul_rpow hx_pos.le hd0]
      congr 2; dsimp [d, x', y']
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        mul_inv_cancel_left₀ hx_pos.ne']
    have hrhs : ‖x‖ ^ r * ((1 + t ^ r) / 2) = (‖x‖ ^ r + ‖y‖ ^ r) / 2 := by
      have hxt : ‖x‖ * t = ‖y‖ := by
        dsimp [t, y']
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
          mul_inv_cancel_left₀ hx_pos.ne']
      calc ‖x‖ ^ r * ((1 + t ^ r) / 2) = (‖x‖ ^ r + (‖x‖ * t) ^ r) / 2 := by
            rw [Real.mul_rpow hx_pos.le ht0]; ring
        _ = (‖x‖ ^ r + ‖y‖ ^ r) / 2 := by rw [hxt]
    rw [mul_add, hlhs1, hlhs2, hrhs] at hscale
    exact hscale

/-- **Converse power-type criterion**: a sphere modulus lower bound
`‖u + v‖ / 2 ≤ 1 - (ε / C) ^ r` on unit vectors separated by `‖u - v‖ ≥ 2 * ε` implies
`IsRUniformConvexWith E r (2 * (16 * max C 1)⁻¹ ^ r)`. -/
theorem isRUniformConvexWith_of_sphere_modulus_bound {r C : ℝ} (hr : 2 ≤ r) (hC : 0 < C)
    (hsphere : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      2 * ε ≤ ‖u - v‖ → ‖u + v‖ / 2 ≤ 1 - (ε / C) ^ r) :
    IsRUniformConvexWith E r (2 * (16 * max C 1)⁻¹ ^ r) := by
  set C₁ : ℝ := max C 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hr₀ : 0 < r := by linarith
  have hc₀ : 0 < 4 * (16 * C₁)⁻¹ ^ r := by positivity
  have hmid := hasMidpointRUniformConvexity_of_midpoint (E := E) hr hc₀ fun x y ↦ by
    rw [show 4 * (16 * C₁)⁻¹ ^ r / 8 = 2⁻¹ * (16 * C₁)⁻¹ ^ r by ring]
    rcases le_total ‖y‖ ‖x‖ with hyx | hxy
    · linarith [unit_sphere_midpoint_rpow_bound hr hC hsphere hyx]
    · have hswap := unit_sphere_midpoint_rpow_bound hr hC hsphere hxy
      rw [add_comm y x, norm_sub_rev y x, add_comm (‖y‖ ^ r)] at hswap
      linarith
  have huc := hmid.isRUniformConvexWith
  have hc_eq : 4 / (2 * ((8 / (4 * (16 * C₁)⁻¹ ^ r)) ^ r⁻¹ / 2)) ^ r = 2 * (16 * C₁)⁻¹ ^ r := by
    rw [show 2 * ((8 / (4 * (16 * C₁)⁻¹ ^ r)) ^ r⁻¹ / 2) =
      (8 / (4 * (16 * C₁)⁻¹ ^ r)) ^ r⁻¹ by ring,
      ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hr₀.ne', Real.rpow_one]
    field_simp [(by positivity : (16 * C₁)⁻¹ ^ r ≠ 0)]
    ring
  rwa [hc_eq] at huc

/-- **Power-type modulus equivalence**: if `(ε / C) ^ r ≤ TauCeti.modulusOfConvexity E (2 * ε)`
for all `ε ∈ (0, 1]`, then `IsRUniformConvex E r`. -/
theorem isRUniformConvex_of_le_modulusOfConvexity {r C : ℝ} (hr : 2 ≤ r) (hC : 0 < C)
    (hmod : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, (ε / C) ^ r ≤ TauCeti.modulusOfConvexity E (2 * ε)) :
    IsRUniformConvex E r := by
  refine ⟨2 * (16 * max C 1)⁻¹ ^ r,
    isRUniformConvexWith_of_sphere_modulus_bound hr hC fun u v hu hv ε hε huv ↦ ?_⟩
  have h1 := (hmod ε hε).trans (TauCeti.modulusOfConvexity_le E hu.le hv.le huv)
  linarith

end ModulusEquivalence

/-! ### Metric projections in $r$-uniformly convex Banach spaces -/

section MetricProjection

variable {E : Type*} [NormedAddCommGroup E]

/-- **Existence and uniqueness of metric projections** onto nonempty closed convex subsets of a
complete $r$-uniformly convex real Banach space. -/
theorem existsUnique_metricProj [NormedSpace ℝ E] [CompleteSpace E] {r c : ℝ}
    (hE : IsRUniformConvexWith E r c) {C : Set E} (hC : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x : E) :
    ∃! p : E, p ∈ C ∧ ∀ y ∈ C, ‖x - p‖ ≤ ‖x - y‖ := by
  have hr₀ : 0 < r := by linarith [hE.1]
  have hc_pos : 0 < c := hE.2.1
  let d : ℝ := infDist x C
  have hd_nonneg : 0 ≤ d := infDist_nonneg
  have hmid_bound : ∀ y ∈ C, ∀ z ∈ C,
      d ^ r + c / 8 * ‖y - z‖ ^ r ≤ (‖x - y‖ ^ r + ‖x - z‖ ^ r) / 2 := by
    intro y hy z hz
    have hm_mem : (2 : ℝ)⁻¹ • (y + z) ∈ C := by
      have hc := hconv hy hz (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      simpa only [smul_add, one_div] using hc
    have hd_le : d ≤ ‖(2 : ℝ)⁻¹ • ((x - y) + (x - z))‖ := by
      have hcomb : (2 : ℝ)⁻¹ • ((x - y) + (x - z)) = x - (2 : ℝ)⁻¹ • (y + z) := by
        rw [smul_add, smul_sub, smul_sub, smul_add]
        have hhalf : (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • x = x := by rw [← add_smul]; norm_num
        calc (2 : ℝ)⁻¹ • x - (2 : ℝ)⁻¹ • y + ((2 : ℝ)⁻¹ • x - (2 : ℝ)⁻¹ • z)
            = ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • x) - ((2 : ℝ)⁻¹ • y + (2 : ℝ)⁻¹ • z) := by abel
          _ = x - ((2 : ℝ)⁻¹ • y + (2 : ℝ)⁻¹ • z) := by rw [hhalf]
      rw [hcomb, ← dist_eq_norm]
      exact infDist_le_dist_of_mem hm_mem
    have hdpow : d ^ r ≤ ‖(2 : ℝ)⁻¹ • ((x - y) + (x - z))‖ ^ r :=
      Real.rpow_le_rpow hd_nonneg hd_le hr₀.le
    have hmid := hE.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩ (x - y) (x - z)
    have hcomb1 : (1 - (1 / 2 : ℝ)) • (x - y) + (1 / 2 : ℝ) • (x - z) =
        (2 : ℝ)⁻¹ • ((x - y) + (x - z)) := by
      rw [show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ← smul_add]
    have hsub1 : (x - y) - (x - z) = z - y := by abel
    rw [hcomb1, hsub1] at hmid
    have hpow_le := hdpow.trans hmid
    rw [norm_sub_rev z y] at hpow_le
    linarith [hpow_le]
  have hex : ∀ n : ℕ, ∃ u ∈ C, ‖x - u‖ < d + 1 / ((n : ℝ) + 1) := fun n ↦ by
    simpa only [dist_eq_norm] using (infDist_lt_iff hC).mp (lt_add_of_pos_right d (by positivity))
  choose u hu_mem hu_dist using hex
  have hlim_dist : Tendsto (fun n : ℕ ↦ ‖x - u n‖) atTop (𝓝 d) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using
        (tendsto_const_nhds (x := d)).add tendsto_one_div_add_atTop_nhds_zero_nat) ?_ ?_
    · intro n; simpa only [dist_eq_norm] using infDist_le_dist_of_mem (hu_mem n)
    · intro n; simpa only [one_div] using (hu_dist n).le
  have hlim_rpow : Tendsto (fun n : ℕ ↦ ‖x - u n‖ ^ r) atTop (𝓝 (d ^ r)) :=
    (Real.continuous_rpow_const hr₀.le).tendsto d |>.comp hlim_dist
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hεr : 0 < c / 8 * ε ^ r := mul_pos (div_pos hc_pos (by norm_num))
      (Real.rpow_pos_of_pos hε r)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_rpow) (c / 8 * ε ^ r) hεr
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' : ‖x - u m‖ ^ r - d ^ r < c / 8 * ε ^ r :=
      (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN m hm)
    have hn' : ‖x - u n‖ ^ r - d ^ r < c / 8 * ε ^ r :=
      (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn)
    have hmid_mn := hmid_bound (u m) (hu_mem m) (u n) (hu_mem n)
    have hrpow_lt : ‖u m - u n‖ ^ r < ε ^ r :=
      lt_of_mul_lt_mul_left (by linarith : c / 8 * ‖u m - u n‖ ^ r < c / 8 * ε ^ r)
        (div_pos hc_pos (by norm_num)).le
    rw [dist_eq_norm]
    by_contra! hle
    exact hrpow_lt.not_ge (Real.rpow_le_rpow hε.le hle hr₀.le)
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hp_mem : p ∈ C := hclosed.mem_of_tendsto hp_lim (Eventually.of_forall hu_mem)
  have hp_dist : ‖x - p‖ = d := by
    have htend : Tendsto (fun n : ℕ ↦ ‖x - u n‖) atTop (𝓝 ‖x - p‖) :=
      (continuous_const.sub continuous_id).norm.tendsto p |>.comp hp_lim
    exact tendsto_nhds_unique htend hlim_dist
  refine ⟨p, ⟨hp_mem, fun y hy ↦ ?_⟩, fun q ⟨hq_mem, hq_le⟩ ↦ ?_⟩
  · rw [hp_dist, ← dist_eq_norm]; exact infDist_le_dist_of_mem hy
  · have hq_dist : ‖x - q‖ ≤ d :=
      (le_infDist hC).mpr fun y hy ↦ by rw [dist_eq_norm]; exact hq_le y hy
    have hmid_pq := hmid_bound p hp_mem q hq_mem
    have hp_pow : ‖x - p‖ ^ r ≤ d ^ r := Real.rpow_le_rpow (norm_nonneg _) hp_dist.le hr₀.le
    have hq_pow : ‖x - q‖ ^ r ≤ d ^ r := Real.rpow_le_rpow (norm_nonneg _) hq_dist hr₀.le
    have hsub_pow : ‖p - q‖ ^ r = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right
          (by linarith : c / 8 * ‖p - q‖ ^ r ≤ 0) (div_pos hc_pos (by norm_num)))
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hsub_zero : ‖p - q‖ = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) r).ne' hsub_pow
    exact (sub_eq_zero.mp (norm_eq_zero.mp hsub_zero)).symm

/-- The **metric projection** onto a subset `C : Set E`, returning the unique best approximation
when it exists and `x` otherwise. -/
@[expose] noncomputable def metricProj (C : Set E) (x : E) : E := by
  classical
  exact if h : ∃! p : E, p ∈ C ∧ ∀ y ∈ C, ‖x - p‖ ≤ ‖x - y‖ then h.choose else x

/-- Defining formula for `NormedSpace.metricProj`. -/
theorem metricProj_def (C : Set E) (x : E) :
    metricProj C x = by
      classical
      exact if h : ∃! p : E, p ∈ C ∧ ∀ y ∈ C, ‖x - p‖ ≤ ‖x - y‖ then h.choose else x :=
  rfl

section MetricProjProps

variable [NormedSpace ℝ E] [CompleteSpace E] {r c : ℝ} (hE : IsRUniformConvexWith E r c)
  {C : Set E} (hC : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)

include hE hC hclosed hconv

/-- The metric projection `metricProj C x` belongs to `C`. -/
theorem metricProj_mem (x : E) : metricProj C x ∈ C := by
  classical
  have h := existsUnique_metricProj hE hC hclosed hconv x
  rw [metricProj_def, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.1.1

/-- `metricProj C x` minimizes `‖x - y‖` over all `y ∈ C`. -/
theorem norm_sub_metricProj_le (x : E) {y : E} (hy : y ∈ C) :
    ‖x - metricProj C x‖ ≤ ‖x - y‖ := by
  classical
  have h := existsUnique_metricProj hE hC hclosed hconv x
  rw [metricProj_def, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.1.2 y hy

/-- Characterization of `metricProj C x = p` via membership in `C` and distance minimization. -/
theorem metricProj_eq_iff {x p : E} :
    metricProj C x = p ↔ p ∈ C ∧ ∀ y ∈ C, ‖x - p‖ ≤ ‖x - y‖ := by
  classical
  have h := existsUnique_metricProj hE hC hclosed hconv x
  rw [metricProj_def, dite_eq_left_of_eq_true (eq_true h)]
  exact ⟨fun hp ↦ hp ▸ h.choose_spec.1, fun hp ↦ (h.choose_spec.2 p hp).symm⟩

/-- `metricProj C` fixes every point of `C`. -/
theorem metricProj_eq_self {x : E} (hx : x ∈ C) : metricProj C x = x :=
  (metricProj_eq_iff hE hC hclosed hconv).mpr ⟨hx, fun y _ ↦ by simp⟩

/-- **First quantitative $r$-uniformly convex projection inequality**:
`‖x - metricProj C x‖ ^ r + c / 2 * ‖metricProj C x - y‖ ^ r ≤ ‖x - y‖ ^ r` for all `y ∈ C`. -/
theorem norm_sub_metricProj_rpow_add_le (x : E) {y : E} (hy : y ∈ C) :
    ‖x - metricProj C x‖ ^ r + c / 2 * ‖metricProj C x - y‖ ^ r ≤ ‖x - y‖ ^ r := by
  let p := metricProj C x
  have hp_mem : p ∈ C := metricProj_mem hE hC hclosed hconv x
  have hr₀ : 0 < r := by linarith [hE.1]
  have hlim_sub : Tendsto (fun w : ℝ ↦ ‖x - p‖ ^ r + c / 2 * (1 - w) * ‖p - y‖ ^ r)
      (𝓝[>] 0) (𝓝 (‖x - p‖ ^ r + c / 2 * ‖p - y‖ ^ r)) := by
    have hcont : Continuous (fun w : ℝ ↦ ‖x - p‖ ^ r + c / 2 * (1 - w) * ‖p - y‖ ^ r) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim_sub tendsto_const_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with w hw
  have hcomb_mem : (1 - w) • p + w • y ∈ C :=
    hconv hp_mem hy (sub_nonneg.mpr hw.2.le) hw.1.le (by ring)
  have hmin_pow : ‖x - p‖ ^ r ≤ ‖x - ((1 - w) • p + w • y)‖ ^ r :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_sub_metricProj_le hE hC hclosed hconv x hcomb_mem)
      hr₀.le
  have hsplit : x - ((1 - w) • p + w • y) = (1 - w) • (x - p) + w • (x - y) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_add_cancel, one_smul]
  have huc := hE.2.2 w ⟨hw.1.le, hw.2.le⟩ (x - p) (x - y)
  rw [← hsplit] at huc
  rw [show (x - p) - (x - y) = -(p - y) by abel, norm_neg] at huc
  have hle_w : w * (‖x - p‖ ^ r + c / 2 * (1 - w) * ‖p - y‖ ^ r) ≤ w * ‖x - y‖ ^ r := by
    linarith [hmin_pow.trans huc]
  exact le_of_mul_le_mul_left hle_w hw.1

/-- **Second quantitative $r$-uniformly convex projection inequality**:
`‖metricProj C x - metricProj C y‖ ^ r ≤ c⁻¹ * (‖x - metricProj C y‖ ^ r +`
`‖y - metricProj C x‖ ^ r - ‖x - metricProj C x‖ ^ r - ‖y - metricProj C y‖ ^ r)`. -/
theorem norm_metricProj_sub_metricProj_rpow_le (x y : E) :
    ‖metricProj C x - metricProj C y‖ ^ r ≤
      c⁻¹ * (‖x - metricProj C y‖ ^ r + ‖y - metricProj C x‖ ^ r -
        ‖x - metricProj C x‖ ^ r - ‖y - metricProj C y‖ ^ r) := by
  have hx := norm_sub_metricProj_rpow_add_le hE hC hclosed hconv x
    (metricProj_mem hE hC hclosed hconv y)
  have hy := norm_sub_metricProj_rpow_add_le hE hC hclosed hconv y
    (metricProj_mem hE hC hclosed hconv x)
  rw [norm_sub_rev (metricProj C y) (metricProj C x)] at hy
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    c * ‖metricProj C x - metricProj C y‖ ^ r ≤
      ‖x - metricProj C y‖ ^ r + ‖y - metricProj C x‖ ^ r -
        ‖x - metricProj C x‖ ^ r - ‖y - metricProj C y‖ ^ r)
    (inv_nonneg.mpr hE.2.1.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hE.2.1.ne', one_mul] at hmul

end MetricProjProps

end MetricProjection

/-! ### Fréchet differentiability of the norm and uniform smoothness -/

section FrechetDiffNorm

/-- Compatibility alias for `NormedSpace.IsFrechetSmoothNorm`: a real seminormed space `E` has
a **Fréchet differentiable norm** (away from `0`) if `z ↦ ‖z‖` is Fréchet differentiable over `ℝ`
at every nonzero `x : E`. -/
abbrev HasFrechetDiffNorm (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    Prop :=
  IsFrechetSmoothNorm E

/-- Defining equivalence for `NormedSpace.HasFrechetDiffNorm`. -/
theorem hasFrechetDiffNorm_iff (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    HasFrechetDiffNorm E ↔ ∀ ⦃x : E⦄, x ≠ 0 → DifferentiableAt ℝ (fun z : E ↦ ‖z‖) x :=
  ⟨fun h _ hx ↦ h.differentiableAt_norm _ hx, fun h ↦ ⟨fun _ hx ↦ h hx⟩⟩

/-- The norm functional is Fréchet differentiable at every nonzero vector. -/
theorem HasFrechetDiffNorm.differentiableAt_norm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [HasFrechetDiffNorm E] ⦃x : E⦄ (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun z : E ↦ ‖z‖) x :=
  IsFrechetSmoothNorm.differentiableAt_norm x hx

/-- Every real seminormed space with a Fréchet differentiable norm away from `0` has a smooth
norm (`NormedSpace.IsSmoothNorm`). -/
theorem HasFrechetDiffNorm.toIsSmoothNorm (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [HasFrechetDiffNorm E] : IsSmoothNorm E :=
  IsFrechetSmoothNorm.toIsSmoothNorm

section UniformlySmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsUniformlySmooth E]

/-- **Quantitative modulus-of-smoothness error bound** for the norm at `x ≠ 0`:
`0 ≤ ‖x + h‖ - ‖x‖ - (‖x‖⁻¹ • dualityMap ℝ x) h ≤ 2 * ‖x‖ * modulusOfSmoothness E (‖h‖ / ‖x‖)`. -/
theorem IsUniformlySmooth.norm_add_sub_le {x : E} (hx : x ≠ 0) (h : E) :
    0 ≤ ‖x + h‖ - ‖x‖ - (‖x‖⁻¹ • dualityMap ℝ x) h ∧
      ‖x + h‖ - ‖x‖ - (‖x‖⁻¹ • dualityMap ℝ x) h ≤
        2 * ‖x‖ * modulusOfSmoothness E (‖h‖ / ‖x‖) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let g : StrongDual ℝ E := ‖x‖⁻¹ • dualityMap ℝ x
  have hgn : ‖g‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), norm_dualityMap,
      inv_mul_cancel₀ hxn.ne']
  have hgx : g x = ‖x‖ := by
    simp only [g, smul_apply, smul_eq_mul, dualityMap_apply_self, sq]
    exact inv_mul_cancel_left₀ hxn.ne' ‖x‖
  have hpos : ‖x‖ + g h ≤ ‖x + h‖ := by
    calc ‖x‖ + g h = g (x + h) := by rw [map_add, hgx]
      _ ≤ ‖g (x + h)‖ := le_abs_self _
      _ ≤ ‖g‖ * ‖x + h‖ := g.le_opNorm _
      _ = ‖x + h‖ := by rw [hgn, one_mul]
  have hneg : ‖x‖ - g h ≤ ‖x - h‖ := by
    calc ‖x‖ - g h = g (x - h) := by rw [map_sub, hgx]
      _ ≤ ‖g (x - h)‖ := le_abs_self _
      _ ≤ ‖g‖ * ‖x - h‖ := g.le_opNorm _
      _ = ‖x - h‖ := by rw [hgn, one_mul]
  refine ⟨by linarith, ?_⟩
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · have hhn : 0 < ‖h‖ := norm_pos_iff.mpr hh
    let u : E := ‖x‖⁻¹ • x
    let v : E := ‖h‖⁻¹ • h
    let τ : ℝ := ‖h‖ / ‖x‖
    have hu : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
    have hv : ‖v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhn.le), inv_mul_cancel₀ hhn.ne']
    have hrho := le_modulusOfSmoothness E (τ := τ) hu hv
    have hx_add : x + h = ‖x‖ • (u + τ • v) := by
      dsimp [u, v, τ]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hxn.ne', one_smul, smul_smul, smul_smul,
        show ‖x‖ * (‖h‖ / ‖x‖) * ‖h‖⁻¹ = 1 by field_simp [hxn.ne', hhn.ne'], one_smul]
    have hx_sub : x - h = ‖x‖ • (u - τ • v) := by
      dsimp [u, v, τ]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hxn.ne', one_smul, smul_smul, smul_smul,
        show ‖x‖ * (‖h‖ / ‖x‖) * ‖h‖⁻¹ = 1 by field_simp [hxn.ne', hhn.ne'], one_smul]
    have hsum_norm : ‖x + h‖ + ‖x - h‖ = ‖x‖ * (‖u + τ • v‖ + ‖u - τ • v‖) := by
      rw [hx_add, hx_sub, norm_smul, norm_smul, Real.norm_of_nonneg hxn.le]; ring
    have hmod_bound : ‖x + h‖ + ‖x - h‖ - 2 * ‖x‖ ≤ 2 * ‖x‖ * modulusOfSmoothness E τ := by
      rw [hsum_norm]
      linarith [mul_le_mul_of_nonneg_left hrho hxn.le]
    linarith

/-- Explicit Fréchet derivative of the norm at `x ≠ 0` in a uniformly smooth real normed space:
`HasFDerivAt (fun z : E ↦ ‖z‖) (‖x‖⁻¹ • dualityMap ℝ x) x`. -/
theorem IsUniformlySmooth.hasFDerivAt_norm {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun z : E ↦ ‖z‖) (‖x‖⁻¹ • dualityMap ℝ x) x := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨τ₀, hτ₀, hmod⟩ := (isUniformlySmooth_iff E).1 inferInstance (c / 2) (half_pos hc)
  filter_upwards [Metric.ball_mem_nhds (0 : E) (mul_pos hτ₀ hxn)] with h hh
  have hh_lt : ‖h‖ < τ₀ * ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  obtain ⟨h0, hup⟩ := IsUniformlySmooth.norm_add_sub_le hx h
  rw [Real.norm_of_nonneg h0]
  rcases eq_or_lt_of_le (norm_nonneg h) with hh0 | hh_pos
  · obtain rfl : h = 0 := norm_eq_zero.mp hh0.symm
    simp
  · have hmod_le := hmod (‖h‖ / ‖x‖) (div_pos hh_pos hxn) ((div_lt_iff₀ hxn).mpr hh_lt)
    calc ‖x + h‖ - ‖x‖ - (‖x‖⁻¹ • dualityMap ℝ x) h
        ≤ 2 * ‖x‖ * modulusOfSmoothness E (‖h‖ / ‖x‖) := hup
      _ ≤ 2 * ‖x‖ * (c / 2 * (‖h‖ / ‖x‖)) := by gcongr
      _ = c * ‖h‖ := by field_simp [hxn.ne']

/-- Every uniformly smooth real normed space has a Fréchet differentiable norm away from `0`. -/
theorem IsUniformlySmooth.toHasFrechetDiffNorm : HasFrechetDiffNorm E :=
  IsUniformlySmooth.toIsFrechetSmoothNorm

end UniformlySmooth

end FrechetDiffNorm

end NormedSpace
