module

public import PaperLib.Probability.BrownianMotion.BridgeRegularity

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Orthogonal Sub-Bridge Decomposition of the Standard Brownian Bridge

This module constructs the orthogonal sub-bridge decomposition of a path `γ : C(unitInterval, ℝ)`
on any nondegenerate closed subinterval `[c, d] ⊆ [0, 1]`, proves stochastic independence of the
interior and exterior components under `stdBrownianBridgeMeasure`, and establishes Brownian bridge
scaling of the rescaled interior component:

1. **Interior and exterior bridge projections
   (`ProbabilityTheory.subBridge`, `ProbabilityTheory.outsideBridge`)**:
   clamping to `[c, d]` and subtracting the affine secant chord between `(c, γ c)` and `(d, γ d)`
   produces `subBridge c d γ`, vanishing outside `(c, d)`, while `outsideBridge c d γ` agrees with
   `γ` outside `(c, d)` and linearly interpolates across `[c, d]`, with
   `subBridge_add_outsideBridge`.
2. **Orthogonal independence (`ProbabilityTheory.indepFun_subBridge_outsideBridge`)**:
   zero cross-covariance and joint Gaussianity yield path-space independence of `subBridge c d`
   and `outsideBridge c d` under `stdBrownianBridgeMeasure`.
3. **Brownian bridge scaling
   (`ProbabilityTheory.rescaleMap`, `ProbabilityTheory.rescaleSubBridge`,
   `ProbabilityTheory.indepFun_rescaleSubBridge_outsideBridge`,
   `ProbabilityTheory.hasLaw_rescale_subBridge`)**:
   mapping `[c, d]` affinely onto `[0, 1]` and scaling by `(d - c)^(-1/2)` gives a standard
   Brownian bridge independent of `outsideBridge c d`.

## Main declarations

* `ProbabilityTheory.subBridge`, `ProbabilityTheory.subBridge_apply_of_lt`,
  `ProbabilityTheory.subBridge_apply_of_mem_Icc`, `ProbabilityTheory.subBridge_apply_of_le`,
  `ProbabilityTheory.subBridge_apply_of_ge`, `ProbabilityTheory.continuous_subBridge`.
* `ProbabilityTheory.outsideBridge`, `ProbabilityTheory.outsideBridge_def`,
  `ProbabilityTheory.subBridge_add_outsideBridge`,
  `ProbabilityTheory.outsideBridge_apply_of_not_mem_Ioo`,
  `ProbabilityTheory.outsideBridge_apply_of_mem_Icc`, `ProbabilityTheory.continuous_outsideBridge`.
* `ProbabilityTheory.indepFun_subBridge_outsideBridge`.
* `ProbabilityTheory.rescaleMap`, `ProbabilityTheory.continuous_rescaleMap`,
  `ProbabilityTheory.rescaleSubBridge`, `ProbabilityTheory.rescaleSubBridge_def`,
  `ProbabilityTheory.rescaleSubBridge_apply`, `ProbabilityTheory.continuous_rescaleSubBridge`,
  `ProbabilityTheory.indepFun_rescaleSubBridge_outsideBridge`,
  `ProbabilityTheory.hasLaw_rescale_subBridge`.

## References

* Valentin Féray, Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
  permutations*, arXiv:2306.04278 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

section SubBridge

private lemma memLp_eval_bridge (u : unitInterval) :
    MemLp (fun γ : C(unitInterval, ℝ) ↦ γ u) 2 stdBrownianBridgeMeasure :=
  (isGaussianProcess_eval_stdBrownianBridgeMeasure.hasGaussianLaw_eval u).memLp_two

private lemma clampI_mem_Icc {c d : unitInterval} (hcd : c ≤ d) (t : unitInterval) :
    max c (min t d) ∈ Set.Icc c d :=
  ⟨le_max_left _ _, max_le hcd (min_le_right _ _)⟩

private lemma clampI_eq_self {c d t : unitInterval} (ht : t ∈ Set.Icc c d) :
    max c (min t d) = t := by
  rw [min_eq_left ht.2, max_eq_right ht.1]

private lemma clampI_of_le {c d t : unitInterval} (hcd : c ≤ d) (ht : t ≤ c) :
    max c (min t d) = c := by
  rw [min_eq_left (ht.trans hcd), max_eq_left ht]

private lemma clampI_of_ge {c d t : unitInterval} (hcd : c ≤ d) (ht : d ≤ t) :
    max c (min t d) = d := by
  rw [min_eq_right ht, max_eq_right hcd]

private lemma continuous_clampI (c d : unitInterval) :
    Continuous (fun t : unitInterval ↦ max c (min t d)) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- **Sub-bridge interior component** of `γ : C(unitInterval, ℝ)` on `[c, d]`: clamps `t` to
`[c, d]` and subtracts the affine secant interpolant between `(c, γ c)` and `(d, γ d)` (defaulting
to `0` when `d ≤ c`). -/
def subBridge (c d : unitInterval) (γ : C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t :=
    if c < d then
      let u := max c (min t d)
      γ u - ((d : ℝ) - (u : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ c -
        ((u : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ d
    else 0
  continuous_toFun := by
    by_cases h : c < d
    · simp only [h, ↓reduceIte]
      have hu : Continuous (fun t : unitInterval ↦ (max c (min t d) : ℝ)) :=
        continuous_subtypeVal.comp (continuous_clampI c d)
      exact ((γ.continuous.comp (continuous_clampI c d)).sub
        (((continuous_const.sub hu).div_const _).mul continuous_const)).sub
        (((hu.sub continuous_const).div_const _).mul continuous_const)
    · simp only [h, ↓reduceIte]; exact continuous_const

/-- Definitional evaluation of `subBridge` for `c < d`. -/
theorem subBridge_apply_of_lt {c d : unitInterval} (hcd : c < d)
    (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    subBridge c d γ t =
      let u := max c (min t d)
      γ u - ((d : ℝ) - (u : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ c -
        ((u : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ d := by
  change (if c < d then _ else 0) = _
  simp only [hcd, ↓reduceIte]

/-- Evaluation of `subBridge` inside `Set.Icc c d` when `c < d`. -/
theorem subBridge_apply_of_mem_Icc {c d t : unitInterval} (hcd : c < d) (ht : t ∈ Set.Icc c d)
    (γ : C(unitInterval, ℝ)) :
    subBridge c d γ t =
      γ t - ((d : ℝ) - (t : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ c -
        ((t : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ d := by
  rw [subBridge_apply_of_lt hcd]
  dsimp only
  rw [clampI_eq_self ht]

/-- `subBridge c d γ` vanishes for all `t ≤ c`. -/
@[simp, grind =]
theorem subBridge_apply_of_le {c d t : unitInterval} (ht : t ≤ c) (γ : C(unitInterval, ℝ)) :
    subBridge c d γ t = 0 := by
  by_cases hcd : c < d
  · rw [subBridge_apply_of_lt hcd]
    dsimp only
    rw [clampI_of_le hcd.le ht]
    have hne : ((d : ℝ) - (c : ℝ)) ≠ 0 := (sub_pos.mpr (Subtype.coe_lt_coe.mpr hcd)).ne'
    rw [div_self hne, sub_self, zero_div, zero_mul, one_mul, sub_self, sub_zero]
  · change (if c < d then _ else 0) = 0
    simp only [hcd, ↓reduceIte]

/-- `subBridge c d γ` vanishes for all `d ≤ t`. -/
@[simp, grind =]
theorem subBridge_apply_of_ge {c d t : unitInterval} (ht : d ≤ t) (γ : C(unitInterval, ℝ)) :
    subBridge c d γ t = 0 := by
  by_cases hcd : c < d
  · rw [subBridge_apply_of_lt hcd]
    dsimp only
    rw [clampI_of_ge hcd.le ht]
    have hne : ((d : ℝ) - (c : ℝ)) ≠ 0 := (sub_pos.mpr (Subtype.coe_lt_coe.mpr hcd)).ne'
    rw [sub_self, zero_div, div_self hne, zero_mul, sub_zero, one_mul, sub_self]
  · change (if c < d then _ else 0) = 0
    simp only [hcd, ↓reduceIte]

/-- `subBridge c d : C(unitInterval, ℝ) → C(unitInterval, ℝ)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_subBridge (c d : unitInterval) : Continuous (subBridge c d) := by
  refine ContinuousMap.continuous_of_continuous_uncurry (subBridge c d) ?_
  by_cases hcd : c < d
  · have h_eq : Function.uncurry (fun γ t ↦ subBridge c d γ t) =
        fun p : C(unitInterval, ℝ) × unitInterval ↦
          let u := max c (min p.2 d)
          p.1 u - ((d : ℝ) - (u : ℝ)) / ((d : ℝ) - (c : ℝ)) * p.1 c -
            ((u : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) * p.1 d := by
      ext p; exact subBridge_apply_of_lt hcd p.1 p.2
    rw [h_eq]
    have hu : Continuous (fun p : C(unitInterval, ℝ) × unitInterval ↦
        (max c (min p.2 d) : ℝ)) :=
      continuous_subtypeVal.comp ((continuous_clampI c d).comp continuous_snd)
    have hev_u : Continuous (fun p : C(unitInterval, ℝ) × unitInterval ↦
        p.1 (max c (min p.2 d))) :=
      continuous_eval.comp (continuous_fst.prodMk ((continuous_clampI c d).comp continuous_snd))
    have hev_c : Continuous (fun p : C(unitInterval, ℝ) × unitInterval ↦ p.1 c) :=
      (continuous_eval_const c).comp continuous_fst
    have hev_d : Continuous (fun p : C(unitInterval, ℝ) × unitInterval ↦ p.1 d) :=
      (continuous_eval_const d).comp continuous_fst
    exact (hev_u.sub (((continuous_const.sub hu).div_const _).mul hev_c)).sub
      (((hu.sub continuous_const).div_const _).mul hev_d)
  · have h_eq : Function.uncurry (fun γ t ↦ subBridge c d γ t) =
        fun _ : C(unitInterval, ℝ) × unitInterval ↦ (0 : ℝ) := by
      ext p; change (if c < d then _ else 0) = 0; simp [hcd]
    rw [h_eq]; exact continuous_const

/-- **Exterior bridge component** `γ - subBridge c d γ`, agreeing with `γ` outside `(c, d)` and
interpolating linearly between `(c, γ c)` and `(d, γ d)` on `[c, d]`. -/
def outsideBridge (c d : unitInterval) (γ : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  γ - subBridge c d γ

/-- Definitional unfolding of `outsideBridge`. -/
theorem outsideBridge_def (c d : unitInterval) (γ : C(unitInterval, ℝ)) :
    outsideBridge c d γ = γ - subBridge c d γ := rfl

/-- Exact pathwise decomposition `subBridge c d γ + outsideBridge c d γ = γ`. -/
theorem subBridge_add_outsideBridge (c d : unitInterval) (γ : C(unitInterval, ℝ)) :
    subBridge c d γ + outsideBridge c d γ = γ := by
  ext t; simp [outsideBridge_def]

/-- Outside `(c, d)` (`t ≤ c` or `d ≤ t`), `outsideBridge c d γ t = γ t`. -/
theorem outsideBridge_apply_of_not_mem_Ioo {c d t : unitInterval} (ht : t ≤ c ∨ d ≤ t)
    (γ : C(unitInterval, ℝ)) : outsideBridge c d γ t = γ t := by
  rcases ht with h | h <;> simp [outsideBridge_def, h]

/-- Inside `Set.Icc c d` when `c < d`, `outsideBridge c d γ t` equals the linear interpolant
between `(c, γ c)` and `(d, γ d)`. -/
theorem outsideBridge_apply_of_mem_Icc {c d t : unitInterval} (hcd : c < d)
    (ht : t ∈ Set.Icc c d) (γ : C(unitInterval, ℝ)) :
    outsideBridge c d γ t =
      ((d : ℝ) - (t : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ c +
        ((t : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ d := by
  simp only [outsideBridge_def, sub_apply, subBridge_apply_of_mem_Icc hcd ht]
  ring

/-- `outsideBridge c d : C(unitInterval, ℝ) → C(unitInterval, ℝ)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_outsideBridge (c d : unitInterval) : Continuous (outsideBridge c d) :=
  continuous_id.sub (continuous_subBridge c d)

private lemma memLp_subBridge_eval {c d : unitInterval} (hcd : c < d) (t : unitInterval) :
    MemLp (fun γ : C(unitInterval, ℝ) ↦ subBridge c d γ t) 2 stdBrownianBridgeMeasure := by
  let u := max c (min t d)
  have heq : (fun γ : C(unitInterval, ℝ) ↦ subBridge c d γ t) =
      fun γ ↦ γ u - ((d : ℝ) - (u : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ c -
        ((u : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ d :=
    funext fun γ ↦ subBridge_apply_of_lt hcd γ t
  rw [heq]
  exact ((memLp_eval_bridge u).sub ((memLp_eval_bridge c).const_mul _)).sub
    ((memLp_eval_bridge d).const_mul _)

private lemma memLp_outsideBridge_eval (c d t : unitInterval) :
    MemLp (fun γ : C(unitInterval, ℝ) ↦ outsideBridge c d γ t) 2 stdBrownianBridgeMeasure := by
  by_cases hcd : c < d
  · have heq : (fun γ : C(unitInterval, ℝ) ↦ outsideBridge c d γ t) =
        fun γ ↦ γ t - subBridge c d γ t := rfl
    rw [heq]
    exact (memLp_eval_bridge t).sub (memLp_subBridge_eval hcd t)
  · have heq : (fun γ : C(unitInterval, ℝ) ↦ outsideBridge c d γ t) = fun γ ↦ γ t := by
      ext γ; change γ t - (if c < d then _ else 0) = γ t; simp [hcd]
    rw [heq]; exact memLp_eval_bridge t

private lemma cov_linear_sub3_left {u c d s : unitInterval} (α β : ℝ) :
    cov[fun γ : C(unitInterval, ℝ) ↦ γ u - α * γ c - β * γ d,
        fun γ : C(unitInterval, ℝ) ↦ γ s; stdBrownianBridgeMeasure] =
      cov[fun γ : C(unitInterval, ℝ) ↦ γ u, fun γ ↦ γ s; stdBrownianBridgeMeasure] -
        α * cov[fun γ : C(unitInterval, ℝ) ↦ γ c, fun γ ↦ γ s; stdBrownianBridgeMeasure] -
        β * cov[fun γ : C(unitInterval, ℝ) ↦ γ d, fun γ ↦ γ s; stdBrownianBridgeMeasure] := by
  let f₀ : C(unitInterval, ℝ) → ℝ := fun γ ↦ γ u
  let f₁ : C(unitInterval, ℝ) → ℝ := fun γ ↦ α * γ c
  let f₂ : C(unitInterval, ℝ) → ℝ := fun γ ↦ β * γ d
  have hf₀ : MemLp f₀ 2 stdBrownianBridgeMeasure := memLp_eval_bridge u
  have hf₁ : MemLp f₁ 2 stdBrownianBridgeMeasure := (memLp_eval_bridge c).const_mul α
  have hf₂ : MemLp f₂ 2 stdBrownianBridgeMeasure := (memLp_eval_bridge d).const_mul β
  change cov[(f₀ - f₁) - f₂, fun γ ↦ γ s; stdBrownianBridgeMeasure] = _
  rw [covariance_sub_left (hf₀.sub hf₁) hf₂ (memLp_eval_bridge s),
    covariance_sub_left hf₀ hf₁ (memLp_eval_bridge s)]
  dsimp only [f₀, f₁, f₂]
  rw [covariance_const_mul_left, covariance_const_mul_left]

private lemma cov_subBridge_eval_of_not_mem_Ioo {c d : unitInterval} (hcd : c < d)
    (t s : unitInterval) (hs : s ≤ c ∨ d ≤ s) :
    cov[fun γ : C(unitInterval, ℝ) ↦ subBridge c d γ t,
        fun γ : C(unitInterval, ℝ) ↦ γ s; stdBrownianBridgeMeasure] = 0 := by
  let u := max c (min t d)
  have hu : u ∈ Set.Icc c d := clampI_mem_Icc hcd.le t
  have hΔ : ((d : ℝ) - (c : ℝ)) ≠ 0 := (sub_pos.mpr (Subtype.coe_lt_coe.mpr hcd)).ne'
  have heq : (fun γ : C(unitInterval, ℝ) ↦ subBridge c d γ t) =
      fun γ ↦ γ u - ((d : ℝ) - (u : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ c -
        ((u : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ d :=
    funext fun γ ↦ subBridge_apply_of_lt hcd γ t
  rw [heq, cov_linear_sub3_left, covariance_eval_stdBrownianBridgeMeasure,
    covariance_eval_stdBrownianBridgeMeasure, covariance_eval_stdBrownianBridgeMeasure]
  rcases hs with hsc | hds
  · have hsu : (s : ℝ) ≤ (u : ℝ) := hsc.trans hu.1
    have hsc' : (s : ℝ) ≤ (c : ℝ) := hsc
    have hsd : (s : ℝ) ≤ (d : ℝ) := hsc'.trans (Subtype.coe_le_coe.mpr hcd.le)
    rw [min_eq_right hsu, min_eq_right hsc', min_eq_right hsd]
    field_simp [hΔ]; ring
  · have hud : (u : ℝ) ≤ (d : ℝ) := hu.2
    have hus : (u : ℝ) ≤ (s : ℝ) := hud.trans hds
    have hcs : (c : ℝ) ≤ (s : ℝ) := (Subtype.coe_le_coe.mpr hcd.le).trans hds
    have hds' : (d : ℝ) ≤ (s : ℝ) := hds
    rw [min_eq_left hus, min_eq_left hcs, min_eq_left hds']
    field_simp [hΔ]; ring

private lemma cov_subBridge_outsideBridge {c d : unitInterval} (hcd : c < d)
    (t s : unitInterval) :
    cov[fun γ : C(unitInterval, ℝ) ↦ subBridge c d γ t,
        fun γ : C(unitInterval, ℝ) ↦ outsideBridge c d γ s; stdBrownianBridgeMeasure] = 0 := by
  by_cases hs : s ≤ c ∨ d ≤ s
  · have heq : (fun γ : C(unitInterval, ℝ) ↦ outsideBridge c d γ s) = fun γ ↦ γ s :=
      funext (outsideBridge_apply_of_not_mem_Ioo hs)
    rw [heq]; exact cov_subBridge_eval_of_not_mem_Ioo hcd t s hs
  · rw [not_or, not_le, not_le] at hs
    have hs_mem : s ∈ Set.Icc c d := ⟨hs.1.le, hs.2.le⟩
    let g₁ : C(unitInterval, ℝ) → ℝ := fun γ ↦ ((d : ℝ) - (s : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ c
    let g₂ : C(unitInterval, ℝ) → ℝ := fun γ ↦ ((s : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ d
    have hg₁ : MemLp g₁ 2 stdBrownianBridgeMeasure := (memLp_eval_bridge c).const_mul _
    have hg₂ : MemLp g₂ 2 stdBrownianBridgeMeasure := (memLp_eval_bridge d).const_mul _
    have heq : (fun γ : C(unitInterval, ℝ) ↦ outsideBridge c d γ s) = g₁ + g₂ :=
      funext (outsideBridge_apply_of_mem_Icc hcd hs_mem)
    rw [heq, covariance_add_right (memLp_subBridge_eval hcd t) hg₁ hg₂]
    dsimp only [g₁, g₂]
    rw [covariance_const_mul_right, covariance_const_mul_right,
      cov_subBridge_eval_of_not_mem_Ioo hcd t c (Or.inl le_rfl),
      cov_subBridge_eval_of_not_mem_Ioo hcd t d (Or.inr le_rfl), mul_zero, mul_zero, add_zero]

private lemma cov_subBridge_self {c d : unitInterval} (hcd : c < d) {t₁ t₂ : unitInterval}
    (ht₁ : t₁ ∈ Set.Icc c d) (ht₂ : t₂ ∈ Set.Icc c d) :
    cov[fun γ : C(unitInterval, ℝ) ↦ subBridge c d γ t₁,
        fun γ : C(unitInterval, ℝ) ↦ subBridge c d γ t₂; stdBrownianBridgeMeasure] =
      (min (t₁ : ℝ) (t₂ : ℝ) - (c : ℝ)) * ((d : ℝ) - max (t₁ : ℝ) (t₂ : ℝ)) /
        ((d : ℝ) - (c : ℝ)) := by
  have hΔ : ((d : ℝ) - (c : ℝ)) ≠ 0 := (sub_pos.mpr (Subtype.coe_lt_coe.mpr hcd)).ne'
  have hs_split : (fun γ : C(unitInterval, ℝ) ↦ subBridge c d γ t₂) =
      fun γ ↦ γ t₂ - outsideBridge c d γ t₂ := funext fun γ ↦ by
    simp [outsideBridge_def]
  rw [hs_split, covariance_fun_sub_right (memLp_subBridge_eval hcd t₁) (memLp_eval_bridge t₂)
      (memLp_outsideBridge_eval c d t₂),
    cov_subBridge_outsideBridge hcd t₁ t₂, sub_zero]
  have heq₁ : (fun γ : C(unitInterval, ℝ) ↦ subBridge c d γ t₁) =
      fun γ ↦ γ t₁ - ((d : ℝ) - (t₁ : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ c -
        ((t₁ : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ d :=
    funext (subBridge_apply_of_mem_Icc hcd ht₁)
  rw [heq₁, cov_linear_sub3_left, covariance_eval_stdBrownianBridgeMeasure,
    covariance_eval_stdBrownianBridgeMeasure, covariance_eval_stdBrownianBridgeMeasure]
  have hct₂ : (c : ℝ) ≤ (t₂ : ℝ) := ht₂.1
  have ht₂d : (t₂ : ℝ) ≤ (d : ℝ) := ht₂.2
  rw [min_eq_left hct₂, min_eq_right ht₂d]
  rcases le_total t₁ t₂ with h12 | h21
  · have h12' : (t₁ : ℝ) ≤ (t₂ : ℝ) := h12
    rw [min_eq_left h12', max_eq_right h12']
    field_simp [hΔ]; ring
  · have h21' : (t₂ : ℝ) ≤ (t₁ : ℝ) := h21
    rw [min_eq_right h21', max_eq_left h21']
    field_simp [hΔ]; ring

/-- **Orthogonal sub-bridge independence**: for `c < d`, the interior sub-bridge `subBridge c d`
and the exterior bridge `outsideBridge c d` are independent under `stdBrownianBridgeMeasure`. -/
theorem indepFun_subBridge_outsideBridge {c d : unitInterval} (hcd : c < d) :
    IndepFun (subBridge c d) (outsideBridge c d) stdBrownianBridgeMeasure := by
  have hgp : IsGaussianProcess
      (Sum.elim (fun (t : unitInterval) (γ : C(unitInterval, ℝ)) ↦ subBridge c d γ t)
        (fun (s : unitInterval) (γ : C(unitInterval, ℝ)) ↦ outsideBridge c d γ s))
      stdBrownianBridgeMeasure := by
    classical
    apply isGaussianProcess_eval_stdBrownianBridgeMeasure.of_isGaussianProcess
    rintro (t | s)
    · let u := max c (min t d)
      exact ⟨{u, c, d},
        { toFun x := x ⟨u, by simp⟩ - ((d : ℝ) - (u : ℝ)) / ((d : ℝ) - (c : ℝ)) * x ⟨c, by simp⟩ -
            ((u : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) * x ⟨d, by simp⟩
          map_add' x y := by simp; ring
          map_smul' r x := by simp; ring },
        fun γ ↦ by simp [Sum.elim_inl, subBridge_apply_of_lt hcd, u]⟩
    · let u := max c (min s d)
      exact ⟨{s, u, c, d},
        { toFun x := x ⟨s, by simp⟩ - (x ⟨u, by simp⟩ -
            ((d : ℝ) - (u : ℝ)) / ((d : ℝ) - (c : ℝ)) * x ⟨c, by simp⟩ -
            ((u : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) * x ⟨d, by simp⟩)
          map_add' x y := by simp; ring
          map_smul' r x := by simp; ring },
        fun γ ↦ by simp [Sum.elim_inr, outsideBridge_def, subBridge_apply_of_lt hcd, u]⟩
  have hind_proc : IndepFun (fun γ t ↦ subBridge c d γ t) (fun γ s ↦ outsideBridge c d γ s)
      stdBrownianBridgeMeasure :=
    IsGaussianProcess.indepFun_of_covariance_eq_zero hgp
      (fun t ↦ ((continuous_eval_const t).comp (continuous_subBridge c d)).measurable.aemeasurable)
      (fun s ↦ ((continuous_eval_const s).comp
        (continuous_outsideBridge c d)).measurable.aemeasurable)
      (fun t s ↦ cov_subBridge_outsideBridge hcd t s)
  have hcomap_l (f : C(unitInterval, ℝ) → C(unitInterval, ℝ)) :
      MeasurableSpace.comap f inferInstance ≤
        MeasurableSpace.comap (fun γ t ↦ f γ t) inferInstance := by
    have hborel : (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
        ⨆ t : unitInterval, (inferInstance : MeasurableSpace ℝ).comap (fun g ↦ g t) :=
      ContinuousMap.borel_eq_iSup_comap_eval
    rw [hborel, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    have heq : ((fun g : C(unitInterval, ℝ) ↦ g t) ∘ f) =
        (fun x : unitInterval → ℝ ↦ x t) ∘ (fun γ s ↦ f γ s) := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le
  rw [IndepFun_iff_Indep] at hind_proc ⊢
  exact indep_of_indep_of_le_left
    (indep_of_indep_of_le_right hind_proc (hcomap_l (outsideBridge c d)))
    (hcomap_l (subBridge c d))

/-- Deterministic affine rescaling `r ↦ (d - c)^(-1/2) * η (c + (d - c) r)` from `[c, d]` to
`[0, 1]` (defaulting to `0` when `d ≤ c`). -/
def rescaleMap (c d : unitInterval) (η : C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun r :=
    if c < d then
      (Real.sqrt ((d : ℝ) - (c : ℝ)))⁻¹ *
        η (Set.projIcc 0 1 zero_le_one ((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ)))
    else 0
  continuous_toFun := by
    by_cases hcd : c < d
    · simp only [hcd, ↓reduceIte]
      have haff : Continuous (fun r : unitInterval ↦ (c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ)) :=
        continuous_const.add (continuous_const.mul continuous_subtypeVal)
      exact continuous_const.mul
        (η.continuous.comp ((continuous_projIcc (a := (0 : ℝ)) (b := 1)).comp haff))
    · simp only [hcd, ↓reduceIte]; exact continuous_const

/-- Evaluation of `rescaleMap` for `c < d`. -/
theorem rescaleMap_apply {c d : unitInterval} (hcd : c < d)
    (η : C(unitInterval, ℝ)) (r : unitInterval) :
    rescaleMap c d η r =
      (Real.sqrt ((d : ℝ) - (c : ℝ)))⁻¹ *
        η (Set.projIcc 0 1 zero_le_one ((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ))) := by
  change (if c < d then _ else 0) = _; simp only [hcd, ↓reduceIte]

/-- `rescaleMap c d : C(unitInterval, ℝ) → C(unitInterval, ℝ)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_rescaleMap (c d : unitInterval) : Continuous (rescaleMap c d) := by
  refine ContinuousMap.continuous_of_continuous_uncurry (rescaleMap c d) ?_
  by_cases hcd : c < d
  · have h_eq : Function.uncurry (fun η r ↦ rescaleMap c d η r) =
        fun p : C(unitInterval, ℝ) × unitInterval ↦
          (Real.sqrt ((d : ℝ) - (c : ℝ)))⁻¹ *
            p.1 (Set.projIcc 0 1 zero_le_one ((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (p.2 : ℝ))) := by
      ext p; exact rescaleMap_apply hcd p.1 p.2
    rw [h_eq]
    have haff : Continuous (fun p : C(unitInterval, ℝ) × unitInterval ↦
        (c : ℝ) + ((d : ℝ) - (c : ℝ)) * (p.2 : ℝ)) :=
      continuous_const.add (continuous_const.mul (continuous_subtypeVal.comp continuous_snd))
    exact continuous_const.mul (continuous_eval.comp
      (continuous_fst.prodMk
        ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp haff)))
  · have h_eq : Function.uncurry (fun η r ↦ rescaleMap c d η r) =
        fun _ : C(unitInterval, ℝ) × unitInterval ↦ (0 : ℝ) := by
      ext p; change (if c < d then _ else 0) = 0; simp [hcd]
    rw [h_eq]; exact continuous_const

/-- **Rescaled sub-bridge** `rescaleMap c d (subBridge c d γ)` mapping `[c, d]` to `[0, 1]`. -/
def rescaleSubBridge (c d : unitInterval) (γ : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  rescaleMap c d (subBridge c d γ)

/-- Definitional unfolding of `rescaleSubBridge`. -/
theorem rescaleSubBridge_def (c d : unitInterval) (γ : C(unitInterval, ℝ)) :
    rescaleSubBridge c d γ = rescaleMap c d (subBridge c d γ) := rfl

/-- Evaluation of `rescaleSubBridge c d γ` at `r : unitInterval` when `c < d`. -/
theorem rescaleSubBridge_apply {c d : unitInterval} (hcd : c < d)
    (γ : C(unitInterval, ℝ)) (r : unitInterval) :
    rescaleSubBridge c d γ r =
      (Real.sqrt ((d : ℝ) - (c : ℝ)))⁻¹ *
        subBridge c d γ
          (Set.projIcc 0 1 zero_le_one ((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ))) :=
  rescaleMap_apply hcd (subBridge c d γ) r

/-- `rescaleSubBridge c d` is continuous on `C(unitInterval, ℝ)`. -/
@[continuity, fun_prop]
theorem continuous_rescaleSubBridge (c d : unitInterval) : Continuous (rescaleSubBridge c d) :=
  (continuous_rescaleMap c d).comp (continuous_subBridge c d)

/-- Independence of `rescaleSubBridge c d` and `outsideBridge c d` under
`stdBrownianBridgeMeasure`. -/
theorem indepFun_rescaleSubBridge_outsideBridge {c d : unitInterval} (hcd : c < d) :
    IndepFun (rescaleSubBridge c d) (outsideBridge c d) stdBrownianBridgeMeasure :=
  (indepFun_subBridge_outsideBridge hcd).comp (continuous_rescaleMap c d).measurable measurable_id

private lemma affineUnit_mem_Icc {c d : unitInterval} (hcd : c < d) (r : unitInterval) :
    Set.projIcc (0 : ℝ) 1 zero_le_one ((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ)) ∈ Set.Icc c d := by
  have h0 : 0 ≤ (c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ) :=
    add_nonneg c.property.1 (mul_nonneg (sub_nonneg.mpr
        (Subtype.coe_le_coe.mpr hcd.le)) r.property.1)
  have h1 : (c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ) ≤ 1 := by
    have hle : (c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ) ≤ (d : ℝ) := by
      nlinarith [sub_nonneg.mpr (Subtype.coe_le_coe.mpr hcd.le), r.property.2]
    exact hle.trans d.property.2
  have hcoe : ((Set.projIcc (0 : ℝ) 1 zero_le_one
      ((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ)) : unitInterval) : ℝ) =
      (c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ) := by
    rw [Set.coe_projIcc, min_eq_right h1, max_eq_right h0]
  refine ⟨Subtype.coe_le_coe.mp ?_, Subtype.coe_le_coe.mp ?_⟩ <;> rw [hcoe]
  · exact le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hcd.le)) r.property.1)
  · nlinarith [sub_nonneg.mpr (Subtype.coe_le_coe.mpr hcd.le), r.property.2]

private lemma coe_affineUnit {c d : unitInterval} (hcd : c < d) (r : unitInterval) :
    ((Set.projIcc (0 : ℝ) 1 zero_le_one
      ((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ)) : unitInterval) : ℝ) =
      (c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ) := by
  have h0 : 0 ≤ (c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ) :=
    add_nonneg c.property.1 (mul_nonneg (sub_nonneg.mpr
        (Subtype.coe_le_coe.mpr hcd.le)) r.property.1)
  have h1 : (c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ) ≤ 1 := by
    nlinarith [sub_nonneg.mpr (Subtype.coe_le_coe.mpr hcd.le), r.property.2, d.property.2]
  rw [Set.coe_projIcc, min_eq_right h1, max_eq_right h0]

/-- **Sub-bridge scaling law**: for `c < d`, `rescaleSubBridge c d` has law
`stdBrownianBridgeMeasure` under `stdBrownianBridgeMeasure`. -/
theorem hasLaw_rescale_subBridge {c d : unitInterval} (hcd : c < d) :
    HasLaw (rescaleSubBridge c d) stdBrownianBridgeMeasure stdBrownianBridgeMeasure := by
  refine ⟨(continuous_rescaleSubBridge c d).measurable.aemeasurable, ?_⟩
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun J ↦ ?_
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset J)
      (continuous_rescaleSubBridge c d).measurable]
  let X : unitInterval → C(unitInterval, ℝ) → ℝ := fun r γ ↦ rescaleSubBridge c d γ r
  let Y : unitInterval → C(unitInterval, ℝ) → ℝ := fun r γ ↦ γ r
  have hX : IsGaussianProcess X stdBrownianBridgeMeasure := by
    classical
    apply isGaussianProcess_eval_stdBrownianBridgeMeasure.of_isGaussianProcess
    intro r
    let t := Set.projIcc 0 1 zero_le_one ((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ))
    let α : ℝ := (Real.sqrt ((d : ℝ) - (c : ℝ)))⁻¹
    exact ⟨{t, c, d},
      { toFun x := α * (x ⟨t, by simp⟩ - ((d : ℝ) - (t : ℝ)) / ((d : ℝ) - (c : ℝ)) *
            x ⟨c, by simp⟩ - ((t : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) * x ⟨d, by simp⟩)
        map_add' x y := by simp; ring
        map_smul' s x := by simp; ring },
      fun γ ↦ by
        simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          Finset.restrict_def, X, rescaleSubBridge_apply hcd,
          subBridge_apply_of_mem_Icc hcd (affineUnit_mem_Icc hcd r), α, t]⟩
  have hY : IsGaussianProcess Y stdBrownianBridgeMeasure :=
    isGaussianProcess_eval_stdBrownianBridgeMeasure
  have hmean : ∀ r : unitInterval,
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))[X r] =
        (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))[Y r] := fun r ↦ by
    let t := Set.projIcc 0 1 zero_le_one ((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r : ℝ))
    have ht_mem := affineUnit_mem_Icc hcd r
    let f₀ : C(unitInterval, ℝ) → ℝ := fun γ ↦ γ t
    let f₁ : C(unitInterval, ℝ) → ℝ := fun γ ↦ ((d : ℝ) - (t : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ c
    let f₂ : C(unitInterval, ℝ) → ℝ := fun γ ↦ ((t : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) * γ d
    have hint (u : unitInterval) : Integrable (fun γ : C(unitInterval, ℝ) ↦ γ u)
        stdBrownianBridgeMeasure := (hY.hasGaussianLaw_eval u).integrable
    have hf₀ : Integrable f₀ stdBrownianBridgeMeasure := hint t
    have hf₁ : Integrable f₁ stdBrownianBridgeMeasure := (hint c).const_mul _
    have hf₂ : Integrable f₂ stdBrownianBridgeMeasure := (hint d).const_mul _
    have heq : X r = fun γ ↦ (Real.sqrt ((d : ℝ) - (c : ℝ)))⁻¹ * ((f₀ - f₁) - f₂) γ :=
      funext fun γ ↦ by
        simp [X, rescaleSubBridge_apply hcd, subBridge_apply_of_mem_Icc hcd ht_mem, t, f₀, f₁, f₂]
    have hsub_int : ∫ γ, (f₀ - f₁ - f₂) γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) =
        (∫ γ, f₀ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) -
        (∫ γ, f₁ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) -
        (∫ γ, f₂ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) := by
      have h1 : ∫ γ, ((f₀ - f₁) - f₂) γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) =
          (∫ γ, (f₀ - f₁) γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) -
            (∫ γ, f₂ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) := by
        simpa only [Pi.sub_apply] using integral_sub (hf₀.sub hf₁) hf₂
      have h2 : ∫ γ, (f₀ - f₁) γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) =
          (∫ γ, f₀ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) -
            (∫ γ, f₁ γ ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) := by
        simpa only [Pi.sub_apply] using integral_sub hf₀ hf₁
      rw [h1, h2]
    rw [heq, integral_const_mul, hsub_int]
    dsimp only [f₀, f₁, f₂]
    rw [integral_const_mul, integral_const_mul, integral_eval_stdBrownianBridgeMeasure,
      integral_eval_stdBrownianBridgeMeasure, integral_eval_stdBrownianBridgeMeasure]
    simp only [mul_zero, sub_self]
    change 0 = ∫ γ : C(unitInterval, ℝ), γ r
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
    exact (integral_eval_stdBrownianBridgeMeasure r).symm
  have hcov : ∀ r₁ r₂ : unitInterval,
      cov[X r₁, X r₂; stdBrownianBridgeMeasure] = cov[Y r₁, Y r₂; stdBrownianBridgeMeasure] := by
    intro r₁ r₂
    have hΔ : 0 < (d : ℝ) - (c : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hcd)
    let t₁ := Set.projIcc 0 1 zero_le_one ((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r₁ : ℝ))
    let t₂ := Set.projIcc 0 1 zero_le_one ((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r₂ : ℝ))
    have hx₁ : X r₁ = fun γ ↦ (Real.sqrt ((d : ℝ) - (c : ℝ)))⁻¹ * subBridge c d γ t₁ :=
      funext fun γ ↦ rescaleSubBridge_apply hcd γ r₁
    have hx₂ : X r₂ = fun γ ↦ (Real.sqrt ((d : ℝ) - (c : ℝ)))⁻¹ * subBridge c d γ t₂ :=
      funext fun γ ↦ rescaleSubBridge_apply hcd γ r₂
    rw [hx₁, hx₂, covariance_const_mul_left, covariance_const_mul_right,
      cov_subBridge_self hcd (affineUnit_mem_Icc hcd r₁) (affineUnit_mem_Icc hcd r₂),
      coe_affineUnit hcd r₁, coe_affineUnit hcd r₂, covariance_eval_stdBrownianBridgeMeasure]
    have hsq : (Real.sqrt ((d : ℝ) - (c : ℝ))) ^ 2 = (d : ℝ) - (c : ℝ) := Real.sq_sqrt hΔ.le
    rcases le_total r₁ r₂ with h12 | h21
    · have h12' : (r₁ : ℝ) ≤ (r₂ : ℝ) := h12
      have haff12 : (c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r₁ : ℝ) ≤
          (c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r₂ : ℝ) := by nlinarith [hΔ.le]
      rw [min_eq_left haff12, max_eq_right haff12, min_eq_left h12']
      calc (Real.sqrt ((d : ℝ) - (c : ℝ)))⁻¹ *
            ((Real.sqrt ((d : ℝ) - (c : ℝ)))⁻¹ *
              (((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r₁ : ℝ) - (c : ℝ)) *
                ((d : ℝ) - ((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r₂ : ℝ))) /
                ((d : ℝ) - (c : ℝ))))
          = ((Real.sqrt ((d : ℝ) - (c : ℝ))) ^ 2)⁻¹ *
              ((((d : ℝ) - (c : ℝ)) * (r₁ : ℝ)) * (((d : ℝ) - (c : ℝ)) * (1 - (r₂ : ℝ))) /
                ((d : ℝ) - (c : ℝ))) := by ring
        _ = (r₁ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ) := by rw [hsq]; field_simp [hΔ.ne']
    · have h21' : (r₂ : ℝ) ≤ (r₁ : ℝ) := h21
      have haff21 : (c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r₂ : ℝ) ≤
          (c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r₁ : ℝ) := by nlinarith [hΔ.le]
      rw [min_eq_right haff21, max_eq_left haff21, min_eq_right h21']
      calc (Real.sqrt ((d : ℝ) - (c : ℝ)))⁻¹ *
            ((Real.sqrt ((d : ℝ) - (c : ℝ)))⁻¹ *
              (((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r₂ : ℝ) - (c : ℝ)) *
                ((d : ℝ) - ((c : ℝ) + ((d : ℝ) - (c : ℝ)) * (r₁ : ℝ))) /
                ((d : ℝ) - (c : ℝ))))
          = ((Real.sqrt ((d : ℝ) - (c : ℝ))) ^ 2)⁻¹ *
              ((((d : ℝ) - (c : ℝ)) * (r₂ : ℝ)) * (((d : ℝ) - (c : ℝ)) * (1 - (r₁ : ℝ))) /
                ((d : ℝ) - (c : ℝ))) := by ring
        _ = (r₂ : ℝ) - (r₁ : ℝ) * (r₂ : ℝ) := by rw [hsq]; field_simp [hΔ.ne']
  let μB : Measure C(unitInterval, ℝ) := stdBrownianBridgeMeasure
  have hX_law := hX.hasGaussianLaw J
  have hY_law := hY.hasGaussianLaw J
  have hcomp_X : (ContinuousMap.evalFinset J ∘ rescaleSubBridge c d) =
      fun γ ↦ J.restrict (X · γ) := by
    ext γ t; simp [ContinuousMap.evalFinset_apply, X]
  have hcomp_Y : ContinuousMap.evalFinset J = fun γ ↦ J.restrict (Y · γ) := by
    ext γ t; simp [ContinuousMap.evalFinset_apply, Y]
  change μB.map (ContinuousMap.evalFinset J ∘ rescaleSubBridge c d) =
    μB.map (ContinuousMap.evalFinset J)
  rw [hcomp_X, hcomp_Y]
  apply (MeasurableEquiv.toLp 2 (J → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := hX_law.isGaussian_map
  have := hY_law.isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map, integral_map, integral_map, integral_map]
    · simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_comm, ContinuousLinearEquiv.integral_comp_comm]
      congr 1; ext i
      rw [eval_integral, eval_integral]
      · exact hmean i
      · exact fun j ↦ (hY.hasGaussianLaw_eval j).integrable
      · exact fun j ↦ (hX.hasGaussianLaw_eval j).integrable
    any_goals fun_prop
    · exact .of_eval fun _ ↦ hY.aemeasurable _
    · exact .of_eval fun _ ↦ hX.aemeasurable _
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi, covarianceBilin_apply_pi]
    · congrm ∑ i, ∑ j, _ * ?_
      rw [covariance_map, covariance_map]
      · exact hcov i j
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      · exact .of_eval fun _ ↦ hY.aemeasurable _
      · exact .of_eval fun _ ↦ hX.aemeasurable _
    · exact fun i ↦ ((hY_law.isGaussian_map).hasGaussianLaw_id.eval i).memLp_two
    · exact fun i ↦ ((hX_law.isGaussian_map).hasGaussianLaw_id.eval i).memLp_two

end SubBridge

end ProbabilityTheory
