module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Armijo, Weak Wolfe, and Strong Wolfe Line-Search Conditions

One-dimensional theory of the Armijo sufficient-decrease condition and the weak and strong Wolfe
curvature conditions for scalar line-search objectives `φ : ℝ → ℝ`, featuring a sharp Mean Value
Theorem proof of strong Wolfe step-length existence on bounded brackets and unbounded rays,
regularity and normed-space directional-slice corollaries, and hypothesis-sharpness witnesses.

## Main declarations

- Core predicates & APIs: `Optimization.SatisfiesArmijo`, `Optimization.SatisfiesWeakWolfe`,
  `Optimization.SatisfiesStrongWolfe`, with `_def`, `@[simp, grind =]` `_iff`, projection lemmas,
  `HasDerivAt` rewrites (`satisfies*_iff_of_hasDerivAt`), and local congruence (`satisfies*_congr`).
- Hierarchy, descent & monotonicity: `SatisfiesStrongWolfe.satisfiesWeakWolfe`,
  `SatisfiesStrongWolfe.deriv_le_neg_mul`, `satisfiesStrongWolfe_iff_weakWolfe_and_le`,
  `SatisfiesWeakWolfe.satisfiesArmijo`, `SatisfiesArmijo.le_zero`, `SatisfiesArmijo.lt_zero`,
  `SatisfiesArmijo.mono_c₁`, `SatisfiesWeakWolfe.mono`, `SatisfiesStrongWolfe.mono`,
  `satisfiesStrongWolfe_of_hasDerivAt_zero`, `satisfiesStrongWolfe_of_isLocalMin`.
- Bounded-interval bracketing: `exists_strictArmijo_and_deriv_eq_in_Ioo`,
  `exists_satisfiesStrongWolfe_in_Ioo`, `exists_strictStrongWolfe_in_Ioo`,
  `exists_satisfiesWeakWolfe_in_Ioo`.
- Unbounded-ray existence & corollaries: `exists_armijo_bracket_of_bddBelow`,
  `exists_strictArmijo_and_deriv_eq_of_bddBelow`, `exists_satisfiesStrongWolfe_of_bddBelow`,
  `exists_strictStrongWolfe_of_bddBelow`, `exists_satisfiesStrongWolfe_of_bddBelow_nonneg`,
  `exists_satisfiesWeakWolfe_of_bddBelow`,
  `exists_satisfiesStrongWolfe_of_differentiable_of_bddBelow`,
  `exists_satisfiesStrongWolfe_of_contDiff_of_bddBelow`,
  `exists_satisfiesStrongWolfe_of_hasDerivAt_of_bddBelow`,
  `exists_satisfiesStrongWolfe_line_of_bddBelow`.
- Witnesses & sharpness counterexamples: `satisfiesStrongWolfe_sq_sub_one`,
  `not_exists_satisfiesWeakWolfe_neg_id`, `not_exists_satisfiesStrongWolfe_neg_id`,
  `not_exists_satisfiesWeakWolfe_quad_of_lt`, `not_exists_satisfiesWeakWolfe_quad_three_quarters`,
  `not_exists_satisfiesArmijo_quad_of_one_le`, `not_exists_satisfiesArmijo_sq`,
  `exists_bddBelow_not_exists_satisfiesWeakWolfe_zero`,
  `satisfiesWeakWolfe_and_not_strongWolfe_sq_sub_one`.

## References

* Anugrah Jo Joshy, John T. Hwang, *OpenSQP: A Reconfigurable Open-Source SQP Algorithm in
  Python for Nonlinear Optimization*, arXiv:2512.05392 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Optimization

section Definitions

/-! ### Core definitions, unfolding, and `HasDerivAt` / congruence APIs -/

/-- The Armijo sufficient-decrease condition for `φ : ℝ → ℝ` with parameter `c₁` at step length
`α`: `α > 0` and `φ(α) ≤ φ(0) + c₁ * α * φ'(0)`. -/
def SatisfiesArmijo (φ : ℝ → ℝ) (c₁ α : ℝ) : Prop :=
  0 < α ∧ φ α ≤ φ 0 + c₁ * α * deriv φ 0

/-- Definitional unfolding of `SatisfiesArmijo`. -/
theorem satisfiesArmijo_def (φ : ℝ → ℝ) (c₁ α : ℝ) :
    SatisfiesArmijo φ c₁ α = (0 < α ∧ φ α ≤ φ 0 + c₁ * α * deriv φ 0) := rfl

@[simp, grind =]
theorem satisfiesArmijo_iff (φ : ℝ → ℝ) (c₁ α : ℝ) :
    SatisfiesArmijo φ c₁ α ↔ 0 < α ∧ φ α ≤ φ 0 + c₁ * α * deriv φ 0 := Iff.rfl

/-- The weak Wolfe line-search conditions for `φ : ℝ → ℝ` with parameters `(c₁, c₂)` at step length
`α`: Armijo sufficient decrease together with `c₂ * φ'(0) ≤ φ'(α)`. -/
def SatisfiesWeakWolfe (φ : ℝ → ℝ) (c₁ c₂ α : ℝ) : Prop :=
  SatisfiesArmijo φ c₁ α ∧ c₂ * deriv φ 0 ≤ deriv φ α

/-- Definitional unfolding of `SatisfiesWeakWolfe`. -/
theorem satisfiesWeakWolfe_def (φ : ℝ → ℝ) (c₁ c₂ α : ℝ) :
    SatisfiesWeakWolfe φ c₁ c₂ α = (SatisfiesArmijo φ c₁ α ∧ c₂ * deriv φ 0 ≤ deriv φ α) := rfl

@[simp, grind =]
theorem satisfiesWeakWolfe_iff (φ : ℝ → ℝ) (c₁ c₂ α : ℝ) :
    SatisfiesWeakWolfe φ c₁ c₂ α ↔
      0 < α ∧ φ α ≤ φ 0 + c₁ * α * deriv φ 0 ∧ c₂ * deriv φ 0 ≤ deriv φ α := by
  rw [satisfiesWeakWolfe_def, satisfiesArmijo_def, and_assoc]

/-- The strong Wolfe line-search conditions for `φ : ℝ → ℝ` with parameters `(c₁, c₂)` at step
length `α`: Armijo sufficient decrease together with `|φ'(α)| ≤ c₂ * |φ'(0)|`. -/
def SatisfiesStrongWolfe (φ : ℝ → ℝ) (c₁ c₂ α : ℝ) : Prop :=
  SatisfiesArmijo φ c₁ α ∧ |deriv φ α| ≤ c₂ * |deriv φ 0|

/-- Definitional unfolding of `SatisfiesStrongWolfe`. -/
theorem satisfiesStrongWolfe_def (φ : ℝ → ℝ) (c₁ c₂ α : ℝ) :
    SatisfiesStrongWolfe φ c₁ c₂ α = (SatisfiesArmijo φ c₁ α ∧ |deriv φ α| ≤ c₂ * |deriv φ 0|) :=
  rfl

@[simp, grind =]
theorem satisfiesStrongWolfe_iff (φ : ℝ → ℝ) (c₁ c₂ α : ℝ) :
    SatisfiesStrongWolfe φ c₁ c₂ α ↔
      0 < α ∧ φ α ≤ φ 0 + c₁ * α * deriv φ 0 ∧ |deriv φ α| ≤ c₂ * |deriv φ 0| := by
  rw [satisfiesStrongWolfe_def, satisfiesArmijo_def, and_assoc]

variable {φ ψ : ℝ → ℝ} {c₁ c₂ α d₀ dα : ℝ}

theorem SatisfiesArmijo.pos (h : SatisfiesArmijo φ c₁ α) : 0 < α := h.1

theorem SatisfiesArmijo.le (h : SatisfiesArmijo φ c₁ α) : φ α ≤ φ 0 + c₁ * α * deriv φ 0 := h.2

/-- Weak Wolfe implies the Armijo sufficient-decrease condition. -/
theorem SatisfiesWeakWolfe.satisfiesArmijo (h : SatisfiesWeakWolfe φ c₁ c₂ α) :
    SatisfiesArmijo φ c₁ α := h.1

theorem SatisfiesWeakWolfe.pos (h : SatisfiesWeakWolfe φ c₁ c₂ α) : 0 < α := h.1.1

theorem SatisfiesWeakWolfe.armijo_le (h : SatisfiesWeakWolfe φ c₁ c₂ α) :
    φ α ≤ φ 0 + c₁ * α * deriv φ 0 := h.1.2

theorem SatisfiesWeakWolfe.curvature_le (h : SatisfiesWeakWolfe φ c₁ c₂ α) :
    c₂ * deriv φ 0 ≤ deriv φ α := h.2

/-- Strong Wolfe implies the Armijo sufficient-decrease condition. -/
theorem SatisfiesStrongWolfe.satisfiesArmijo (h : SatisfiesStrongWolfe φ c₁ c₂ α) :
    SatisfiesArmijo φ c₁ α := h.1

theorem SatisfiesStrongWolfe.pos (h : SatisfiesStrongWolfe φ c₁ c₂ α) : 0 < α := h.1.1

theorem SatisfiesStrongWolfe.armijo_le (h : SatisfiesStrongWolfe φ c₁ c₂ α) :
    φ α ≤ φ 0 + c₁ * α * deriv φ 0 := h.1.2

theorem SatisfiesStrongWolfe.abs_deriv_le (h : SatisfiesStrongWolfe φ c₁ c₂ α) :
    |deriv φ α| ≤ c₂ * |deriv φ 0| := h.2

theorem satisfiesArmijo_iff_of_hasDerivAt (h0 : HasDerivAt φ d₀ 0) :
    SatisfiesArmijo φ c₁ α ↔ 0 < α ∧ φ α ≤ φ 0 + c₁ * α * d₀ := by
  rw [satisfiesArmijo_iff, h0.deriv]

theorem satisfiesWeakWolfe_iff_of_hasDerivAt (h0 : HasDerivAt φ d₀ 0) (hα : HasDerivAt φ dα α) :
    SatisfiesWeakWolfe φ c₁ c₂ α ↔ 0 < α ∧ φ α ≤ φ 0 + c₁ * α * d₀ ∧ c₂ * d₀ ≤ dα := by
  rw [satisfiesWeakWolfe_iff, h0.deriv, hα.deriv]

theorem satisfiesStrongWolfe_iff_of_hasDerivAt (h0 : HasDerivAt φ d₀ 0) (hα : HasDerivAt φ dα α) :
    SatisfiesStrongWolfe φ c₁ c₂ α ↔ 0 < α ∧ φ α ≤ φ 0 + c₁ * α * d₀ ∧ |dα| ≤ c₂ * |d₀| := by
  rw [satisfiesStrongWolfe_iff, h0.deriv, hα.deriv]

theorem satisfiesArmijo_congr (h0 : φ =ᶠ[𝓝 0] ψ) (hα : φ α = ψ α) :
    SatisfiesArmijo φ c₁ α ↔ SatisfiesArmijo ψ c₁ α := by
  rw [satisfiesArmijo_iff, satisfiesArmijo_iff, h0.eq_of_nhds, h0.deriv_eq, hα]

theorem satisfiesWeakWolfe_congr (h0 : φ =ᶠ[𝓝 0] ψ) (hα : φ =ᶠ[𝓝 α] ψ) :
    SatisfiesWeakWolfe φ c₁ c₂ α ↔ SatisfiesWeakWolfe ψ c₁ c₂ α := by
  rw [satisfiesWeakWolfe_def, satisfiesWeakWolfe_def,
    satisfiesArmijo_congr h0 hα.eq_of_nhds, h0.deriv_eq, hα.deriv_eq]

theorem satisfiesStrongWolfe_congr (h0 : φ =ᶠ[𝓝 0] ψ) (hα : φ =ᶠ[𝓝 α] ψ) :
    SatisfiesStrongWolfe φ c₁ c₂ α ↔ SatisfiesStrongWolfe ψ c₁ c₂ α := by
  rw [satisfiesStrongWolfe_def, satisfiesStrongWolfe_def,
    satisfiesArmijo_congr h0 hα.eq_of_nhds, h0.deriv_eq, hα.deriv_eq]

end Definitions

section HierarchyAndMonotonicity

/-! ### Hierarchy, descent, parameter monotonicity, and stationary points -/

variable {φ : ℝ → ℝ} {c₁ c₁' c₂ c₂' α : ℝ}

/-- Strong Wolfe implies weak Wolfe whenever `deriv φ 0 ≤ 0` (no sign assumption on `c₂`). -/
theorem SatisfiesStrongWolfe.satisfiesWeakWolfe
    (h : SatisfiesStrongWolfe φ c₁ c₂ α) (hd : deriv φ 0 ≤ 0) :
    SatisfiesWeakWolfe φ c₁ c₂ α := by
  refine ⟨h.1, ?_⟩
  have hlow : -(c₂ * |deriv φ 0|) ≤ deriv φ α := (abs_le.mp h.2).1
  rw [abs_of_nonpos hd] at hlow
  linarith

/-- Upper derivative bound from strong Wolfe when `deriv φ 0 ≤ 0`. -/
theorem SatisfiesStrongWolfe.deriv_le_neg_mul
    (h : SatisfiesStrongWolfe φ c₁ c₂ α) (hd : deriv φ 0 ≤ 0) :
    deriv φ α ≤ -(c₂ * deriv φ 0) := by
  have hhi : deriv φ α ≤ c₂ * |deriv φ 0| := (abs_le.mp h.2).2
  rw [abs_of_nonpos hd] at hhi
  linarith

/-- Exact bridge between strong and weak Wolfe when `deriv φ 0 ≤ 0`. -/
theorem satisfiesStrongWolfe_iff_weakWolfe_and_le (hd : deriv φ 0 ≤ 0) :
    SatisfiesStrongWolfe φ c₁ c₂ α ↔
      SatisfiesWeakWolfe φ c₁ c₂ α ∧ deriv φ α ≤ -(c₂ * deriv φ 0) := by
  refine ⟨fun h ↦ ⟨h.satisfiesWeakWolfe hd, h.deriv_le_neg_mul hd⟩, fun ⟨hw, hhi⟩ ↦ ?_⟩
  refine ⟨hw.1, abs_le.mpr ?_⟩
  rw [abs_of_nonpos hd]
  exact ⟨by linarith [hw.2], by linarith⟩

/-- Armijo decrease implies `φ α ≤ φ 0` whenever `0 ≤ c₁` and `deriv φ 0 ≤ 0`. -/
theorem SatisfiesArmijo.le_zero
    (h : SatisfiesArmijo φ c₁ α) (hc₁ : 0 ≤ c₁) (hd : deriv φ 0 ≤ 0) : φ α ≤ φ 0 := by
  have hprod : c₁ * α * deriv φ 0 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₁ h.1.le) hd
  linarith [h.2]

/-- Armijo decrease implies strict decrease `φ α < φ 0` whenever `0 < c₁` and `deriv φ 0 < 0`. -/
theorem SatisfiesArmijo.lt_zero
    (h : SatisfiesArmijo φ c₁ α) (hc₁ : 0 < c₁) (hd : deriv φ 0 < 0) : φ α < φ 0 := by
  have hprod : c₁ * α * deriv φ 0 < 0 := mul_neg_of_pos_of_neg (mul_pos hc₁ h.1) hd
  linarith [h.2]

/-- Decreasing the Armijo parameter `c₁` relaxes the Armijo condition when `deriv φ 0 ≤ 0`. -/
theorem SatisfiesArmijo.mono_c₁
    (h : SatisfiesArmijo φ c₁ α) (hd : deriv φ 0 ≤ 0) (hc₁ : c₁' ≤ c₁) :
    SatisfiesArmijo φ c₁' α := by
  have hstep := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right hc₁ h.1.le) hd
  exact ⟨h.1, by linarith [h.2]⟩

theorem SatisfiesWeakWolfe.mono_c₁
    (h : SatisfiesWeakWolfe φ c₁ c₂ α) (hd : deriv φ 0 ≤ 0) (hc₁ : c₁' ≤ c₁) :
    SatisfiesWeakWolfe φ c₁' c₂ α := ⟨h.1.mono_c₁ hd hc₁, h.2⟩

theorem SatisfiesWeakWolfe.mono_c₂
    (h : SatisfiesWeakWolfe φ c₁ c₂ α) (hd : deriv φ 0 ≤ 0) (hc₂ : c₂ ≤ c₂') :
    SatisfiesWeakWolfe φ c₁ c₂' α := ⟨h.1, le_trans (mul_le_mul_of_nonpos_right hc₂ hd) h.2⟩

/-- Joint parameter monotonicity for weak Wolfe when `deriv φ 0 ≤ 0`. -/
theorem SatisfiesWeakWolfe.mono
    (h : SatisfiesWeakWolfe φ c₁ c₂ α) (hd : deriv φ 0 ≤ 0) (hc₁ : c₁' ≤ c₁) (hc₂ : c₂ ≤ c₂') :
    SatisfiesWeakWolfe φ c₁' c₂' α := (h.mono_c₁ hd hc₁).mono_c₂ hd hc₂

theorem SatisfiesStrongWolfe.mono_c₁
    (h : SatisfiesStrongWolfe φ c₁ c₂ α) (hd : deriv φ 0 ≤ 0) (hc₁ : c₁' ≤ c₁) :
    SatisfiesStrongWolfe φ c₁' c₂ α := ⟨h.1.mono_c₁ hd hc₁, h.2⟩

theorem SatisfiesStrongWolfe.mono_c₂
    (h : SatisfiesStrongWolfe φ c₁ c₂ α) (hc₂ : c₂ ≤ c₂') :
    SatisfiesStrongWolfe φ c₁ c₂' α :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hc₂ (abs_nonneg _))⟩

/-- Joint parameter monotonicity for strong Wolfe when `deriv φ 0 ≤ 0`. -/
theorem SatisfiesStrongWolfe.mono
    (h : SatisfiesStrongWolfe φ c₁ c₂ α) (hd : deriv φ 0 ≤ 0) (hc₁ : c₁' ≤ c₁) (hc₂ : c₂ ≤ c₂') :
    SatisfiesStrongWolfe φ c₁' c₂' α := (h.mono_c₁ hd hc₁).mono_c₂ hc₂

/-- Any stationary point `α > 0` (`HasDerivAt φ 0 α`) satisfying the Armijo inequality also
satisfies strong Wolfe for every `c₂ ≥ 0`. -/
theorem satisfiesStrongWolfe_of_hasDerivAt_zero
    (hα : 0 < α) (harm : φ α ≤ φ 0 + c₁ * α * deriv φ 0)
    (hderiv : HasDerivAt φ 0 α) (hc₂ : 0 ≤ c₂) :
    SatisfiesStrongWolfe φ c₁ c₂ α := by
  refine ⟨⟨hα, harm⟩, ?_⟩
  rw [hderiv.deriv, abs_zero]
  exact mul_nonneg hc₂ (abs_nonneg _)

/-- Any differentiable local minimizer `α > 0` satisfying the Armijo inequality also satisfies
strong Wolfe for every `c₂ ≥ 0`. -/
theorem satisfiesStrongWolfe_of_isLocalMin
    (hα : 0 < α) (harm : φ α ≤ φ 0 + c₁ * α * deriv φ 0)
    (hmin : IsLocalMin φ α) (hdiff : DifferentiableAt ℝ φ α) (hc₂ : 0 ≤ c₂) :
    SatisfiesStrongWolfe φ c₁ c₂ α :=
  satisfiesStrongWolfe_of_hasDerivAt_zero hα harm
    (hmin.hasDerivAt_eq_zero hdiff.hasDerivAt ▸ hdiff.hasDerivAt) hc₂

end HierarchyAndMonotonicity

section BracketingExistence

/-! ### Bounded-interval bracketing and sharp MVT existence -/

variable {φ : ℝ → ℝ} {b c₁ c₂ : ℝ}

private lemma exists_strictArmijo_Ioo
    (hdiff0 : DifferentiableAt ℝ φ 0) (hd0 : deriv φ 0 < 0) (hc₁ : c₁ < 1) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ, φ t < φ 0 + c₁ * t * deriv φ 0 := by
  let g : ℝ → ℝ := fun t ↦ φ t - (φ 0 + c₁ * t * deriv φ 0)
  have hℓ : HasDerivAt (fun t ↦ φ 0 + c₁ * t * deriv φ 0) (c₁ * deriv φ 0) 0 := by
    have hmul : HasDerivAt (fun t ↦ (c₁ * deriv φ 0) * t) (c₁ * deriv φ 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c₁ * deriv φ 0)
    exact (funext fun t ↦ by ring : (fun t ↦ φ 0 + c₁ * t * deriv φ 0) =
      fun t ↦ φ 0 + (c₁ * deriv φ 0) * t) ▸ hmul.const_add (φ 0)
  have hg : HasDerivAt g ((1 - c₁) * deriv φ 0) 0 :=
    (by ring : deriv φ 0 - c₁ * deriv φ 0 = (1 - c₁) * deriv φ 0) ▸ hdiff0.hasDerivAt.fun_sub hℓ
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * g t < 0 := by
    have h0 : g 0 = 0 := by simp [g]
    simpa [h0, zero_add, smul_eq_mul] using
      hg.tendsto_slope_zero_right.eventually
        (gt_mem_nhds (mul_neg_of_pos_of_neg (sub_pos.mpr hc₁) hd0))
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hev
  rcases hev with ⟨δ, hδ, hsub⟩
  refine ⟨δ, hδ, fun t ht ↦ sub_neg.mp ?_⟩
  have hmul : t⁻¹ * g t < 0 := hsub ht
  rcases mul_neg_iff.mp hmul with ⟨_, hgt_neg⟩ | ⟨ht_neg, _⟩
  · exact hgt_neg
  · linarith [inv_pos.mpr ht.1]

/-- **Sharp bounded-interval bracketing theorem**: if `φ` is continuous on `[0, b]`, differentiable
at `0` and on `(0, b)`, `deriv φ 0 < 0`, `c₁ < 1`, and `φ 0 + c₁ * b * deriv φ 0 ≤ φ b`, then
there exists `α ∈ (0, b)` satisfying strict Armijo decrease `φ α < φ 0 + c₁ * α * deriv φ 0` and
exact slope equality `deriv φ α = c₁ * deriv φ 0`. -/
theorem exists_strictArmijo_and_deriv_eq_in_Ioo
    (hb : 0 < b) (hcont : ContinuousOn φ (Set.Icc 0 b))
    (hdiff0 : DifferentiableAt ℝ φ 0) (hdiff : ∀ t ∈ Set.Ioo 0 b, DifferentiableAt ℝ φ t)
    (hd0 : deriv φ 0 < 0) (hc₁ : c₁ < 1) (hbr : φ 0 + c₁ * b * deriv φ 0 ≤ φ b) :
    ∃ α ∈ Set.Ioo 0 b, φ α < φ 0 + c₁ * α * deriv φ 0 ∧ deriv φ α = c₁ * deriv φ 0 := by
  let g : ℝ → ℝ := fun t ↦ φ t - (φ 0 + c₁ * t * deriv φ 0)
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_strictArmijo_Ioo hdiff0 hd0 hc₁
  have hgb : 0 ≤ g b := sub_nonneg.mpr hbr
  have hδ_le_b : δ ≤ b := by
    by_contra hlt; push Not at hlt
    have := hδ b ⟨hb, hlt⟩; dsimp [g] at hgb; linarith
  let S : Set ℝ := Set.Icc δ b ∩ g ⁻¹' Set.Ici 0
  have hS_ne : S.Nonempty := ⟨b, ⟨hδ_le_b, le_rfl⟩, hgb⟩
  have hS_bdd : BddBelow S := ⟨δ, fun t ht ↦ ht.1.1⟩
  have hg_cont : ContinuousOn g (Set.Icc 0 b) :=
    hcont.sub <| continuousOn_const.add
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
  have hS_closed : IsClosed S :=
    (hg_cont.mono (Set.Icc_subset_Icc_left hδ_pos.le)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let αstar : ℝ := sInf S
  have hα_mem : αstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hα_pos : 0 < αstar := hδ_pos.trans_le hα_mem.1.1
  have hα_le_b : αstar ≤ b := hα_mem.1.2
  have hstrict_left : ∀ t ∈ Set.Ioo 0 αstar, g t < 0 := by
    intro t ht
    by_cases htδ : t < δ
    · exact sub_neg.mpr (hδ t ⟨ht.1, htδ⟩)
    · push Not at htδ; by_contra hge; push Not at hge
      exact ht.2.not_ge (csInf_le hS_bdd ⟨⟨htδ, ht.2.le.trans hα_le_b⟩, hge⟩)
  have hg_α_nonpos : g αstar ≤ 0 := by
    have htend : Tendsto g (𝓝[Set.Ioo 0 αstar] αstar) (𝓝 (g αstar)) :=
      (hg_cont αstar ⟨hα_pos.le, hα_le_b⟩).mono_left <|
        nhdsWithin_mono αstar fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hα_le_b⟩
    have hne : (𝓝[Set.Ioo 0 αstar] αstar).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hα_pos.ne]
      exact ⟨hα_pos.le, le_rfl⟩
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ (hstrict_left t ht).le)
  have hφ_α : φ αstar = φ 0 + c₁ * αstar * deriv φ 0 := by
    have hg0 : g αstar = 0 := le_antisymm hg_α_nonpos hα_mem.2
    dsimp [g] at hg0; linarith
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_deriv_eq_slope φ hα_pos
    (hcont.mono (Set.Icc_subset_Icc_right hα_le_b))
    (fun t ht ↦ (hdiff t ⟨ht.1, ht.2.trans_le hα_le_b⟩).differentiableWithinAt)
  refine ⟨ξ, ⟨hξ_mem.1, hξ_mem.2.trans_le hα_le_b⟩, sub_neg.mp (hstrict_left ξ hξ_mem), ?_⟩
  rw [hξ_deriv, hφ_α, sub_zero]
  field_simp [hα_pos.ne']; ring

/-- **Bounded-interval strong Wolfe existence theorem**: for `0 ≤ c₁ < 1` and `c₁ ≤ c₂`, any
crossing bracket `[0, b]` contains an interior strong Wolfe step `α ∈ (0, b)`. -/
theorem exists_satisfiesStrongWolfe_in_Ioo
    (hb : 0 < b) (hcont : ContinuousOn φ (Set.Icc 0 b))
    (hdiff0 : DifferentiableAt ℝ φ 0) (hdiff : ∀ t ∈ Set.Ioo 0 b, DifferentiableAt ℝ φ t)
    (hd0 : deriv φ 0 < 0) (hc₁_nonneg : 0 ≤ c₁) (hc₁ : c₁ < 1) (hc₁₂ : c₁ ≤ c₂)
    (hbr : φ 0 + c₁ * b * deriv φ 0 ≤ φ b) :
    ∃ α ∈ Set.Ioo 0 b, SatisfiesStrongWolfe φ c₁ c₂ α := by
  obtain ⟨α, hα_mem, harm, hderiv⟩ :=
    exists_strictArmijo_and_deriv_eq_in_Ioo hb hcont hdiff0 hdiff hd0 hc₁ hbr
  refine ⟨α, hα_mem, ⟨hα_mem.1, harm.le⟩, ?_⟩
  rw [hderiv, abs_mul, abs_of_nonneg hc₁_nonneg]
  exact mul_le_mul_of_nonneg_right hc₁₂ (abs_nonneg _)

/-- **Strict bounded-interval strong Wolfe existence theorem**: when `0 ≤ c₁ < c₂` and `c₁ < 1`,
both Armijo and strong curvature inequalities hold strictly at some `α ∈ (0, b)`. -/
theorem exists_strictStrongWolfe_in_Ioo
    (hb : 0 < b) (hcont : ContinuousOn φ (Set.Icc 0 b))
    (hdiff0 : DifferentiableAt ℝ φ 0) (hdiff : ∀ t ∈ Set.Ioo 0 b, DifferentiableAt ℝ φ t)
    (hd0 : deriv φ 0 < 0) (hc₁_nonneg : 0 ≤ c₁) (hc₁ : c₁ < 1) (hc₁₂ : c₁ < c₂)
    (hbr : φ 0 + c₁ * b * deriv φ 0 ≤ φ b) :
    ∃ α ∈ Set.Ioo 0 b, φ α < φ 0 + c₁ * α * deriv φ 0 ∧ |deriv φ α| < c₂ * |deriv φ 0| := by
  obtain ⟨α, hα_mem, harm, hderiv⟩ :=
    exists_strictArmijo_and_deriv_eq_in_Ioo hb hcont hdiff0 hdiff hd0 hc₁ hbr
  refine ⟨α, hα_mem, harm, ?_⟩
  rw [hderiv, abs_mul, abs_of_nonneg hc₁_nonneg]
  exact mul_lt_mul_of_pos_right hc₁₂ (abs_pos.mpr hd0.ne)

/-- **Bounded-interval weak Wolfe existence theorem**: holds for any `c₁ < 1` and `c₁ ≤ c₂`
(even without requiring `0 ≤ c₁`). -/
theorem exists_satisfiesWeakWolfe_in_Ioo
    (hb : 0 < b) (hcont : ContinuousOn φ (Set.Icc 0 b))
    (hdiff0 : DifferentiableAt ℝ φ 0) (hdiff : ∀ t ∈ Set.Ioo 0 b, DifferentiableAt ℝ φ t)
    (hd0 : deriv φ 0 < 0) (hc₁ : c₁ < 1) (hc₁₂ : c₁ ≤ c₂)
    (hbr : φ 0 + c₁ * b * deriv φ 0 ≤ φ b) :
    ∃ α ∈ Set.Ioo 0 b, SatisfiesWeakWolfe φ c₁ c₂ α := by
  obtain ⟨α, hα_mem, harm, hderiv⟩ :=
    exists_strictArmijo_and_deriv_eq_in_Ioo hb hcont hdiff0 hdiff hd0 hc₁ hbr
  exact ⟨α, hα_mem, ⟨hα_mem.1, harm.le⟩, hderiv ▸ mul_le_mul_of_nonpos_right hc₁₂ hd0.le⟩

end BracketingExistence

section UnboundedRayExistence

/-! ### Unbounded-ray existence theorems and convenience corollaries -/

variable {φ φ' : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- If `φ` is bounded below on `[0, ∞)`, `deriv φ 0 < 0`, and `0 < c₁`, then the Armijo line
eventually crosses below `φ`. -/
theorem exists_armijo_bracket_of_bddBelow
    (hbdd : BddBelow (φ '' Set.Ici 0)) (hd0 : deriv φ 0 < 0) (hc₁ : 0 < c₁) :
    ∃ b > 0, φ 0 + c₁ * b * deriv φ 0 ≤ φ b := by
  rcases hbdd with ⟨M, hM⟩
  have hdenom : 0 < c₁ * (-deriv φ 0) := mul_pos hc₁ (neg_pos.mpr hd0)
  let b : ℝ := (φ 0 - M) / (c₁ * (-deriv φ 0)) + 1
  have hb_pos : 0 < b := by
    have hq : 0 ≤ (φ 0 - M) / (c₁ * (-deriv φ 0)) :=
      div_nonneg (sub_nonneg.mpr (hM ⟨0, le_rfl, rfl⟩)) hdenom.le
    dsimp [b]; linarith
  have hMb : M ≤ φ b := hM ⟨b, hb_pos.le, rfl⟩
  have hcalc : φ 0 + c₁ * b * deriv φ 0 = M - c₁ * (-deriv φ 0) := by
    dsimp [b]; field_simp [hc₁.ne', hd0.ne]; ring
  exact ⟨b, hb_pos, by linarith⟩

/-- **Sharp unbounded-ray existence theorem**: if `φ` is continuous on `[0, ∞)`, differentiable at
`0` and on `(0, ∞)`, bounded below on `[0, ∞)`, `deriv φ 0 < 0`, and `0 < c₁ < 1`, then there
exists `α > 0` satisfying strict Armijo decrease and `deriv φ α = c₁ * deriv φ 0`. -/
theorem exists_strictArmijo_and_deriv_eq_of_bddBelow
    (hcont : ContinuousOn φ (Set.Ici 0)) (hdiff0 : DifferentiableAt ℝ φ 0)
    (hdiff : ∀ t ∈ Set.Ioi 0, DifferentiableAt ℝ φ t)
    (hbdd : BddBelow (φ '' Set.Ici 0)) (hd0 : deriv φ 0 < 0) (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) :
    ∃ α > 0, φ α < φ 0 + c₁ * α * deriv φ 0 ∧ deriv φ α = c₁ * deriv φ 0 := by
  obtain ⟨b, hb, hbr⟩ := exists_armijo_bracket_of_bddBelow hbdd hd0 hc₁
  obtain ⟨α, hα_mem, harm, hderiv⟩ := exists_strictArmijo_and_deriv_eq_in_Ioo
    hb (hcont.mono Set.Icc_subset_Ici_self) hdiff0 (fun t ht ↦ hdiff t ht.1) hd0 hc₁_lt hbr
  exact ⟨α, hα_mem.1, harm, hderiv⟩

/-- **Unbounded-ray strong Wolfe existence theorem**: for `0 < c₁ < 1` and `c₁ ≤ c₂`. -/
theorem exists_satisfiesStrongWolfe_of_bddBelow
    (hcont : ContinuousOn φ (Set.Ici 0)) (hdiff0 : DifferentiableAt ℝ φ 0)
    (hdiff : ∀ t ∈ Set.Ioi 0, DifferentiableAt ℝ φ t)
    (hbdd : BddBelow (φ '' Set.Ici 0)) (hd0 : deriv φ 0 < 0)
    (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) :
    ∃ α > 0, SatisfiesStrongWolfe φ c₁ c₂ α := by
  obtain ⟨b, hb, hbr⟩ := exists_armijo_bracket_of_bddBelow hbdd hd0 hc₁
  obtain ⟨α, hα_mem, hsw⟩ := exists_satisfiesStrongWolfe_in_Ioo
    hb (hcont.mono Set.Icc_subset_Ici_self) hdiff0
    (fun t ht ↦ hdiff t ht.1) hd0 hc₁.le hc₁_lt hc₁₂ hbr
  exact ⟨α, hα_mem.1, hsw⟩

/-- **Strict unbounded-ray strong Wolfe existence theorem**: when `0 < c₁ < 1` and `c₁ < c₂`, both
Armijo and strong curvature inequalities hold strictly at some `α > 0`. -/
theorem exists_strictStrongWolfe_of_bddBelow
    (hcont : ContinuousOn φ (Set.Ici 0)) (hdiff0 : DifferentiableAt ℝ φ 0)
    (hdiff : ∀ t ∈ Set.Ioi 0, DifferentiableAt ℝ φ t)
    (hbdd : BddBelow (φ '' Set.Ici 0)) (hd0 : deriv φ 0 < 0)
    (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ < c₂) :
    ∃ α > 0, φ α < φ 0 + c₁ * α * deriv φ 0 ∧ |deriv φ α| < c₂ * |deriv φ 0| := by
  obtain ⟨b, hb, hbr⟩ := exists_armijo_bracket_of_bddBelow hbdd hd0 hc₁
  obtain ⟨α, hα_mem, harm, hcurv⟩ := exists_strictStrongWolfe_in_Ioo
    hb (hcont.mono Set.Icc_subset_Ici_self) hdiff0
    (fun t ht ↦ hdiff t ht.1) hd0 hc₁.le hc₁_lt hc₁₂ hbr
  exact ⟨α, hα_mem.1, harm, hcurv⟩

/-- Strong Wolfe existence on `[0, ∞)` allowing `c₁ = 0` whenever `0 < c₂` (`0 ≤ c₁ < 1`,
`c₁ < c₂`). -/
theorem exists_satisfiesStrongWolfe_of_bddBelow_nonneg
    (hcont : ContinuousOn φ (Set.Ici 0)) (hdiff0 : DifferentiableAt ℝ φ 0)
    (hdiff : ∀ t ∈ Set.Ioi 0, DifferentiableAt ℝ φ t)
    (hbdd : BddBelow (φ '' Set.Ici 0)) (hd0 : deriv φ 0 < 0)
    (hc₁_nonneg : 0 ≤ c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ < c₂) :
    ∃ α > 0, SatisfiesStrongWolfe φ c₁ c₂ α := by
  rcases hc₁_nonneg.eq_or_lt with rfl | hc₁_pos
  · let c' : ℝ := min (1 / 2) (c₂ / 2)
    have hc'_pos : 0 < c' := lt_min (by norm_num) (half_pos hc₁₂)
    have hc'_lt1 : c' < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hc'_le : c' ≤ c₂ := (min_le_right _ _).trans (by linarith)
    obtain ⟨α, hα, hsw⟩ := exists_satisfiesStrongWolfe_of_bddBelow
      hcont hdiff0 hdiff hbdd hd0 hc'_pos hc'_lt1 hc'_le
    exact ⟨α, hα, hsw.mono_c₁ hd0.le hc'_pos.le⟩
  · exact exists_satisfiesStrongWolfe_of_bddBelow
      hcont hdiff0 hdiff hbdd hd0 hc₁_pos hc₁_lt hc₁₂.le

/-- **Unbounded-ray weak Wolfe existence theorem**: corollary of strong Wolfe existence. -/
theorem exists_satisfiesWeakWolfe_of_bddBelow
    (hcont : ContinuousOn φ (Set.Ici 0)) (hdiff0 : DifferentiableAt ℝ φ 0)
    (hdiff : ∀ t ∈ Set.Ioi 0, DifferentiableAt ℝ φ t)
    (hbdd : BddBelow (φ '' Set.Ici 0)) (hd0 : deriv φ 0 < 0)
    (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) :
    ∃ α > 0, SatisfiesWeakWolfe φ c₁ c₂ α := by
  obtain ⟨α, hα, hsw⟩ :=
    exists_satisfiesStrongWolfe_of_bddBelow hcont hdiff0 hdiff hbdd hd0 hc₁ hc₁_lt hc₁₂
  exact ⟨α, hα, hsw.satisfiesWeakWolfe hd0.le⟩

/-- Convenience strong Wolfe existence corollary for globally differentiable functions. -/
theorem exists_satisfiesStrongWolfe_of_differentiable_of_bddBelow
    (hdiff : Differentiable ℝ φ) (hbdd : BddBelow (φ '' Set.Ici 0)) (hd0 : deriv φ 0 < 0)
    (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) :
    ∃ α > 0, SatisfiesStrongWolfe φ c₁ c₂ α :=
  exists_satisfiesStrongWolfe_of_bddBelow
    hdiff.continuous.continuousOn (hdiff 0) (fun t _ ↦ hdiff t) hbdd hd0 hc₁ hc₁_lt hc₁₂

/-- Convenience strong Wolfe existence corollary for `C¹` functions (`ContDiff ℝ 1 φ`). -/
theorem exists_satisfiesStrongWolfe_of_contDiff_of_bddBelow
    (hφ : ContDiff ℝ 1 φ) (hbdd : BddBelow (φ '' Set.Ici 0)) (hd0 : deriv φ 0 < 0)
    (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) :
    ∃ α > 0, SatisfiesStrongWolfe φ c₁ c₂ α :=
  exists_satisfiesStrongWolfe_of_differentiable_of_bddBelow
    (hφ.differentiable one_ne_zero) hbdd hd0 hc₁ hc₁_lt hc₁₂

/-- Convenience strong Wolfe existence corollary using an explicit derivative witness `φ'` on
`[0, ∞)` (continuity on `[0, ∞)` follows automatically from `HasDerivAt`). -/
theorem exists_satisfiesStrongWolfe_of_hasDerivAt_of_bddBelow
    (hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt φ (φ' t) t)
    (hbdd : BddBelow (φ '' Set.Ici 0)) (hd0 : φ' 0 < 0)
    (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) :
    ∃ α > 0, SatisfiesStrongWolfe φ c₁ c₂ α :=
  exists_satisfiesStrongWolfe_of_bddBelow
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (hd 0 le_rfl).differentiableAt (fun t ht ↦ (hd t ht.le).differentiableAt)
    hbdd (by rwa [(hd 0 le_rfl).deriv]) hc₁ hc₁_lt hc₁₂

/-- Strong Wolfe existence along a directional ray `t ↦ f (x + t • p)` for a Fréchet
differentiable objective `f : E → ℝ` on any real normed space `E`. -/
theorem exists_satisfiesStrongWolfe_line_of_bddBelow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x p : E}
    (hf : Differentiable ℝ f) (hbdd : BddBelow ((fun t : ℝ ↦ f (x + t • p)) '' Set.Ici 0))
    (hdesc : fderiv ℝ f x p < 0) (hc₁ : 0 < c₁) (hc₁_lt : c₁ < 1) (hc₁₂ : c₁ ≤ c₂) :
    ∃ α > 0, SatisfiesStrongWolfe (fun t : ℝ ↦ f (x + t • p)) c₁ c₂ α := by
  have hcomp : Differentiable ℝ (fun t : ℝ ↦ f (x + t • p)) :=
    hf.comp ((differentiable_const x).add (differentiable_id.smul_const p))
  have hd0 : HasDerivAt (fun t : ℝ ↦ f (x + t • p)) (fderiv ℝ f x p) 0 := by
    have hray : HasDerivAt (fun t : ℝ ↦ x + t • p) p 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add x
    exact (by simpa using (hf x).hasFDerivAt : HasFDerivAt f (fderiv ℝ f x)
      (x + (0 : ℝ) • p)).comp_hasDerivAt 0 hray
  exact exists_satisfiesStrongWolfe_of_differentiable_of_bddBelow
    hcomp hbdd (by rwa [hd0.deriv]) hc₁ hc₁_lt hc₁₂

end UnboundedRayExistence

section Witnesses

/-! ### Concrete positive witnesses and sharpness counterexamples -/

private lemma hasDerivAt_sq (t : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
  have h := (hasDerivAt_id' t).fun_pow 2
  have hd : ((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1 = 2 * t := by ring
  exact hd ▸ h

private lemma hasDerivAt_sq_sub_one (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2) (2 * (t - 1)) t := by
  have h := ((hasDerivAt_id' t).sub_const 1).fun_pow 2
  have hd : ((2 : ℕ) : ℝ) * (t - 1) ^ (2 - 1) * 1 = 2 * (t - 1) := by ring
  exact hd ▸ h

private lemma hasDerivAt_quad_sub_two (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u ^ 2 - 2 * u) (2 * t - 2) t :=
  (hasDerivAt_sq t).fun_sub (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))

/-- Positive witness: the exact minimizer `α = 1` of `φ(t) = (t - 1)^2` satisfies strong Wolfe for
every `c₁ ≤ 1 / 2` and `0 ≤ c₂`. -/
theorem satisfiesStrongWolfe_sq_sub_one {c₁ c₂ : ℝ} (hc₁ : c₁ ≤ 1 / 2) (hc₂ : 0 ≤ c₂) :
    SatisfiesStrongWolfe (fun t : ℝ ↦ (t - 1) ^ 2) c₁ c₂ 1 := by
  rw [satisfiesStrongWolfe_iff_of_hasDerivAt (hasDerivAt_sq_sub_one 0) (hasDerivAt_sq_sub_one 1)]
  refine ⟨by norm_num, by linarith, ?_⟩
  norm_num; linarith

/-- Negative witness (unbounded below): `φ(t) = -t` has no weak Wolfe step whenever `c₂ < 1`. -/
theorem not_exists_satisfiesWeakWolfe_neg_id {c₁ c₂ : ℝ} (hc₂ : c₂ < 1) :
    ¬ ∃ α, SatisfiesWeakWolfe (fun t : ℝ ↦ -t) c₁ c₂ α := by
  rintro ⟨α, h⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ -u) (-1) t := fun t ↦ (hasDerivAt_id t).neg
  rw [satisfiesWeakWolfe_iff_of_hasDerivAt (hd 0) (hd α)] at h
  linarith

/-- Negative witness (unbounded below): `φ(t) = -t` has no strong Wolfe step whenever `c₂ < 1`. -/
theorem not_exists_satisfiesStrongWolfe_neg_id {c₁ c₂ : ℝ} (hc₂ : c₂ < 1) :
    ¬ ∃ α, SatisfiesStrongWolfe (fun t : ℝ ↦ -t) c₁ c₂ α := by
  rintro ⟨α, h⟩
  have hd0 : deriv (fun u : ℝ ↦ -u) 0 = -1 := ((hasDerivAt_id (0 : ℝ)).neg).deriv
  exact not_exists_satisfiesWeakWolfe_neg_id hc₂
    ⟨α, h.satisfiesWeakWolfe (by rw [hd0]; norm_num)⟩

/-- Negative witness (`c₁ > c₂` sharpness): for `φ(t) = t^2 - 2 * t`, no `α` satisfies weak Wolfe
whenever `1 + c₂ < 2 * c₁`. -/
theorem not_exists_satisfiesWeakWolfe_quad_of_lt {c₁ c₂ : ℝ} (h : 1 + c₂ < 2 * c₁) :
    ¬ ∃ α, SatisfiesWeakWolfe (fun t : ℝ ↦ t ^ 2 - 2 * t) c₁ c₂ α := by
  rintro ⟨α, hw⟩
  rw [satisfiesWeakWolfe_iff_of_hasDerivAt
    (hasDerivAt_quad_sub_two 0) (hasDerivAt_quad_sub_two α)] at hw
  rcases hw with ⟨hα, harm, hcurv⟩
  have h1 : α ≤ 2 * (1 - c₁) := by nlinarith
  linarith

/-- Concrete `c₁ > c₂` sharpness witness: `φ(t) = t^2 - 2 * t` is bounded below on `[0, ∞)`, yet
admits no weak Wolfe step at `(c₁, c₂) = (3 / 4, 1 / 4)`. -/
theorem not_exists_satisfiesWeakWolfe_quad_three_quarters :
    BddBelow ((fun t : ℝ ↦ t ^ 2 - 2 * t) '' Set.Ici 0) ∧
      ¬ ∃ α, SatisfiesWeakWolfe (fun t : ℝ ↦ t ^ 2 - 2 * t) (3 / 4) (1 / 4) α := by
  refine ⟨⟨-1, ?_⟩, not_exists_satisfiesWeakWolfe_quad_of_lt (by norm_num)⟩
  rintro y ⟨t, _, rfl⟩
  nlinarith [sq_nonneg (t - 1)]

/-- Negative witness (`c₁ < 1` sharpness): for `φ(t) = t^2 - 2 * t`, no `α` satisfies Armijo
sufficient decrease whenever `1 ≤ c₁`. -/
theorem not_exists_satisfiesArmijo_quad_of_one_le {c₁ : ℝ} (hc₁ : 1 ≤ c₁) :
    ¬ ∃ α, SatisfiesArmijo (fun t : ℝ ↦ t ^ 2 - 2 * t) c₁ α := by
  rintro ⟨α, ha⟩
  rw [satisfiesArmijo_iff_of_hasDerivAt (hasDerivAt_quad_sub_two 0)] at ha
  rcases ha with ⟨hα, harm⟩
  nlinarith

/-- Negative witness (non-descent direction): `φ(t) = t^2` has `φ'(0) = 0`, so no `α` satisfies
the Armijo condition for any `c₁`. -/
theorem not_exists_satisfiesArmijo_sq (c₁ : ℝ) :
    ¬ ∃ α, SatisfiesArmijo (fun t : ℝ ↦ t ^ 2) c₁ α := by
  rintro ⟨α, ha⟩
  rw [satisfiesArmijo_iff_of_hasDerivAt (hasDerivAt_sq 0)] at ha
  rcases ha with ⟨hα, harm⟩
  nlinarith

/-- Negative witness (`c₁ = c₂ = 0` ray sharpness): `φ(t) = (t + 1)⁻¹` is bounded below by `0` on
`[0, ∞)` with `φ'(0) = -1 < 0`, yet admits no weak (hence no strong) Wolfe step at `c₂ = 0`. -/
theorem exists_bddBelow_not_exists_satisfiesWeakWolfe_zero (c₁ : ℝ) :
    BddBelow ((fun t : ℝ ↦ (t + 1)⁻¹) '' Set.Ici 0) ∧
      deriv (fun t : ℝ ↦ (t + 1)⁻¹) 0 = -1 ∧
      ¬ ∃ α, SatisfiesWeakWolfe (fun t : ℝ ↦ (t + 1)⁻¹) c₁ 0 α := by
  have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun u : ℝ ↦ (u + 1)⁻¹) (-((t + 1) ^ 2)⁻¹) t := by
    intro t ht
    have h := (hasDerivAt_inv (by linarith : t + 1 ≠ 0)).comp t ((hasDerivAt_id t).add_const 1)
    simpa [Function.comp_def] using h
  refine ⟨⟨0, fun y ⟨t, ht, hy⟩ ↦ hy ▸ inv_nonneg.mpr (by linarith [Set.mem_Ici.mp ht])⟩, ?_, ?_⟩
  · rw [(hd 0 le_rfl).deriv]; norm_num
  · rintro ⟨α, hw⟩
    rw [satisfiesWeakWolfe_iff_of_hasDerivAt (hd 0 le_rfl) (hd α hw.pos.le)] at hw
    rcases hw with ⟨_, _, hcurv⟩
    have hsq : 0 < ((α + 1) ^ 2)⁻¹ := by positivity
    linarith

/-- Strong vs weak Wolfe separation: at `α = 3 / 2`, `φ(t) = (t - 1)^2` satisfies weak Wolfe but
fails strong Wolfe whenever `c₁ ≤ 1 / 4` and `-1 / 2 ≤ c₂ < 1 / 2`. -/
theorem satisfiesWeakWolfe_and_not_strongWolfe_sq_sub_one {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≤ 1 / 4) (hc₂_lo : -1 / 2 ≤ c₂) (hc₂_hi : c₂ < 1 / 2) :
    SatisfiesWeakWolfe (fun t : ℝ ↦ (t - 1) ^ 2) c₁ c₂ (3 / 2) ∧
      ¬ SatisfiesStrongWolfe (fun t : ℝ ↦ (t - 1) ^ 2) c₁ c₂ (3 / 2) := by
  rw [satisfiesWeakWolfe_iff_of_hasDerivAt
      (hasDerivAt_sq_sub_one 0) (hasDerivAt_sq_sub_one (3 / 2)),
    satisfiesStrongWolfe_iff_of_hasDerivAt
      (hasDerivAt_sq_sub_one 0) (hasDerivAt_sq_sub_one (3 / 2))]
  refine ⟨⟨by norm_num, by linarith, by linarith⟩, ?_⟩
  rintro ⟨_, _, hcurv⟩
  norm_num at hcurv
  linarith

end Witnesses

end Optimization
