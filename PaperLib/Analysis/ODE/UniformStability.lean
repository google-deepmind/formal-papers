/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.FilippovSignum

import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Uniform Stability for Inclusion Families, Finite-Time Square-Root Decay, and Young Bounds

This module develops four reusable analytical tools for non-autonomous differential inclusions and
finite-time dissipative Lyapunov stability:

1. **Uniform stability, boundedness, attractivity, and finite-time attractivity for families of
   non-autonomous differential inclusions** (`ODE.IsUniformLyapunovStableFrom`,
   `ODE.IsUniformGlobalBoundedFrom`, `ODE.IsUniformGlobalAttractiveFrom`,
   `ODE.IsUniformGlobalAsympStableFrom`, `ODE.IsUniformGlobalFiniteTimeAttractiveFrom`,
   `ODE.IsUniformClassKLStableFrom`): definitions, complete `_def` and `_iff` APIs, structural
   implications (`ODE.IsUniformGlobalFiniteTimeAttractiveFrom.isUniformGlobalAttractiveFrom`,
   `ODE.IsUniformClassKLStableFrom.isUniformGlobalAsympStableFrom`), and uniform Lyapunov
   theorems (`ODE.isUniformLyapunovStableFrom_of_lyapunov`,
   `ODE.isUniformGlobalBoundedFrom_of_lyapunov`,
   `ODE.isUniformGlobalAsympStableFrom_of_lyapunov`,
   `ODE.isUniformGlobalFiniteTimeAttractiveFrom_of_lyapunov`).
2. **Finite-time square-root Lyapunov decay** (`ODE.antitoneOn_of_ac_deriv_nonpos_on_pos`,
   `ODE.eq_zero_of_ac_sqrt_dissipation`): nonincrease from a.e. nonpositive derivative on `{f > 0}`,
   and the exact finite-time vanishing bound `Real.sqrt (f t) ≤ max (Real.sqrt (f t₀) - c / 2 *
   (t - t₀)) 0` with `f t = 0` for `t ≥ t₀ + 2 * Real.sqrt (f t₀) / c`.
3. **$3/2$-power Young inequalities** (`ODE.rpow_three_halves_eq_mul_sqrt`,
   `ODE.three_halves_young_le`, `ODE.sq_div_sqrt_le_young`, `ODE.mul_abs_le_three_halves_young`).
4. **Nontrivial `[Nontrivial]` witnesses and sharpness counterexamples**
   (`ODE.uniformGlobalAsympStable_damped_witness`,
   `ODE.not_uniformGlobalAsympStable_undamped_witness`,
   `ODE.not_uniformGlobalAttractive_slow_rate_witness`, `ODE.sqrt_finiteTime_witness`,
   `ODE.uniformGlobalFiniteTimeAttractive_sliding_witness`, `ODE.not_finiteTime_when_zero_rate`,
   `ODE.not_uniformGlobalFiniteTimeAttractive_linear_witness`, `ODE.three_halves_young_eq_witness`).

## Main declarations

- `ODE.IsUniformLyapunovStableFrom`, `ODE.IsUniformGlobalBoundedFrom`,
  `ODE.IsUniformGlobalAttractiveFrom`, `ODE.IsUniformGlobalAsympStableFrom`,
  `ODE.IsUniformGlobalFiniteTimeAttractiveFrom`, `ODE.IsUniformClassKLStableFrom`.
- `ODE.IsUniformGlobalFiniteTimeAttractiveFrom.isUniformGlobalAttractiveFrom`,
  `ODE.IsUniformClassKLStableFrom.isUniformGlobalAsympStableFrom`,
  `ODE.isUniformLyapunovStableFrom_of_lyapunov`, `ODE.isUniformGlobalBoundedFrom_of_lyapunov`,
  `ODE.isUniformGlobalAsympStableFrom_of_lyapunov`,
  `ODE.isUniformGlobalFiniteTimeAttractiveFrom_of_lyapunov`.
- `ODE.antitoneOn_of_ac_deriv_nonpos_on_pos`, `ODE.eq_zero_of_ac_sqrt_dissipation`.
- `ODE.rpow_three_halves_eq_mul_sqrt`, `ODE.three_halves_young_le`, `ODE.sq_div_sqrt_le_young`,
  `ODE.mul_abs_le_three_halves_young`.
- `ODE.uniformGlobalAsympStable_damped_witness`,
  `ODE.not_uniformGlobalAsympStable_undamped_witness`,
  `ODE.sqrt_finiteTime_witness`, `ODE.not_finiteTime_when_zero_rate`.

## References

* Michael Ruderman, Denis Efimov, *Modified global finite-time quasi-continuous second-order
  robust feedback control*, arXiv:2512.05727 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace ODE

/-! ## 1. Uniform Stability & Attractivity for Families of Differential Inclusions -/

section UniformStabilityDefs

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform Lyapunov stability from `t₀` for a family `ℱ` of non-autonomous differential
inclusions: for every `ε > 0`, there exists `δ > 0` such that every global solution `γ` from
`t₀` of any member `ℱ i` with `‖γ t₀‖ < δ` satisfies `‖γ t‖ < ε` for all `t ≥ t₀`. -/
def IsUniformLyapunovStableFrom (ℱ : ι → ℝ → E → Set E) (t₀ : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
    IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ < δ → ∀ t ≥ t₀, ‖γ t‖ < ε

/-- Definitional unfolding of `ODE.IsUniformLyapunovStableFrom`. -/
theorem isUniformLyapunovStableFrom_def (ℱ : ι → ℝ → E → Set E) (t₀ : ℝ) :
    IsUniformLyapunovStableFrom ℱ t₀ =
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
        IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ < δ → ∀ t ≥ t₀, ‖γ t‖ < ε) := rfl

/-- Characterization of `ODE.IsUniformLyapunovStableFrom`. -/
theorem isUniformLyapunovStableFrom_iff {ℱ : ι → ℝ → E → Set E} {t₀ : ℝ} :
    IsUniformLyapunovStableFrom ℱ t₀ ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
        IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ < δ → ∀ t ≥ t₀, ‖γ t‖ < ε := Iff.rfl

/-- Uniform global boundedness from `t₀` for a family `ℱ` of non-autonomous differential
inclusions: for every `R > 0`, there exists `B > 0` such that every global solution `γ` from `t₀`
of any member `ℱ i` with `‖γ t₀‖ ≤ R` satisfies `‖γ t‖ ≤ B` for all `t ≥ t₀`. -/
def IsUniformGlobalBoundedFrom (ℱ : ι → ℝ → E → Set E) (t₀ : ℝ) : Prop :=
  ∀ R > (0 : ℝ), ∃ B > (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
    IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ ≤ R → ∀ t ≥ t₀, ‖γ t‖ ≤ B

/-- Definitional unfolding of `ODE.IsUniformGlobalBoundedFrom`. -/
theorem isUniformGlobalBoundedFrom_def (ℱ : ι → ℝ → E → Set E) (t₀ : ℝ) :
    IsUniformGlobalBoundedFrom ℱ t₀ =
      (∀ R > (0 : ℝ), ∃ B > (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
        IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ ≤ R → ∀ t ≥ t₀, ‖γ t‖ ≤ B) := rfl

/-- Characterization of `ODE.IsUniformGlobalBoundedFrom`. -/
theorem isUniformGlobalBoundedFrom_iff {ℱ : ι → ℝ → E → Set E} {t₀ : ℝ} :
    IsUniformGlobalBoundedFrom ℱ t₀ ↔
      ∀ R > (0 : ℝ), ∃ B > (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
        IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ ≤ R → ∀ t ≥ t₀, ‖γ t‖ ≤ B := Iff.rfl

/-- Uniform global attractivity from `t₀` for a family `ℱ` of non-autonomous differential
inclusions: for every `R > 0` and `ε > 0`, there exists `T ≥ 0` such that every global solution `γ`
from `t₀` of any `ℱ i` with `‖γ t₀‖ ≤ R` satisfies `‖γ t‖ < ε` for all `t ≥ t₀ + T`. -/
def IsUniformGlobalAttractiveFrom (ℱ : ι → ℝ → E → Set E) (t₀ : ℝ) : Prop :=
  ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
    IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ ≤ R → ∀ t ≥ t₀ + T, ‖γ t‖ < ε

/-- Definitional unfolding of `ODE.IsUniformGlobalAttractiveFrom`. -/
theorem isUniformGlobalAttractiveFrom_def (ℱ : ι → ℝ → E → Set E) (t₀ : ℝ) :
    IsUniformGlobalAttractiveFrom ℱ t₀ =
      (∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
        IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ ≤ R → ∀ t ≥ t₀ + T, ‖γ t‖ < ε) := rfl

/-- Characterization of `ODE.IsUniformGlobalAttractiveFrom`. -/
theorem isUniformGlobalAttractiveFrom_iff {ℱ : ι → ℝ → E → Set E} {t₀ : ℝ} :
    IsUniformGlobalAttractiveFrom ℱ t₀ ↔
      ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
        IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ ≤ R → ∀ t ≥ t₀ + T, ‖γ t‖ < ε := Iff.rfl

/-- Uniform global asymptotic stability from `t₀` for a family `ℱ` of non-autonomous differential
inclusions: uniform Lyapunov stability, uniform global boundedness, and uniform global
attractivity. -/
def IsUniformGlobalAsympStableFrom (ℱ : ι → ℝ → E → Set E) (t₀ : ℝ) : Prop :=
  IsUniformLyapunovStableFrom ℱ t₀ ∧ IsUniformGlobalBoundedFrom ℱ t₀ ∧
    IsUniformGlobalAttractiveFrom ℱ t₀

/-- Definitional unfolding of `ODE.IsUniformGlobalAsympStableFrom`. -/
theorem isUniformGlobalAsympStableFrom_def (ℱ : ι → ℝ → E → Set E) (t₀ : ℝ) :
    IsUniformGlobalAsympStableFrom ℱ t₀ =
      (IsUniformLyapunovStableFrom ℱ t₀ ∧ IsUniformGlobalBoundedFrom ℱ t₀ ∧
        IsUniformGlobalAttractiveFrom ℱ t₀) := rfl

/-- Characterization of `ODE.IsUniformGlobalAsympStableFrom`. -/
theorem isUniformGlobalAsympStableFrom_iff {ℱ : ι → ℝ → E → Set E} {t₀ : ℝ} :
    IsUniformGlobalAsympStableFrom ℱ t₀ ↔
      IsUniformLyapunovStableFrom ℱ t₀ ∧ IsUniformGlobalBoundedFrom ℱ t₀ ∧
        IsUniformGlobalAttractiveFrom ℱ t₀ := Iff.rfl

/-- Uniform global finite-time attractivity from `t₀` for a family `ℱ` of non-autonomous
differential inclusions: for every `R > 0`, there exists `T ≥ 0` such that every global solution
`γ` from `t₀` of any `ℱ i` with `‖γ t₀‖ ≤ R` vanishes identically for `t ≥ t₀ + T`. -/
def IsUniformGlobalFiniteTimeAttractiveFrom (ℱ : ι → ℝ → E → Set E) (t₀ : ℝ) : Prop :=
  ∀ R > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
    IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ ≤ R → ∀ t ≥ t₀ + T, γ t = 0

/-- Definitional unfolding of `ODE.IsUniformGlobalFiniteTimeAttractiveFrom`. -/
theorem isUniformGlobalFiniteTimeAttractiveFrom_def (ℱ : ι → ℝ → E → Set E) (t₀ : ℝ) :
    IsUniformGlobalFiniteTimeAttractiveFrom ℱ t₀ =
      (∀ R > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
        IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ ≤ R → ∀ t ≥ t₀ + T, γ t = 0) := rfl

/-- Characterization of `ODE.IsUniformGlobalFiniteTimeAttractiveFrom`. -/
theorem isUniformGlobalFiniteTimeAttractiveFrom_iff {ℱ : ι → ℝ → E → Set E} {t₀ : ℝ} :
    IsUniformGlobalFiniteTimeAttractiveFrom ℱ t₀ ↔
      ∀ R > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
        IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ ≤ R → ∀ t ≥ t₀ + T, γ t = 0 := Iff.rfl

/-- Uniform class-$\mathcal{KL}$ stability from `t₀` for a family `ℱ` of non-autonomous
differential inclusions: there exists a class-$\mathcal{KL}$ function `β` bounding `‖γ t‖` by
`β ‖γ t₀‖ (t - t₀)` uniformly over all `i : ι`, all solutions `γ`, and all `t ≥ t₀`. -/
def IsUniformClassKLStableFrom (ℱ : ι → ℝ → E → Set E) (t₀ : ℝ) : Prop :=
  ∃ β : ℝ → ℝ → ℝ, IsClassKL β ∧ ∀ i : ι, ∀ γ : ℝ → E,
    IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ∀ t ≥ t₀, ‖γ t‖ ≤ β ‖γ t₀‖ (t - t₀)

/-- Definitional unfolding of `ODE.IsUniformClassKLStableFrom`. -/
theorem isUniformClassKLStableFrom_def (ℱ : ι → ℝ → E → Set E) (t₀ : ℝ) :
    IsUniformClassKLStableFrom ℱ t₀ =
      (∃ β : ℝ → ℝ → ℝ, IsClassKL β ∧ ∀ i : ι, ∀ γ : ℝ → E,
        IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ∀ t ≥ t₀, ‖γ t‖ ≤ β ‖γ t₀‖ (t - t₀)) := rfl

/-- Characterization of `ODE.IsUniformClassKLStableFrom`. -/
theorem isUniformClassKLStableFrom_iff {ℱ : ι → ℝ → E → Set E} {t₀ : ℝ} :
    IsUniformClassKLStableFrom ℱ t₀ ↔
      ∃ β : ℝ → ℝ → ℝ, IsClassKL β ∧ ∀ i : ι, ∀ γ : ℝ → E,
        IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ∀ t ≥ t₀, ‖γ t‖ ≤ β ‖γ t₀‖ (t - t₀) := Iff.rfl

end UniformStabilityDefs

section UniformStabilityTheorems

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ℱ : ι → ℝ → E → Set E} {t₀ : ℝ}

/-- Uniform Lyapunov stability projection from `ODE.IsUniformGlobalAsympStableFrom`. -/
theorem IsUniformGlobalAsympStableFrom.isUniformLyapunovStableFrom
    (h : IsUniformGlobalAsympStableFrom ℱ t₀) : IsUniformLyapunovStableFrom ℱ t₀ := h.1

/-- Uniform global boundedness projection from `ODE.IsUniformGlobalAsympStableFrom`. -/
theorem IsUniformGlobalAsympStableFrom.isUniformGlobalBoundedFrom
    (h : IsUniformGlobalAsympStableFrom ℱ t₀) : IsUniformGlobalBoundedFrom ℱ t₀ := h.2.1

/-- Uniform global attractivity projection from `ODE.IsUniformGlobalAsympStableFrom`. -/
theorem IsUniformGlobalAsympStableFrom.isUniformGlobalAttractiveFrom
    (h : IsUniformGlobalAsympStableFrom ℱ t₀) : IsUniformGlobalAttractiveFrom ℱ t₀ := h.2.2

/-- Uniform global finite-time attractivity implies uniform global attractivity. -/
theorem IsUniformGlobalFiniteTimeAttractiveFrom.isUniformGlobalAttractiveFrom
    (h : IsUniformGlobalFiniteTimeAttractiveFrom ℱ t₀) :
    IsUniformGlobalAttractiveFrom ℱ t₀ := by
  intro R hR ε hε
  obtain ⟨T, hT0, hT⟩ := h R hR
  refine ⟨T, hT0, fun i γ hγ hinit t ht ↦ ?_⟩
  rw [hT i γ hγ hinit t ht, norm_zero]
  exact hε

/-- Uniform class-$\mathcal{KL}$ stability implies uniform global asymptotic stability. -/
theorem IsUniformClassKLStableFrom.isUniformGlobalAsympStableFrom
    (h : IsUniformClassKLStableFrom ℱ t₀) :
    IsUniformGlobalAsympStableFrom ℱ t₀ := by
  obtain ⟨β, hβ, hbound⟩ := h
  refine ⟨fun ε hε ↦ ?_, fun R hR ↦ ?_, fun R hR ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hβ_lt⟩ := (hβ.isClassK_left le_rfl).exists_pos_forall_lt hε
    refine ⟨δ, hδ, fun i γ hγ hinit t ht ↦ ?_⟩
    have h1 : ‖γ t‖ ≤ β ‖γ t₀‖ (t - t₀) := hbound i γ hγ t ht
    have h2 : β ‖γ t₀‖ (t - t₀) ≤ β ‖γ t₀‖ 0 :=
      hβ.antitoneOn_right (norm_nonneg _) le_rfl (sub_nonneg.mpr ht) (sub_nonneg.mpr ht)
    exact (h1.trans h2).trans_lt (hβ_lt _ ⟨norm_nonneg _, hinit⟩)
  · refine ⟨β R 0, (hβ.isClassK_left le_rfl).pos hR, fun i γ hγ hinit t ht ↦ ?_⟩
    have h1 : ‖γ t‖ ≤ β ‖γ t₀‖ (t - t₀) := hbound i γ hγ t ht
    have h2 : β ‖γ t₀‖ (t - t₀) ≤ β ‖γ t₀‖ 0 :=
      hβ.antitoneOn_right (norm_nonneg _) le_rfl (sub_nonneg.mpr ht) (sub_nonneg.mpr ht)
    have h3 : β ‖γ t₀‖ 0 ≤ β R 0 :=
      (hβ.isClassK_left le_rfl).monotoneOn (norm_nonneg _) hR.le hinit
    exact h1.trans (h2.trans h3)
  · obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp (hβ.tendsto_right hR.le) ε hε
    refine ⟨max T₀ 0, le_max_right _ _, fun i γ hγ hinit t ht ↦ ?_⟩
    have hsub_ge : 0 ≤ t - t₀ := by linarith [le_max_right T₀ 0]
    have hsub_ge_T₀ : T₀ ≤ t - t₀ := by linarith [le_max_left T₀ 0]
    have h1 : ‖γ t‖ ≤ β ‖γ t₀‖ (t - t₀) := hbound i γ hγ t (by linarith)
    have h2 : β ‖γ t₀‖ (t - t₀) ≤ β R (t - t₀) :=
      (hβ.isClassK_left hsub_ge).monotoneOn (norm_nonneg _) hR.le hinit
    have h3 := hT₀ (t - t₀) hsub_ge_T₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hβ.nonneg hR.le hsub_ge)] at h3
    exact (h1.trans h2).trans_lt h3

/-- **Uniform Lyapunov stability from a nonincreasing sandwich Lyapunov function** (class
$\mathcal{K}$ bounds): if `α₁ ‖x‖ ≤ V x ≤ α₂ ‖x‖` with `α₁, α₂` of class $\mathcal{K}$ and `V ∘ γ`
is antitone on `[t₀, ∞)` along every solution `γ` of every `ℱ i`, then `ℱ` is uniformly Lyapunov
stable from `t₀`. -/
theorem isUniformLyapunovStableFrom_of_isClassK
    {V : E → ℝ} {α₁ α₂ : ℝ → ℝ} (hα₁ : IsClassK α₁) (hα₂ : IsClassK α₂)
    (hbounds : ∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖)
    (hanti : ∀ i : ι, ∀ γ : ℝ → E,
      IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → AntitoneOn (V ∘ γ) (Set.Ici t₀)) :
    IsUniformLyapunovStableFrom ℱ t₀ := by
  intro ε hε
  obtain ⟨δ, hδ, hα₂_lt⟩ := hα₂.exists_pos_forall_lt (hα₁.pos hε)
  refine ⟨δ, hδ, fun i γ hγ hinit t ht ↦ ?_⟩
  have hV_le : V (γ t) ≤ V (γ t₀) := hanti i γ hγ le_rfl ht ht
  have h_lt : α₁ ‖γ t‖ < α₁ ε :=
    ((hbounds (γ t)).1.trans hV_le).trans_lt
      ((hbounds (γ t₀)).2.trans_lt (hα₂_lt _ ⟨norm_nonneg _, hinit⟩))
  exact hα₁.lt_of_apply_lt (norm_nonneg _) hε.le h_lt

/-- **Uniform Lyapunov stability from a nonincreasing $\mathcal{K}_\infty$-sandwiched Lyapunov
function**: if `α₁ ‖x‖ ≤ V x ≤ α₂ ‖x‖` with `α₁, α₂` of class $\mathcal{K}_\infty$ and `V ∘ γ`
is antitone on `[t₀, ∞)` along every solution `γ` of every `ℱ i`, then `ℱ` is uniformly Lyapunov
stable from `t₀`. -/
theorem isUniformLyapunovStableFrom_of_lyapunov
    {V : E → ℝ} {α₁ α₂ : ℝ → ℝ} (hα₁ : IsClassKInf α₁) (hα₂ : IsClassKInf α₂)
    (hbounds : ∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖)
    (hanti : ∀ i : ι, ∀ γ : ℝ → E,
      IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → AntitoneOn (V ∘ γ) (Set.Ici t₀)) :
    IsUniformLyapunovStableFrom ℱ t₀ :=
  isUniformLyapunovStableFrom_of_isClassK hα₁.isClassK hα₂.isClassK hbounds hanti

/-- **Uniform global boundedness from a nonincreasing $\mathcal{K}_\infty$-sandwiched Lyapunov
function**: if `α₁ ‖x‖ ≤ V x ≤ α₂ ‖x‖` with `α₁, α₂` of class $\mathcal{K}_\infty$ and `V ∘ γ`
is antitone on `[t₀, ∞)` along every solution `γ` of every `ℱ i`, then `ℱ` is uniformly globally
bounded from `t₀`. -/
theorem isUniformGlobalBoundedFrom_of_lyapunov
    {V : E → ℝ} {α₁ α₂ : ℝ → ℝ} (hα₁ : IsClassKInf α₁) (hα₂ : IsClassKInf α₂)
    (hbounds : ∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖)
    (hanti : ∀ i : ι, ∀ γ : ℝ → E,
      IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → AntitoneOn (V ∘ γ) (Set.Ici t₀)) :
    IsUniformGlobalBoundedFrom ℱ t₀ := by
  intro R hR
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hα₁.tendsto_atTop.eventually_ge_atTop (α₂ R + 1))
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun i γ hγ hinit t ht ↦ ?_⟩
  have hV_le : V (γ t) ≤ V (γ t₀) := hanti i γ hγ le_rfl ht ht
  have hα₁_le : α₁ ‖γ t‖ ≤ α₂ R :=
    ((hbounds (γ t)).1.trans hV_le).trans
      ((hbounds (γ t₀)).2.trans (hα₂.isClassK.monotoneOn (norm_nonneg _) hR.le hinit))
  by_contra hgt
  push Not at hgt
  have hge : M ≤ ‖γ t‖ := (le_max_left M 1).trans hgt.le
  linarith [hM ‖γ t‖ hge]

/-- **Uniform global asymptotic stability from a Lyapunov function with uniform $V$-attractivity**:
combines `ODE.isUniformLyapunovStableFrom_of_lyapunov` and
`ODE.isUniformGlobalBoundedFrom_of_lyapunov` with uniform attractivity of `V` to `0`. -/
theorem isUniformGlobalAsympStableFrom_of_lyapunov
    {V : E → ℝ} {α₁ α₂ : ℝ → ℝ} (hα₁ : IsClassKInf α₁) (hα₂ : IsClassKInf α₂)
    (hbounds : ∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖)
    (hanti : ∀ i : ι, ∀ γ : ℝ → E,
      IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → AntitoneOn (V ∘ γ) (Set.Ici t₀))
    (hattr : ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
      IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ ≤ R → ∀ t ≥ t₀ + T, V (γ t) < ε) :
    IsUniformGlobalAsympStableFrom ℱ t₀ := by
  refine ⟨isUniformLyapunovStableFrom_of_lyapunov hα₁ hα₂ hbounds hanti,
    isUniformGlobalBoundedFrom_of_lyapunov hα₁ hα₂ hbounds hanti, fun R hR ε hε ↦ ?_⟩
  obtain ⟨T, hT0, hVT⟩ := hattr R hR (α₁ ε) (hα₁.isClassK.pos hε)
  refine ⟨T, hT0, fun i γ hγ hinit t ht ↦ ?_⟩
  exact hα₁.isClassK.lt_of_apply_lt (norm_nonneg _) hε.le
    ((hbounds (γ t)).1.trans_lt (hVT i γ hγ hinit t ht))

/-- **Uniform global finite-time attractivity from a lower-bounded Lyapunov function hitting `0` in
uniform finite time**. -/
theorem isUniformGlobalFiniteTimeAttractiveFrom_of_lyapunov
    {V : E → ℝ} {α₁ : ℝ → ℝ} (hα₁ : IsClassK α₁) (hlow : ∀ x : E, α₁ ‖x‖ ≤ V x)
    (hzero : ∀ R > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
      IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ ≤ R → ∀ t ≥ t₀ + T, V (γ t) = 0) :
    IsUniformGlobalFiniteTimeAttractiveFrom ℱ t₀ := by
  intro R hR
  obtain ⟨T, hT0, hVT⟩ := hzero R hR
  refine ⟨T, hT0, fun i γ hγ hinit t ht ↦ ?_⟩
  have hle : α₁ ‖γ t‖ ≤ 0 := (hlow (γ t)).trans (hVT i γ hγ hinit t ht).le
  by_contra hne
  have hpos : 0 < α₁ ‖γ t‖ := hα₁.pos (norm_pos_iff.mpr hne)
  linarith

/-- **Uniform global finite-time attractivity from a nonincreasing Lyapunov function hitting `0` at
time `t₀ + T(R)`**. -/
theorem isUniformGlobalFiniteTimeAttractiveFrom_of_lyapunov_at
    {V : E → ℝ} {α₁ : ℝ → ℝ} (hα₁ : IsClassK α₁) (hlow : ∀ x : E, α₁ ‖x‖ ≤ V x)
    (hanti : ∀ i : ι, ∀ γ : ℝ → E,
      IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → AntitoneOn (V ∘ γ) (Set.Ici t₀))
    (hzero : ∀ R > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ i : ι, ∀ γ : ℝ → E,
      IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ ≤ R → V (γ (t₀ + T)) = 0) :
    IsUniformGlobalFiniteTimeAttractiveFrom ℱ t₀ := by
  refine isUniformGlobalFiniteTimeAttractiveFrom_of_lyapunov hα₁ hlow fun R hR ↦ ?_
  obtain ⟨T, hT0, hVT⟩ := hzero R hR
  refine ⟨T, hT0, fun i γ hγ hinit t ht ↦ ?_⟩
  have h1 : V (γ t) ≤ V (γ (t₀ + T)) :=
    hanti i γ hγ (by linarith : t₀ ≤ t₀ + T) (by linarith : t₀ ≤ t) ht
  have h2 : 0 ≤ V (γ t) := (hα₁.nonneg (norm_nonneg _)).trans (hlow (γ t))
  linarith [hVT i γ hγ hinit]

end UniformStabilityTheorems

/-! ## 2. Finite-Time Square-Root Lyapunov Decay -/

section SqrtFiniteTimeDecay

/-- **Forward invariance of the zero set and monotonicity from nonpositive derivative on
`{f > 0}`**: if `f : ℝ → ℝ` is nonnegative and continuous on `[t₀, ∞)`, absolutely continuous on
every `[t₀, T]` (`T > t₀`), and `deriv f t ≤ 0` almost everywhere on `{t | 0 < f t}`, then `f`
vanishes on `[a, ∞)` whenever `f a = 0` (`a ≥ t₀`). -/
theorem eq_zero_of_ge_of_ac_deriv_nonpos_on_pos {f : ℝ → ℝ} {t₀ a b : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici t₀)) (hf_nn : ∀ t ≥ t₀, 0 ≤ f t)
    (hf_ac : ∀ T > t₀, IsAbsolutelyContinuousOn f t₀ T)
    (hderiv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), 0 < f t → deriv f t ≤ 0)
    (ha : t₀ ≤ a) (hab : a ≤ b) (hfa : f a = 0) : f b = 0 := by
  by_contra hne
  have hfb_pos : 0 < f b := lt_of_le_of_ne (hf_nn b (ha.trans hab)) (Ne.symm hne)
  let S : Set ℝ := {s ∈ Set.Icc a b | f s = 0}
  have hS_closed : IsClosed S :=
    (hf_cont.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ha)))
      |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, hfa⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hs ↦ hs.1.2⟩
  let tstar : ℝ := sSup S
  have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have htstar_lt : tstar < b := lt_of_le_of_ne htstar_mem.1.2 fun h ↦ by
    rw [h] at htstar_mem
    linarith [htstar_mem.2]
  have ht₀_lt_b : t₀ < b := (ha.trans htstar_mem.1.1).trans_lt htstar_lt
  have hpos_Ioc : ∀ s ∈ Set.Ioc tstar b, 0 < f s := fun s hs ↦ by
    refine lt_of_le_of_ne (hf_nn s (ha.trans (htstar_mem.1.1.trans hs.1.le))) ?_
    intro h0
    have hsmem : s ∈ S := ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩, h0.symm⟩
    exact not_le_of_gt hs.1 (le_csSup hS_bdd hsmem)
  have hsub : Set.Icc tstar b ⊆ Set.Icc t₀ b :=
    Set.Icc_subset_Icc_left (ha.trans htstar_mem.1.1)
  have hfac_sub : IsAbsolutelyContinuousOn f tstar b :=
    (hf_ac b ht₀_lt_b).mono (ha.trans htstar_mem.1.1) htstar_lt.le le_rfl
  have hae_ne : ∀ᵐ t ∂(volume.restrict (Set.Icc tstar b)), t ≠ tstar := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ tstar by simp [ae_iff, measure_singleton]] with t ht _
    exact ht
  have hderiv_sub : ∀ᵐ t ∂(volume.restrict (Set.Icc tstar b)), deriv f t ≤ 0 := by
    have hres := ae_restrict_of_ae_restrict_of_subset hsub (hderiv b ht₀_lt_b)
    filter_upwards [hres, ae_restrict_mem measurableSet_Icc, hae_ne] with t hdt htmem hne_t
    exact hdt (hpos_Ioc t ⟨lt_of_le_of_ne htmem.1 hne_t.symm, htmem.2⟩)
  have hle := antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos htstar_lt.le hfac_sub hderiv_sub
  linarith [htstar_mem.2]

/-- **Monotonicity from nonpositive a.e. derivative on `{f > 0}`**: if `f : ℝ → ℝ` is nonnegative
and continuous on `[t₀, ∞)`, absolutely continuous on every `[t₀, T]` (`T > t₀`), and
`deriv f t ≤ 0` almost everywhere on `{t | 0 < f t}`, then `f` is antitone on `[t₀, ∞)`. -/
theorem antitoneOn_of_ac_deriv_nonpos_on_pos {f : ℝ → ℝ} {t₀ : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici t₀)) (hf_nn : ∀ t ≥ t₀, 0 ≤ f t)
    (hf_ac : ∀ T > t₀, IsAbsolutelyContinuousOn f t₀ T)
    (hderiv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), 0 < f t → deriv f t ≤ 0) :
    AntitoneOn f (Set.Ici t₀) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · by_cases hzero : ∃ c ∈ Set.Icc a b, f c = 0
    · obtain ⟨c, hc, hfc⟩ := hzero
      have hfb0 : f b = 0 := eq_zero_of_ge_of_ac_deriv_nonpos_on_pos hf_cont hf_nn hf_ac hderiv
        (ha.trans hc.1) hc.2 hfc
      rw [hfb0]
      exact hf_nn a ha
    · push Not at hzero
      have ht₀_lt_b : t₀ < b := ha.trans_lt hlt
      have hsub : Set.Icc a b ⊆ Set.Icc t₀ b := Set.Icc_subset_Icc_left ha
      have hfac_sub : IsAbsolutelyContinuousOn f a b :=
        (hf_ac b ht₀_lt_b).mono ha hab le_rfl
      have hderiv_sub : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), deriv f t ≤ 0 := by
        have hres := ae_restrict_of_ae_restrict_of_subset hsub (hderiv b ht₀_lt_b)
        filter_upwards [hres, ae_restrict_mem measurableSet_Icc] with t hdt htmem
        exact hdt (lt_of_le_of_ne (hf_nn t (ha.trans htmem.1)) (Ne.symm (hzero t htmem)))
      exact antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hlt.le hfac_sub hderiv_sub

/-- **Finite-time square-root Lyapunov decay**: if `f : ℝ → ℝ` is continuous and nonnegative on
`[t₀, ∞)`, absolutely continuous on every `[t₀, T]` (`T > t₀`), and satisfies
`deriv f t ≤ -c * Real.sqrt (f t)` (`0 < c`) almost everywhere where `0 < f t`, then for all
`t ≥ t₀`, `Real.sqrt (f t) ≤ max (Real.sqrt (f t₀) - (c / 2) * (t - t₀)) 0`, and consequently
`f t = 0` for all `t ≥ t₀ + 2 * Real.sqrt (f t₀) / c`. -/
theorem eq_zero_of_ac_sqrt_dissipation {f : ℝ → ℝ} {t₀ c : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici t₀)) (hf_nn : ∀ t ≥ t₀, 0 ≤ f t)
    (hf_ac : ∀ T > t₀, IsAbsolutelyContinuousOn f t₀ T) (hc : 0 < c)
    (hderiv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      0 < f t → deriv f t ≤ -c * Real.sqrt (f t)) :
    (∀ t ≥ t₀, Real.sqrt (f t) ≤ max (Real.sqrt (f t₀) - (c / 2) * (t - t₀)) 0) ∧
      (∀ t ≥ t₀ + 2 * Real.sqrt (f t₀) / c, f t = 0) := by
  have hanti : AntitoneOn f (Set.Ici t₀) :=
    antitoneOn_of_ac_deriv_nonpos_on_pos hf_cont hf_nn hf_ac fun T hT ↦ by
      filter_upwards [hderiv T hT] with t hdt hpos
      exact (hdt hpos).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (Real.sqrt_nonneg _))
  have hbound : ∀ t ≥ t₀,
      Real.sqrt (f t) ≤ max (Real.sqrt (f t₀) - (c / 2) * (t - t₀)) 0 := by
    intro t ht
    rcases eq_or_lt_of_le (hf_nn t ht) with hft0 | hft_pos
    · rw [← hft0, Real.sqrt_zero]
      exact le_max_right _ _
    · rcases eq_or_lt_of_le ht with rfl | hlt
      · simp
      · have hpos_Icc : ∀ s ∈ Set.uIcc t₀ t, 0 < f s := fun s hs ↦ by
          rw [Set.uIcc_of_le ht] at hs
          exact hft_pos.trans_le (hanti hs.1 ht hs.2)
        have hf_ac_int : AbsolutelyContinuousOnInterval f t₀ t :=
          (hf_ac t hlt).absolutelyContinuousOnInterval ht
        have hsqrt_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.sqrt (f s)) t₀ t :=
          hf_ac_int.comp_of_contDiffAt fun _ ⟨s, hs, hEq⟩ ↦
            hEq ▸ Real.contDiffAt_sqrt (hpos_Icc s hs).ne'
        have hsqrt_deriv : ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ t)),
            deriv (fun u ↦ Real.sqrt (f u)) s ≤ -(c / 2) := by
          obtain ⟨v, hv, hrep⟩ := hf_ac t hlt
          filter_upwards [IsAbsolutelyContinuousOn.ae_hasDerivAt ht hv hrep,
            hderiv t hlt, ae_restrict_mem measurableSet_Icc] with s hds hineq hsmem
          have hf_pos_s : 0 < f s := hpos_Icc s (Set.uIcc_of_le ht ▸ hsmem)
          have hsq_pos_s : 0 < Real.sqrt (f s) := Real.sqrt_pos.mpr hf_pos_s
          have hdf : HasDerivAt f (deriv f s) s := by rwa [hds.deriv]
          have hdsqrt : HasDerivAt (fun u ↦ Real.sqrt (f u))
              (deriv f s / (2 * Real.sqrt (f s))) s :=
            ((Real.hasDerivAt_sqrt hf_pos_s.ne').comp s hdf).congr_deriv (by ring)
          rw [hdsqrt.deriv, div_le_iff₀ (mul_pos zero_lt_two hsq_pos_s)]
          have h_le : deriv f s ≤ -c * Real.sqrt (f s) := hineq hf_pos_s
          linarith
        have hint_le : Real.sqrt (f t) - Real.sqrt (f t₀) ≤ ∫ _s in t₀..t, -(c / 2) := by
          rw [← hsqrt_ac.integral_deriv_eq_sub]
          exact intervalIntegral.integral_mono_ae_restrict ht hsqrt_ac.intervalIntegrable_deriv
            intervalIntegrable_const hsqrt_deriv
        rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
        exact le_max_of_le_left (by linarith)
  refine ⟨hbound, fun t ht ↦ ?_⟩
  have hT_nn : 0 ≤ 2 * Real.sqrt (f t₀) / c := by positivity
  have ht0 : t₀ ≤ t := by linarith
  have hbt := hbound t ht0
  have hmul_ge : Real.sqrt (f t₀) ≤ (c / 2) * (t - t₀) := by
    have h1 : 2 * Real.sqrt (f t₀) / c ≤ t - t₀ := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ c / 2)
    have hcalc : (c / 2) * (2 * Real.sqrt (f t₀) / c) = Real.sqrt (f t₀) := by
      field_simp [hc.ne']
    linarith
  have hmax0 : max (Real.sqrt (f t₀) - (c / 2) * (t - t₀)) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr hmul_ge)
  rw [hmax0] at hbt
  have hsq0 : Real.sqrt (f t) = 0 := le_antisymm hbt (Real.sqrt_nonneg _)
  exact (Real.sqrt_eq_zero (hf_nn t ht0)).mp hsq0

end SqrtFiniteTimeDecay

/-! ## 3. $3/2$-Power Young Inequalities -/

section ThreeHalvesYoung

/-- Exact `Real.rpow` identity `c ^ (3 / 2 : ℝ) = c * Real.sqrt c` for `0 ≤ c`. -/
theorem rpow_three_halves_eq_mul_sqrt {c : ℝ} (hc : 0 ≤ c) :
    c ^ (3 / 2 : ℝ) = c * Real.sqrt c := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hc (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- **$3/2$-power Young inequality**: for all `0 ≤ a` and `0 ≤ b`,
`a * b ≤ (2 / 3 : ℝ) * a ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * b ^ 3`. -/
theorem three_halves_young_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ (2 / 3 : ℝ) * a ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * b ^ 3 := by
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) (3 : ℝ) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hy := Real.young_inequality_of_nonneg ha hb hpq
  have hb3 : b ^ (3 : ℝ) = b ^ 3 := Real.rpow_natCast b 3
  rw [hb3] at hy
  linarith

/-- **Quadratic-over-square-root Young inequality**: for `0 < a` and arbitrary `b : ℝ`,
`b ^ 2 / Real.sqrt a ≤ (1 / 3 : ℝ) * Real.sqrt a + (2 / 3 : ℝ) * (|b| ^ 3 / a)`. -/
theorem sq_div_sqrt_le_young {a : ℝ} (b : ℝ) (ha : 0 < a) :
    b ^ 2 / Real.sqrt a ≤ (1 / 3 : ℝ) * Real.sqrt a + (2 / 3 : ℝ) * (|b| ^ 3 / a) := by
  have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hy := three_halves_young_le (sq_nonneg |b|) hsq_pos.le
  have h1 : (|b| ^ 2) ^ (3 / 2 : ℝ) = |b| ^ 3 := by
    rw [← Real.rpow_natCast |b| 2, ← Real.rpow_mul (abs_nonneg b)]
    norm_num
  have h2 : Real.sqrt a ^ 3 = a * Real.sqrt a := by
    calc Real.sqrt a ^ 3 = Real.sqrt a ^ 2 * Real.sqrt a := by ring
      _ = a * Real.sqrt a := by rw [Real.sq_sqrt ha.le]
  rw [h1, h2] at hy
  rw [sq_abs] at hy
  have hdiv := div_le_div_of_nonneg_right hy ha.le
  have hlhs : b ^ 2 * Real.sqrt a / a = b ^ 2 / Real.sqrt a := by
    field_simp [ha.ne', hsq_pos.ne']
    rw [Real.sq_sqrt ha.le]
  have hrhs : ((2 / 3 : ℝ) * |b| ^ 3 + (1 / 3 : ℝ) * (a * Real.sqrt a)) / a =
      (1 / 3 : ℝ) * Real.sqrt a + (2 / 3 : ℝ) * (|b| ^ 3 / a) := by
    field_simp [ha.ne']
    ring
  linarith

/-- **Scaled $3/2$-power Young inequality**: for `0 ≤ c`, `0 < a`, and arbitrary `b : ℝ`,
`c * |b| ≤ (2 / 3 : ℝ) * (c * Real.sqrt c) * Real.sqrt a + (1 / 3 : ℝ) * (|b| ^ 3 / a)`. -/
theorem mul_abs_le_three_halves_young {c a : ℝ} (b : ℝ) (hc : 0 ≤ c) (ha : 0 < a) :
    c * |b| ≤ (2 / 3 : ℝ) * (c * Real.sqrt c) * Real.sqrt a + (1 / 3 : ℝ) * (|b| ^ 3 / a) := by
  let u : ℝ := a ^ (1 / 3 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos ha (1 / 3 : ℝ)
  have hy := three_halves_young_le (mul_nonneg hc hu.le) (div_nonneg (abs_nonneg b) hu.le)
  have hlhs : c * u * (|b| / u) = c * |b| := by field_simp [hu.ne']
  have hu32 : u ^ (3 / 2 : ℝ) = Real.sqrt a := by
    dsimp only [u]
    rw [← Real.rpow_mul ha.le, Real.sqrt_eq_rpow]
    norm_num
  have hu3 : u ^ 3 = a := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
  have hterm1 : (c * u) ^ (3 / 2 : ℝ) = (c * Real.sqrt c) * Real.sqrt a := by
    rw [Real.mul_rpow hc hu.le, rpow_three_halves_eq_mul_sqrt hc, hu32]
  have hterm2 : (|b| / u) ^ 3 = |b| ^ 3 / a := by
    rw [div_pow, hu3]
  rw [hlhs, hterm1, hterm2] at hy
  linarith

end ThreeHalvesYoung

/-! ## 4. Nontrivial `[Nontrivial]` Witnesses & Sharpness Counterexamples -/

section Witnesses

/-- Helper: exponential norm decay on any Banach space under `x' ∈ {-c(t) x}` for a continuous
scalar rate `c ≥ 1`, via continuous dual functionals and an integrating factor. -/
private lemma norm_le_exp_neg_of_damped_sol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {c : ℝ → ℝ} (hc_cont : Continuous c)
    (hc_ge : ∀ s, 1 ≤ c s) {t₀ t : ℝ} {γ : ℝ → E}
    (hγ : IsNonautDiffInclusionSolFrom (fun (t : ℝ) (x : E) ↦ {-c t • x}) t₀ γ)
    (ht : t₀ ≤ t) : ‖γ t‖ ≤ Real.exp (-(t - t₀)) * ‖γ t₀‖ := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · obtain ⟨v, hv, hrep, hae⟩ := hγ.2 t hlt
    let C : ℝ → ℝ := fun s ↦ ∫ u in t₀..s, c u
    have hC_deriv : ∀ s : ℝ, HasDerivAt C (c s) s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable t₀ s)
        hc_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hc_cont.continuousAt
    have hC_ac : AbsolutelyContinuousOnInterval C t₀ t :=
      (hc_cont.intervalIntegrable t₀ t).absolutelyContinuousOnInterval_intervalIntegral'
        left_mem_uIcc
    have hE_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (C s)) t₀ t :=
      hC_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
    have hγ_eq : γ t = Real.exp (-C t) • γ t₀ := by
      refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ ?_
      have hℓ_ac_rep : ∀ s ∈ Set.Icc t₀ t, ℓ (γ s) = ℓ (γ t₀) + ∫ u in t₀..s, ℓ (v u) := by
        intro s hs
        have hsub : Set.uIcc t₀ s ⊆ Set.uIcc t₀ t :=
          Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le ht])
        rw [hrep s hs, map_add, ℓ.intervalIntegral_comp_comm (hv.mono_set hsub)]
      have hℓ_ac : AbsolutelyContinuousOnInterval (fun s ↦ ℓ (γ s)) t₀ t :=
        IsAbsolutelyContinuousOn.absolutelyContinuousOnInterval ht
          ⟨fun u ↦ ℓ (v u), ⟨ℓ.integrable_comp hv.1, ℓ.integrable_comp hv.2⟩, hℓ_ac_rep⟩
      have hprod_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (C s) * ℓ (γ s)) t₀ t :=
        hE_ac.mul hℓ_ac
      have hℓ_deriv : ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ t)),
          HasDerivAt (fun u ↦ ℓ (γ u)) (-(c s) * ℓ (γ s)) s := by
        have h1 := IsAbsolutelyContinuousOn.ae_hasDerivAt ht hv hrep
        filter_upwards [h1, hae] with s hds hs_mem
        rw [Set.mem_singleton_iff] at hs_mem
        have hℓd : HasDerivAt (fun u ↦ ℓ (γ u)) (ℓ (v s)) s :=
          ℓ.hasFDerivAt.comp_hasDerivAt s hds
        rwa [hs_mem, map_smul, smul_eq_mul] at hℓd
      have hprod_deriv : ∀ᵐ s ∂(volume.restrict (Set.Icc t₀ t)),
          deriv (fun u ↦ Real.exp (C u) * ℓ (γ u)) s = 0 := by
        filter_upwards [hℓ_deriv] with s hs
        have hEs : HasDerivAt (fun u ↦ Real.exp (C u)) (c s * Real.exp (C s)) s := by
          simpa [mul_comm] using (hC_deriv s).exp
        have hps : HasDerivAt (fun u ↦ Real.exp (C u) * ℓ (γ u)) 0 s :=
          (hEs.mul hs).congr_deriv (by ring)
        exact hps.deriv
      have hftc := hprod_ac.integral_deriv_eq_sub
      have hint0 : ∫ s in t₀..t, deriv (fun u ↦ Real.exp (C u) * ℓ (γ u)) s = 0 := by
        rw [← intervalIntegral.integral_zero (a := t₀) (b := t)]
        exact intervalIntegral.integral_congr_ae <| by
          rw [ae_restrict_iff' measurableSet_Icc] at hprod_deriv
          filter_upwards [hprod_deriv] with s hs hsmem
          rw [Set.uIoc_of_le ht] at hsmem
          exact hs ⟨hsmem.1.le, hsmem.2⟩
      have hC0 : C t₀ = 0 := intervalIntegral.integral_same
      have hprod_eq : Real.exp (C t) * ℓ (γ t) = ℓ (γ t₀) := by
        have := hftc.symm.trans hint0
        simp only [hC0, Real.exp_zero, one_mul] at this
        linarith
      calc ℓ (γ t) = Real.exp (-C t) * (Real.exp (C t) * ℓ (γ t)) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (-C t) * ℓ (γ t₀) := by rw [hprod_eq]
        _ = ℓ (Real.exp (-C t) • γ t₀) := by rw [map_smul, smul_eq_mul]
    have hC_ge : t - t₀ ≤ C t := by
      have hconst : ∫ _u in t₀..t, (1 : ℝ) = t - t₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [← hconst]
      exact intervalIntegral.integral_mono_on ht intervalIntegrable_const
        (hc_cont.intervalIntegrable t₀ t) fun u _ ↦ hc_ge u
    rw [hγ_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)

/-- **Nontrivial `[Nontrivial]` positive witness for `ODE.IsUniformClassKLStableFrom` and
`ODE.IsUniformGlobalAsympStableFrom`**: on any nontrivial real Banach space `E`, the time-varying
damped family `ℱ a t x = {-(1 + a ^ 2 + (Real.sin t) ^ 2) • x}` (`a : ℝ`) is uniformly
class-$\mathcal{KL}$ stable and uniformly globally asymptotically stable from `t₀`, and admits a
nontrivial global solution with `γ t₀ ≠ 0`. -/
theorem uniformGlobalAsympStable_damped_witness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] (t₀ : ℝ) :
    let ℱ : ℝ → ℝ → E → Set E := fun a t x ↦ {-(1 + a ^ 2 + (Real.sin t) ^ 2) • x}
    IsUniformClassKLStableFrom ℱ t₀ ∧ IsUniformGlobalAsympStableFrom ℱ t₀ ∧
      ∃ γ : ℝ → E, γ t₀ ≠ 0 ∧ IsNonautDiffInclusionSolFrom (ℱ 0) t₀ γ := by
  intro ℱ
  have hkl : IsUniformClassKLStableFrom ℱ t₀ := by
    refine ⟨fun r s ↦ 1 * r * Real.exp (-1 * s), isClassKL_mul_exp zero_lt_one zero_lt_one,
      fun a γ hγ t ht ↦ ?_⟩
    have hc_cont : Continuous (fun s : ℝ ↦ 1 + a ^ 2 + (Real.sin s) ^ 2) := by fun_prop
    have hc_ge : ∀ s : ℝ, 1 ≤ 1 + a ^ 2 + (Real.sin s) ^ 2 := fun s ↦ by
      nlinarith [sq_nonneg a, sq_nonneg (Real.sin s)]
    simpa only [one_mul, neg_mul, mul_comm (Real.exp _)] using
      norm_le_exp_neg_of_damped_sol hc_cont hc_ge hγ ht
  refine ⟨hkl, hkl.isUniformGlobalAsympStableFrom, ?_⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let c : ℝ → ℝ := fun s ↦ 1 + (0 : ℝ) ^ 2 + (Real.sin s) ^ 2
  have hc_cont : Continuous c := by fun_prop
  let C : ℝ → ℝ := fun s ↦ ∫ u in t₀..s, c u
  have hC_deriv : ∀ s : ℝ, HasDerivAt C (c s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable t₀ s)
      hc_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hc_cont.continuousAt
  let γ : ℝ → E := fun t ↦ Real.exp (-C t) • x₀
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (-(c s) • γ s) s := fun s ↦ by
    have hE : HasDerivAt (fun u ↦ Real.exp (-C u)) (-(c s) * Real.exp (-C s)) s := by
      simpa [mul_comm] using (hC_deriv s).neg.exp
    simpa [γ, smul_smul] using hE.smul_const x₀
  have hγ_cont : Continuous γ :=
    (Real.continuous_exp.comp (by
      rw [continuous_iff_continuousAt]
      exact fun s ↦ (hC_deriv s).neg.continuousAt)).smul continuous_const
  refine ⟨γ, by simp [γ, C, hx₀], hγ_cont.continuousOn, fun T hT ↦ ?_⟩
  have hv_cont : Continuous (fun s ↦ -(c s) • γ s) :=
    (hc_cont.neg).smul hγ_cont
  refine ⟨fun s ↦ -(c s) • γ s, hv_cont.intervalIntegrable t₀ T, fun t _ ↦ ?_, ?_⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hγ_deriv s)
      (hv_cont.intervalIntegrable t₀ t)
    rw [hftc, add_sub_cancel]
  · exact Eventually.of_forall fun s ↦ Set.mem_singleton_iff.mpr rfl

/-- **Nontrivial `[Nontrivial]` negative witness (zero damping)**: on any nontrivial real normed
space `E`, the undamped constant inclusion `ℱ () t x = {0}` is uniformly Lyapunov stable and
uniformly globally bounded from `t₀`, yet fails uniform global attractivity and hence fails
`ODE.IsUniformGlobalAsympStableFrom`. -/
theorem not_uniformGlobalAsympStable_undamped_witness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (t₀ : ℝ) :
    let ℱ : Unit → ℝ → E → Set E := fun _ _ _ ↦ {(0 : E)}
    IsUniformLyapunovStableFrom ℱ t₀ ∧ IsUniformGlobalBoundedFrom ℱ t₀ ∧
      ¬ IsUniformGlobalAttractiveFrom ℱ t₀ ∧ ¬ IsUniformGlobalAsympStableFrom ℱ t₀ := by
  intro ℱ
  have hconst : ∀ (i : Unit) (γ : ℝ → E), IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ →
      ∀ t ≥ t₀, γ t = γ t₀ := by
    intro _ γ hγ t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rfl
    · obtain ⟨v, _, hrep, hae⟩ := hγ.2 t hlt
      have hv0 : ∫ s in t₀..t, v s = 0 := by
        rw [← intervalIntegral.integral_zero (a := t₀) (b := t)]
        refine intervalIntegral.integral_congr_ae ?_
        rw [ae_restrict_iff' measurableSet_Icc] at hae
        filter_upwards [hae] with s hs hsmem
        rw [Set.uIoc_of_le ht] at hsmem
        exact hs ⟨hsmem.1.le, hsmem.2⟩
      rw [hrep t ⟨ht, le_rfl⟩, hv0, add_zero]
  have hlyap : IsUniformLyapunovStableFrom ℱ t₀ := fun ε hε ↦
    ⟨ε, hε, fun i γ hγ hinit t ht ↦ by rwa [hconst i γ hγ t ht]⟩
  have hbdd : IsUniformGlobalBoundedFrom ℱ t₀ := fun R hR ↦
    ⟨R, hR, fun i γ hγ hinit t ht ↦ by rwa [hconst i γ hγ t ht]⟩
  have hnattr : ¬ IsUniformGlobalAttractiveFrom ℱ t₀ := by
    intro hattr
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    have hnorm : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    obtain ⟨T, _, hT⟩ := hattr ‖x₀‖ hnorm (‖x₀‖ / 2) (half_pos hnorm)
    have hsol : IsNonautDiffInclusionSolFrom (ℱ ()) t₀ (fun _ ↦ x₀) :=
      ⟨continuousOn_const, fun U _ ↦ ⟨fun _ ↦ 0, intervalIntegrable_const,
        fun _ _ ↦ by simp, Eventually.of_forall fun _ ↦ Set.mem_singleton (0 : E)⟩⟩
    have hlt := hT () (fun _ ↦ x₀) hsol le_rfl (t₀ + T) le_rfl
    linarith
  exact ⟨hlyap, hbdd, hnattr, fun h ↦ hnattr h.isUniformGlobalAttractiveFrom⟩

/-- **Nontrivial `[Nontrivial]` non-uniform family witness**: on any nontrivial real normed space
`E`, the family `ℱ n t x = {-((n : ℝ) + 1)⁻¹ • x}` (`n : ℕ`) admits nonzero solutions converging
to `0` for every individual index `n`, yet fails uniform global attractivity because decay rates
vanish as `n → ∞`. -/
theorem not_uniformGlobalAttractive_slow_rate_witness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] (t₀ : ℝ) :
    let ℱ : ℕ → ℝ → E → Set E := fun n _ x ↦ {-((n : ℝ) + 1)⁻¹ • x}
    ¬ IsUniformGlobalAttractiveFrom ℱ t₀ ∧
      ∀ n : ℕ, ∃ γ : ℝ → E, γ t₀ ≠ 0 ∧ IsNonautDiffInclusionSolFrom (ℱ n) t₀ γ ∧
        Tendsto γ atTop (𝓝 0) := by
  intro ℱ
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hnorm : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hsol_aux : ∀ n : ℕ,
      (fun t ↦ Real.exp (-((n : ℝ) + 1)⁻¹ * (t - t₀)) • x₀) t₀ ≠ 0 ∧
      IsNonautDiffInclusionSolFrom (ℱ n) t₀
        (fun t ↦ Real.exp (-((n : ℝ) + 1)⁻¹ * (t - t₀)) • x₀) ∧
      Tendsto (fun t ↦ Real.exp (-((n : ℝ) + 1)⁻¹ * (t - t₀)) • x₀) atTop (𝓝 0) := by
    intro n
    let r : ℝ := ((n : ℝ) + 1)⁻¹
    let γ : ℝ → E := fun t ↦ Real.exp (-r * (t - t₀)) • x₀
    have hr_pos : 0 < r := by positivity
    have hγ_cont : Continuous γ :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).smul
        continuous_const
    have hscalar_cont : Continuous (fun s : ℝ ↦ -r * Real.exp (-r * (s - t₀))) := by fun_prop
    have hv_cont : Continuous (fun s ↦ -r • γ s) := continuous_const.smul hγ_cont
    have hsol_n : IsNonautDiffInclusionSolFrom (ℱ n) t₀ γ :=
      ⟨hγ_cont.continuousOn, fun T _ ↦ ⟨fun s ↦ -r • γ s, hv_cont.intervalIntegrable t₀ T,
        fun t _ ↦ by
          have hs_eq : (fun s ↦ -r • γ s) = fun s ↦ (-r * Real.exp (-r * (s - t₀))) • x₀ := by
            ext s; simp [γ, smul_smul]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := t)
            (f := fun u ↦ Real.exp (-r * (u - t₀)))
            (f' := fun s ↦ -r * Real.exp (-r * (s - t₀))) (fun s _ ↦ by
              simpa [mul_comm] using (((hasDerivAt_id s).sub_const t₀).const_mul (-r)).exp)
            (hscalar_cont.intervalIntegrable t₀ t)
          rw [hs_eq, intervalIntegral.integral_smul_const, hftc, sub_self, mul_zero, Real.exp_zero,
            sub_smul, one_smul]
          simp [γ],
        Eventually.of_forall fun _ ↦ Set.mem_singleton_iff.mpr rfl⟩⟩
    have hlim : Tendsto γ atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ -r * (t - t₀)) atTop atBot :=
        (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop_of_neg
          (neg_lt_zero.mpr hr_pos)
      simpa only [Function.comp_def, γ, zero_smul] using
        (Real.tendsto_exp_atBot.comp harg).smul_const x₀
    exact ⟨by simp [hx₀], hsol_n, hlim⟩
  refine ⟨fun hattr ↦ ?_,
    fun n ↦ ⟨fun t ↦ Real.exp (-((n : ℝ) + 1)⁻¹ * (t - t₀)) • x₀, hsol_aux n⟩⟩
  obtain ⟨T, hT0, hT⟩ := hattr ‖x₀‖ hnorm (‖x₀‖ * Real.exp (-1))
    (mul_pos hnorm (Real.exp_pos _))
  obtain ⟨N, hN⟩ := exists_nat_gt T
  let r : ℝ := ((N : ℝ) + 1)⁻¹
  let γ : ℝ → E := fun t ↦ Real.exp (-r * (t - t₀)) • x₀
  have hsolN := (hsol_aux N).2.1
  have hinit : ‖γ t₀‖ ≤ ‖x₀‖ := by simp [γ]
  have hlt := hT N γ hsolN hinit (t₀ + T) le_rfl
  have hrT : -1 ≤ -r * T := by
    have hN1 : T ≤ (N : ℝ) + 1 := by linarith
    have hmul : r * T ≤ 1 := by
      dsimp only [r]
      rw [inv_mul_le_one₀ (by positivity)]
      exact hN1
    linarith
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-r * T) := Real.exp_le_exp.mpr hrT
  have hnorm_ge : ‖x₀‖ * Real.exp (-1) ≤ ‖γ (t₀ + T)‖ := by
    simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [mul_comm ‖x₀‖]
    exact mul_le_mul_of_nonneg_right hexp_ge hnorm.le
  linarith

/-- **Exact finite-time square-root dissipation witness**: for any `t₀ : ℝ`, `r₀ ≥ 0`, and
`c > 0`, the function `f t = (max (r₀ - (c / 2) * (t - t₀)) 0) ^ 2` satisfies all hypotheses of
`ODE.eq_zero_of_ac_sqrt_dissipation`, achieves exact equality
`Real.sqrt (f t) = max (Real.sqrt (f t₀) - (c / 2) * (t - t₀)) 0` for all `t ≥ t₀`, vanishes
for `t ≥ t₀ + 2 * Real.sqrt (f t₀) / c`, and stays strictly positive for
`t₀ ≤ t < t₀ + 2 * Real.sqrt (f t₀) / c`. -/
theorem sqrt_finiteTime_witness {t₀ r₀ c : ℝ} (hr₀ : 0 ≤ r₀) (hc : 0 < c) :
    let f : ℝ → ℝ := fun t ↦ (max (r₀ - (c / 2) * (t - t₀)) 0) ^ 2
    ContinuousOn f (Set.Ici t₀) ∧
      (∀ t ≥ t₀, 0 ≤ f t) ∧
      (∀ T > t₀, IsAbsolutelyContinuousOn f t₀ T) ∧
      (∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
        0 < f t → deriv f t = -c * Real.sqrt (f t)) ∧
      (∀ t ≥ t₀, Real.sqrt (f t) = max (Real.sqrt (f t₀) - (c / 2) * (t - t₀)) 0) ∧
      (∀ t ≥ t₀ + 2 * Real.sqrt (f t₀) / c, f t = 0) ∧
      (∀ t, t₀ ≤ t → t < t₀ + 2 * Real.sqrt (f t₀) / c → 0 < f t) := by
  intro f
  let Tstar : ℝ := t₀ + 2 * r₀ / c
  let v : ℝ → ℝ := fun s ↦ if s < Tstar then -c * (r₀ - (c / 2) * (s - t₀)) else 0
  have hf_cont : Continuous f := by fun_prop
  have hf_sqrt : ∀ t : ℝ, Real.sqrt (f t) = max (r₀ - (c / 2) * (t - t₀)) 0 := fun t ↦
    Real.sqrt_sq (le_max_right _ _)
  have hf_t₀ : Real.sqrt (f t₀) = r₀ := by simp [f, hr₀]
  have hlin_iff : ∀ s : ℝ, s < Tstar ↔ 0 < r₀ - (c / 2) * (s - t₀) := fun s ↦ by
    dsimp only [Tstar]
    constructor <;> intro h
    · have h1 : (c / 2) * (s - t₀) < (c / 2) * (2 * r₀ / c) :=
        mul_lt_mul_of_pos_left (by linarith) (half_pos hc)
      have hcalc : (c / 2) * (2 * r₀ / c) = r₀ := by field_simp [hc.ne']
      linarith
    · have h1 : (c / 2) * (s - t₀) < r₀ := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 (show 0 < 2 / c by positivity)
      have hcalc : (2 / c) * ((c / 2) * (s - t₀)) = s - t₀ := by field_simp [hc.ne']
      have hcalc2 : (2 / c) * r₀ = 2 * r₀ / c := by ring
      linarith
  have hTstar_ge : t₀ ≤ Tstar := by
    dsimp [Tstar]; linarith [div_nonneg (mul_nonneg zero_le_two hr₀) hc.le]
  have hf_ac : ∀ T > t₀, IsAbsolutelyContinuousOn f t₀ T := fun T hT ↦ by
    let g : ℝ → ℝ := fun s ↦ -c * (r₀ - (c / 2) * (s - t₀))
    have hg_cont : Continuous g := by fun_prop
    have hv_int : IntervalIntegrable v volume t₀ T := by
      have hv_meas : AEStronglyMeasurable v (volume.restrict (Set.uIoc t₀ T)) :=
        (hg_cont.stronglyMeasurable.ite measurableSet_Iio
          stronglyMeasurable_const).aestronglyMeasurable
      obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg_cont.continuousOn
      refine (intervalIntegrable_const (c := max M 0)).mono_fun hv_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Real.norm_of_nonneg (le_max_right M 0)]
      by_cases hlt : s < Tstar
      · simp only [v, ite_eq_left hlt]
        exact (hM s (Set.uIoc_subset_uIcc hs)).trans (le_max_left _ _)
      · simp only [v, ite_eq_right hlt, norm_zero]
        exact le_max_right _ _
    have hrep : ∀ t ∈ Set.Icc t₀ T, f t = f t₀ + ∫ s in t₀..t, v s := fun t ht ↦ by
      have hftc_g : ∀ a b : ℝ, ∫ s in a..b, g s =
          (r₀ - (c / 2) * (b - t₀)) ^ 2 - (r₀ - (c / 2) * (a - t₀)) ^ 2 := fun a b ↦ by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u ↦ (r₀ - (c / 2) * (u - t₀)) ^ 2) (f' := g) (fun s _ ↦ ?_)
          (hg_cont.intervalIntegrable a b)
        have h1 : HasDerivAt (fun u ↦ r₀ - (c / 2) * (u - t₀)) (-(c / 2)) s := by
          simpa using (((hasDerivAt_id s).sub_const t₀).const_mul (c / 2)).const_sub r₀
        exact (h1.pow 2).congr_deriv (by dsimp [g]; ring)
      have hf_t₀_eq : f t₀ = r₀ ^ 2 := by simp [f, hr₀]
      by_cases hle : t ≤ Tstar
      · have hint_eq : ∫ s in t₀..t, v s = ∫ s in t₀..t, g s := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [show ∀ᵐ s : ℝ, s ≠ Tstar by simp [ae_iff, measure_singleton]]
            with s hsne hsmem
          rw [Set.uIoc_of_le ht.1] at hsmem
          exact ite_eq_left (lt_of_le_of_ne (hsmem.2.trans hle) hsne)
        have hpos_t : 0 ≤ r₀ - (c / 2) * (t - t₀) := by
          rcases hle.lt_or_eq with hlt_t | rfl
          · exact ((hlin_iff t).mp hlt_t).le
          · dsimp [Tstar]; rw [add_sub_cancel_left]; field_simp [hc.ne']; simp
        rw [hint_eq, hftc_g, hf_t₀_eq]
        dsimp [f]; rw [max_eq_left hpos_t]; ring
      · push Not at hle
        have hv_sub1 : IntervalIntegrable v volume t₀ Tstar :=
          hv_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (by
            rw [Set.uIcc_of_le hT.le]; exact ⟨hTstar_ge, hle.le.trans ht.2⟩))
        have hv_sub2 : IntervalIntegrable v volume Tstar t :=
          hv_int.mono_set (Set.uIcc_subset_uIcc (by
            rw [Set.uIcc_of_le hT.le]; exact ⟨hTstar_ge, hle.le.trans ht.2⟩)
            (by rw [Set.uIcc_of_le hT.le]; exact ht))
        have hint1 : ∫ s in t₀..Tstar, v s = ∫ s in t₀..Tstar, g s := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [show ∀ᵐ s : ℝ, s ≠ Tstar by simp [ae_iff, measure_singleton]]
            with s hsne hsmem
          rw [Set.uIoc_of_le hTstar_ge] at hsmem
          exact ite_eq_left (lt_of_le_of_ne hsmem.2 hsne)
        have hint2 : ∫ s in Tstar..t, v s = 0 := by
          rw [← intervalIntegral.integral_zero (a := Tstar) (b := t)]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with s hsmem
          rw [Set.uIoc_of_le hle.le] at hsmem
          exact ite_eq_right (not_lt.mpr hsmem.1.le)
        rw [← intervalIntegral.integral_add_adjacent_intervals hv_sub1 hv_sub2, hint1, hint2,
          add_zero, hftc_g, hf_t₀_eq]
        have hTstar_val : r₀ - (c / 2) * (Tstar - t₀) = 0 := by
          dsimp [Tstar]; field_simp [hc.ne']; ring
        have hneg_t : r₀ - (c / 2) * (t - t₀) ≤ 0 := by
          by_contra hpos_t; push Not at hpos_t; exact hle.not_ge ((hlin_iff t).mpr hpos_t).le
        dsimp [f]; rw [hTstar_val, max_eq_right hneg_t]; ring
    exact ⟨v, hv_int, hrep⟩
  have hderiv_eq : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      0 < f t → deriv f t = -c * Real.sqrt (f t) := fun T _ ↦ by
    filter_upwards with t hpos
    have hlin_pos : 0 < r₀ - (c / 2) * (t - t₀) := by
      by_contra hle; push Not at hle
      have hf0 : f t = 0 := by dsimp [f]; rw [max_eq_right hle]; norm_num
      linarith
    have hev : f =ᶠ[𝓝 t] fun s ↦ (r₀ - (c / 2) * (s - t₀)) ^ 2 := by
      have hcont : Continuous (fun s ↦ r₀ - (c / 2) * (s - t₀)) := by fun_prop
      filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hlin_pos)] with s hs
      dsimp [f]; rw [max_eq_left (Set.mem_Ioi.mp hs).le]
    have h1 : HasDerivAt (fun s ↦ r₀ - (c / 2) * (s - t₀)) (-(c / 2)) t := by
      simpa using (((hasDerivAt_id t).sub_const t₀).const_mul (c / 2)).const_sub r₀
    have h2 : HasDerivAt f (-c * (r₀ - (c / 2) * (t - t₀))) t :=
      ((h1.pow 2).congr_deriv (by ring)).congr_of_eventuallyEq hev
    rw [h2.deriv, hf_sqrt t, max_eq_left hlin_pos.le]
  have hstrict_pos : ∀ t, t₀ ≤ t → t < t₀ + 2 * Real.sqrt (f t₀) / c → 0 < f t := by
    intro t _ hlt
    rw [hf_t₀] at hlt
    have hlin_pos : 0 < r₀ - (c / 2) * (t - t₀) := (hlin_iff t).mp hlt
    dsimp [f]; rw [max_eq_left hlin_pos.le]
    exact sq_pos_of_pos hlin_pos
  have hvanish : ∀ t ≥ t₀ + 2 * Real.sqrt (f t₀) / c, f t = 0 := by
    intro t ht
    rw [hf_t₀] at ht
    have hlin_le : r₀ - (c / 2) * (t - t₀) ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact ht.not_gt ((hlin_iff t).mpr hpos)
    dsimp [f]; rw [max_eq_right hlin_le]; norm_num
  exact ⟨hf_cont.continuousOn, fun t _ ↦ sq_nonneg _, hf_ac, hderiv_eq,
    fun t _ ↦ by rw [hf_sqrt, hf_t₀], hvanish, hstrict_pos⟩

/-- **Nontrivial `[Nontrivial]` finite-time sliding-mode differential inclusion witness**: on any
nontrivial real Hilbert space `H`, the Filippov radial sliding-mode inclusion
`ℱ () t x = {y | ‖x‖ • y = -x ∧ ‖y‖ ≤ 1}` is uniformly globally finite-time attractive and
uniformly globally asymptotically stable from `t₀`, and admits a nontrivial global solution starting
from `γ t₀ ≠ 0`. -/
theorem uniformGlobalFiniteTimeAttractive_sliding_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] (t₀ : ℝ) :
    let ℱ : Unit → ℝ → H → Set H := fun _ _ x ↦ {y : H | ‖x‖ • y = -x ∧ ‖y‖ ≤ 1}
    IsUniformGlobalFiniteTimeAttractiveFrom ℱ t₀ ∧ IsUniformGlobalAsympStableFrom ℱ t₀ ∧
      ∃ γ : ℝ → H, γ t₀ ≠ 0 ∧ IsNonautDiffInclusionSolFrom (ℱ ()) t₀ γ := by
  intro ℱ
  let V : H → ℝ := fun x ↦ ‖x‖ ^ 2
  have hsq_k : IsClassKInf (fun r : ℝ ↦ r ^ 2) := isClassKInf_pow two_ne_zero
  have hV_dissip : ∀ (γ : ℝ → H), IsNonautDiffInclusionSolFrom (ℱ ()) t₀ γ →
      (∀ T > t₀, IsAbsolutelyContinuousOn (V ∘ γ) t₀ T) ∧
      (∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
        0 < V (γ t) → deriv (V ∘ γ) t ≤ -2 * Real.sqrt (V (γ t))) := by
    intro γ hγ
    refine ⟨fun T hT ↦ ?_, fun T hT ↦ ?_⟩
    · have heq : V ∘ γ = fun t ↦ 2 * ((1 / 2 : ℝ) * ‖γ t‖ ^ 2) := by
        ext t; simp [V]
      rw [heq]
      exact isAbsolutelyContinuousOn_smul 2
        (isAbsolutelyContinuousOn_half_norm_sq hT.le (hγ.isAbsolutelyContinuousOn hT.le))
    · have hac := hγ.isAbsolutelyContinuousOn hT.le
      filter_upwards [hγ.ae_hasDerivAt_mem hT.le, ae_deriv_norm_sq hT.le hac] with
        t hmem hdnorm hpos
      obtain ⟨_, hmem_F⟩ := hmem
      have hne : γ t ≠ 0 := by
        intro h0
        simp [V, h0] at hpos
      have hnorm_pos : 0 < ‖γ t‖ := norm_pos_iff.mpr hne
      have hsmul_eq : ‖γ t‖ • deriv γ t = -(γ t) := hmem_F.1
      have hinner_eq : ‖γ t‖ * inner ℝ (γ t) (deriv γ t) = -(‖γ t‖ ^ 2) := by
        have h1 := congrArg (fun z : H ↦ inner ℝ (γ t) z) hsmul_eq
        simpa [real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq] using h1
      have hinner_val : inner ℝ (γ t) (deriv γ t) = -‖γ t‖ := by
        apply mul_left_cancel₀ hnorm_pos.ne'
        linarith
      have hcalc : deriv (V ∘ γ) t = -2 * ‖γ t‖ := by
        change deriv (fun s ↦ ‖γ s‖ ^ 2) t = -2 * ‖γ t‖
        rw [hdnorm, hinner_val]
        ring
      have hsqrt_eq : Real.sqrt (V (γ t)) = ‖γ t‖ := Real.sqrt_sq (norm_nonneg _)
      rw [hcalc, hsqrt_eq]
  have hV_anti : ∀ (i : Unit) (γ : ℝ → H), IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ →
      AntitoneOn (V ∘ γ) (Set.Ici t₀) := fun _ γ hγ ↦ by
    obtain ⟨hV_ac, hV_dec⟩ := hV_dissip γ hγ
    exact antitoneOn_of_ac_deriv_nonpos_on_pos
      ((continuous_norm.pow 2).comp_continuousOn hγ.1)
      (fun _ _ ↦ sq_nonneg _) hV_ac fun T hT ↦ by
        filter_upwards [hV_dec T hT] with t hdt hpos
        exact (hdt hpos).trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hft_V_spec : ∀ R > (0 : ℝ), ∀ (i : Unit) (γ : ℝ → H),
      IsNonautDiffInclusionSolFrom (ℱ i) t₀ γ → ‖γ t₀‖ ≤ R →
        ∀ t ≥ t₀ + R, V (γ t) = 0 := by
    intro R _ _ γ hγ hinit t ht
    obtain ⟨hV_ac, hV_dec⟩ := hV_dissip γ hγ
    have heq0 := (eq_zero_of_ac_sqrt_dissipation ((continuous_norm.pow 2).comp_continuousOn hγ.1)
      (fun _ _ ↦ sq_nonneg _) hV_ac (by norm_num : (0 : ℝ) < 2) hV_dec).2
    have hbound_t : t₀ + 2 * Real.sqrt ((V ∘ γ) t₀) / 2 ≤ t := by
      change t₀ + 2 * Real.sqrt (‖γ t₀‖ ^ 2) / 2 ≤ t
      rw [Real.sqrt_sq (norm_nonneg _)]
      linarith
    exact heq0 t hbound_t
  have hft : IsUniformGlobalFiniteTimeAttractiveFrom ℱ t₀ :=
    isUniformGlobalFiniteTimeAttractiveFrom_of_lyapunov hsq_k.isClassK
      (fun x ↦ by simp [V]) fun R hR ↦ ⟨R, hR.le, hft_V_spec R hR⟩
  have hgas : IsUniformGlobalAsympStableFrom ℱ t₀ :=
    isUniformGlobalAsympStableFrom_of_lyapunov hsq_k hsq_k (fun x ↦ by simp [V]) hV_anti
      fun R hR ε hε ↦ ⟨R, hR.le, fun i γ hγ hinit t ht ↦ by
        rw [hft_V_spec R hR i γ hγ hinit t ht]; exact hε⟩
  refine ⟨hft, hgas, ?_⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let r₀ : ℝ := ‖x₀‖
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr hx₀
  let φ : ℝ → ℝ := fun t ↦ max (r₀ - (t - t₀)) 0 / r₀
  let γ : ℝ → H := fun t ↦ φ t • x₀
  let w : ℝ → ℝ := fun s ↦ if s < t₀ + r₀ then -(r₀⁻¹) else 0
  have hγ_t₀ : γ t₀ ≠ 0 := by
    have hφ0 : φ t₀ = 1 := by simp [φ, hr₀.le, div_self hr₀.ne']
    simpa [γ, hφ0] using hx₀
  have hγ_cont : Continuous γ := by fun_prop
  refine ⟨γ, hγ_t₀, hγ_cont.continuousOn, fun T hT ↦ ?_⟩
  have hw_int : IntervalIntegrable w volume t₀ T := by
    have hw_meas : AEStronglyMeasurable w (volume.restrict (Set.uIoc t₀ T)) :=
      (stronglyMeasurable_const.ite measurableSet_Iio stronglyMeasurable_const).aestronglyMeasurable
    refine (intervalIntegrable_const (c := r₀⁻¹)).mono_fun hw_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s _
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
    by_cases hs : s < t₀ + r₀
    · simp [w, hs, abs_of_pos hr₀]
    · simp [w, hs, inv_nonneg.mpr hr₀.le]
  have hv_int : IntervalIntegrable (fun s ↦ w s • x₀) volume t₀ T :=
    ⟨hw_int.1.smul_const x₀, hw_int.2.smul_const x₀⟩
  refine ⟨fun s ↦ w s • x₀, hv_int, fun t ht ↦ ?_, ?_⟩
  · have hint_smul : ∫ s in t₀..t, w s • x₀ = (∫ s in t₀..t, w s) • x₀ :=
      intervalIntegral.integral_smul_const w x₀
    have hint_w : 1 + ∫ s in t₀..t, w s = φ t := by
      by_cases hle : t ≤ t₀ + r₀
      · have hcongr : ∫ s in t₀..t, w s = ∫ _s in t₀..t, -(r₀⁻¹) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [show ∀ᵐ s : ℝ, s ≠ t₀ + r₀ by simp [ae_iff, measure_singleton]]
            with s hsne hsmem
          rw [Set.uIoc_of_le ht.1] at hsmem
          exact ite_eq_left (lt_of_le_of_ne (hsmem.2.trans hle) hsne)
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
        have hpos : 0 ≤ r₀ - (t - t₀) := by linarith
        dsimp [φ]; rw [max_eq_left hpos]; field_simp [hr₀.ne']; ring
      · push Not at hle
        have hsub1 : Set.uIcc t₀ (t₀ + r₀) ⊆ Set.uIcc t₀ T := by
          rw [Set.uIcc_of_le (by linarith : t₀ ≤ t₀ + r₀), Set.uIcc_of_le hT.le]
          exact Set.Icc_subset_Icc_right (hle.le.trans ht.2)
        have hsub2 : Set.uIcc (t₀ + r₀) t ⊆ Set.uIcc t₀ T := by
          rw [Set.uIcc_of_le hle.le, Set.uIcc_of_le hT.le]
          exact Set.Icc_subset_Icc (by linarith) ht.2
        have hint1 : ∫ s in t₀..(t₀ + r₀), w s = -1 := by
          have hcongr : ∫ s in t₀..(t₀ + r₀), w s = ∫ _s in t₀..(t₀ + r₀), -(r₀⁻¹) := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [show ∀ᵐ s : ℝ, s ≠ t₀ + r₀ by simp [ae_iff, measure_singleton]]
              with s hsne hsmem
            rw [Set.uIoc_of_le (by linarith : t₀ ≤ t₀ + r₀)] at hsmem
            exact ite_eq_left (lt_of_le_of_ne hsmem.2 hsne)
          rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
          field_simp [hr₀.ne']
        have hint2 : ∫ s in (t₀ + r₀)..t, w s = 0 := by
          rw [← intervalIntegral.integral_zero (a := t₀ + r₀) (b := t)]
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with s hsmem
          rw [Set.uIoc_of_le hle.le] at hsmem
          exact ite_eq_right (not_lt.mpr hsmem.1.le)
        rw [← intervalIntegral.integral_add_adjacent_intervals (hw_int.mono_set hsub1)
          (hw_int.mono_set hsub2), hint1, hint2]
        have hneg : r₀ - (t - t₀) ≤ 0 := by linarith
        dsimp [φ]; rw [max_eq_right hneg]; ring
    have hγt₀_eq : γ t₀ = (1 : ℝ) • x₀ := by
      have hφ0 : φ t₀ = 1 := by simp [φ, hr₀.le, div_self hr₀.ne']
      simp [γ, hφ0]
    rw [hint_smul, hγt₀_eq, ← add_smul, hint_w]
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ t₀ + r₀ by simp [ae_iff, measure_singleton]] with s hsne _
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · have hφ_pos : 0 < φ s := by
        dsimp [φ]; rw [max_eq_left (by linarith : 0 ≤ r₀ - (s - t₀))]
        exact div_pos (by linarith) hr₀
      have hnorm : ‖γ s‖ = φ s * r₀ := by
        rw [show γ s = φ s • x₀ from rfl, norm_smul, Real.norm_of_nonneg hφ_pos.le]
      simp only [ℱ, Set.mem_ofPred_eq, w, ite_eq_left hlt]
      refine ⟨?_, ?_⟩
      · rw [hnorm, smul_smul, show -(φ s • x₀) = (-φ s) • x₀ by rw [neg_smul]]
        congr 1
        field_simp [hr₀.ne']
      · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hr₀)]
        change r₀⁻¹ * r₀ ≤ 1
        rw [inv_mul_cancel₀ hr₀.ne']
    · have hφ0 : φ s = 0 := by
        dsimp [φ]; rw [max_eq_right (by linarith : r₀ - (s - t₀) ≤ 0), zero_div]
      have hγ0 : γ s = 0 := by simp [γ, hφ0]
      simp [ℱ, w, ite_eq_right (not_lt.mpr hgt.le), hγ0]

/-- **Sharpness counterexample for zero dissipation rate**: `f t = Real.exp (-(t - t₀))` is
smooth, nonnegative, absolutely continuous on every `[t₀, T]`, satisfies `deriv f t ≤ 0 * √(f t)`
everywhere, and decays to `0` as `t → +∞`, yet stays strictly positive for all `t : ℝ` and never
vanishes in finite time. Thus `0 < c` in `ODE.eq_zero_of_ac_sqrt_dissipation` cannot be relaxed
to `c = 0`. -/
theorem not_finiteTime_when_zero_rate (t₀ : ℝ) :
    let f : ℝ → ℝ := fun t ↦ Real.exp (-(t - t₀))
    ContinuousOn f (Set.Ici t₀) ∧
      (∀ t ≥ t₀, 0 ≤ f t) ∧
      (∀ T > t₀, IsAbsolutelyContinuousOn f t₀ T) ∧
      (∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
        0 < f t → deriv f t ≤ -(0 : ℝ) * Real.sqrt (f t)) ∧
      Tendsto f atTop (𝓝 0) ∧
      (∀ t : ℝ, 0 < f t) ∧
      ¬ (∃ T ≥ (0 : ℝ), ∀ t ≥ t₀ + T, f t = 0) := by
  intro f
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (-f s) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u - t₀)) (-1) s :=
      ((hasDerivAt_id s).sub_const t₀).neg.congr_deriv (by ring)
    simpa [f, mul_comm] using h1.exp
  have hf_cont : Continuous f := by fun_prop
  have hf_ac : ∀ T > t₀, IsAbsolutelyContinuousOn f t₀ T := fun T _ ↦
    ⟨fun s ↦ -f s, hf_cont.neg.intervalIntegrable t₀ T, fun t _ ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hf_deriv s)
        (hf_cont.neg.intervalIntegrable t₀ t)
      linarith⟩
  have hderiv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)),
      0 < f t → deriv f t ≤ -(0 : ℝ) * Real.sqrt (f t) := fun T _ ↦ by
    filter_upwards with t _
    rw [(hf_deriv t).deriv, neg_zero, zero_mul, neg_nonpos]
    exact (Real.exp_pos _).le
  have hlim : Tendsto f atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -(t - t₀)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
    exact Real.tendsto_exp_atBot.comp harg
  refine ⟨hf_cont.continuousOn, fun t _ ↦ (Real.exp_pos _).le, hf_ac, hderiv, hlim,
    fun t ↦ Real.exp_pos _, ?_⟩
  rintro ⟨T, _, hT⟩
  exact (Real.exp_pos _).ne' (hT (t₀ + T) le_rfl)

/-- **Nontrivial `[Nontrivial]` separation between uniform global asymptotic stability and
uniform global finite-time attractivity**: on any nontrivial real Banach space `E`, the linear
exponentially damped inclusion `ℱ () t x = {-x}` is uniformly class-$\mathcal{KL}$ stable and
uniformly globally asymptotically stable from `t₀`, yet is not uniformly globally finite-time
attractive. -/
theorem not_uniformGlobalFiniteTimeAttractive_linear_witness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] (t₀ : ℝ) :
    let ℱ : Unit → ℝ → E → Set E := fun _ _ x ↦ {-x}
    IsUniformClassKLStableFrom ℱ t₀ ∧ IsUniformGlobalAsympStableFrom ℱ t₀ ∧
      ¬ IsUniformGlobalFiniteTimeAttractiveFrom ℱ t₀ := by
  intro ℱ
  have hkl : IsUniformClassKLStableFrom ℱ t₀ := by
    refine ⟨fun r s ↦ 1 * r * Real.exp (-1 * s), isClassKL_mul_exp zero_lt_one zero_lt_one,
      fun _ γ hγ t ht ↦ ?_⟩
    have hc_cont : Continuous (fun _ : ℝ ↦ (1 : ℝ)) := continuous_const
    have hγ' : IsNonautDiffInclusionSolFrom (fun (_ : ℝ) (x : E) ↦ {-(1 : ℝ) • x}) t₀ γ := by
      convert hγ using 2
      ext x
      simp [ℱ]
    simpa only [one_mul, neg_mul, mul_comm (Real.exp _)] using
      norm_le_exp_neg_of_damped_sol hc_cont (fun _ ↦ le_rfl) hγ' ht
  refine ⟨hkl, hkl.isUniformGlobalAsympStableFrom, fun hft ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hnorm : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  obtain ⟨T, _, hT⟩ := hft ‖x₀‖ hnorm
  let γ : ℝ → E := fun t ↦ Real.exp (-(t - t₀)) • x₀
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (-γ s) s := fun s ↦ by
    have h1 : HasDerivAt (fun u ↦ Real.exp (-(u - t₀))) (-Real.exp (-(s - t₀))) s := by
      have h2 : HasDerivAt (fun u : ℝ ↦ -(u - t₀)) (-1) s :=
        ((hasDerivAt_id s).sub_const t₀).neg.congr_deriv (by ring)
      simpa [mul_comm] using h2.exp
    simpa [γ, neg_smul] using h1.smul_const x₀
  have hγ_cont : Continuous γ :=
    (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).smul continuous_const
  have hsol : IsNonautDiffInclusionSolFrom (ℱ ()) t₀ γ :=
    ⟨hγ_cont.continuousOn, fun U _ ↦ ⟨fun s ↦ -γ s, hγ_cont.neg.intervalIntegrable t₀ U,
      fun t _ ↦ by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hγ_deriv s)
          (hγ_cont.neg.intervalIntegrable t₀ t)
        rw [hftc, add_sub_cancel],
      Eventually.of_forall fun _ ↦ Set.mem_singleton_iff.mpr rfl⟩⟩
  have h0 := hT () γ hsol (by simp [γ]) (t₀ + T) le_rfl
  have hne : γ (t₀ + T) ≠ 0 := smul_ne_zero (Real.exp_pos _).ne' hx₀
  exact hne h0

/-- **Parametric equality witness for the $3/2$-power Young inequality**: for every `c ≥ 0`,
taking `a = c ^ 2` and `b = c` achieves exact equality in `ODE.three_halves_young_le`. -/
theorem three_halves_young_eq_witness {c : ℝ} (hc : 0 ≤ c) :
    c ^ 2 * c = (2 / 3 : ℝ) * (c ^ 2) ^ (3 / 2 : ℝ) + (1 / 3 : ℝ) * c ^ 3 := by
  have h1 : (c ^ 2) ^ (3 / 2 : ℝ) = c ^ 3 := by
    rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc]
    norm_num
  rw [h1]
  ring

end Witnesses

end ODE
