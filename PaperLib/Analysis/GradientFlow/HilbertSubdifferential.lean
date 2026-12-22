/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import TauCeti.Analysis.GradientFlow.GeodesicConvex
public import TauCeti.MeasureTheory.Function.MetricDerivative.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.GradientFlow.MoreauYosida.Convex
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Hilbert Subdifferential Calculus, Minimal-Norm Selection, and Slope Identity

On a real inner product or Hilbert space `H`, metric gradient-flow concepts of descending slope and
`λ`-geodesic convexity admit an exact linear-functional-analytic dictionary in terms of `λ`-shifted
subdifferentials, minimal-norm projections onto closed convex subdifferential fibers, and Yosida
approximations.

## Main declarations

* `TauCeti.strongSubdifferential`: the `λ`-subdifferential `∂_λ φ(x)` on a real inner product space.
* `TauCeti.minimalSubgradient`: the minimal-norm `λ`-subgradient `∂_λ^∘ φ(x)` (`0` when empty).
* `TauCeti.IsSubdifferentialGradientCurve`: strong subdifferential gradient trajectory of `(φ, λ)`.
* `TauCeti.mem_strongSubdifferential_iff_mem_subdifferential_sub`,
  `TauCeti.isClosed_strongSubdifferential`, `TauCeti.convex_strongSubdifferential`,
  `TauCeti.lam_mul_norm_sub_sq_le_inner_of_mem_strongSubdifferential`,
  `TauCeti.existsUnique_minimal_norm_strongSubdifferential`, and
  `TauCeti.eq_minimalSubgradient_iff`: quadratic shift equivalence, `λ`-monotonicity, and
  variational characterization of minimal-norm subgradients.
* `TauCeti.norm_yosida_le_norm_minimalSubgradient`,
  `TauCeti.norm_minimalSubgradient_sub_yosida_sq_le`, and
  `TauCeti.tendsto_smul_sub_proximalMap_minimalSubgradient`: strong Yosida convergence to the
  minimal-norm subgradient as `τ ↓ 0`.
* `TauCeti.descendingSlope_le_of_mem_strongSubdifferential`,
  `TauCeti.geodesicallyConvex_iff_convex_epigraph_sub`,
  `TauCeti.smul_sub_mem_strongSubdifferential_of_mem_moreauYosidaResolvent`,
  `TauCeti.descendingSlope_ne_top_iff_strongSubdifferential_nonempty`,
  `TauCeti.descendingSlope_eq_ofReal_norm_minimalSubgradient`, and
  `TauCeti.norm_minimalSubgradient_eq_iInf`: exact slope–subdifferential identity and shifted
  proximal resolvent characterization.
* `TauCeti.mem_strongSubdifferential_half_sq_iff`, `TauCeti.minimalSubgradient_half_sq`,
  `TauCeti.isSubdifferentialGradientCurve_exp_neg`, and
  `TauCeti.not_isSubdifferentialGradientCurve_const`: non-vacuity and separating witnesses on `ℝ`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Real
open scoped ENNReal NNReal RealInnerProductSpace Interval

namespace TauCeti

/-! ### `λ`-subdifferentials, minimal-norm subgradients, and strong gradient trajectories -/

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {lam : ℝ} {φ : H → EReal} {x v : H} {u : ℝ → H}

/-- The *`λ`-subdifferential* `∂_λ φ(x)` of an extended-real energy `φ : H → EReal` at `x : H` on a
real inner product space: the set of `v : H` such that `φ x` is finite and
`φ x + ⟪v, y - x⟫ + (λ / 2) ‖y - x‖ ^ 2 ≤ φ y` for every `y : H`. -/
def strongSubdifferential (lam : ℝ) (φ : H → EReal) (x : H) : Set H :=
  {v : H | φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧
    ∀ y : H, φ x + ((⟪v, y - x⟫ + lam / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ φ y}

/-- Defining set-builder expression for `strongSubdifferential`. -/
theorem strongSubdifferential_def (lam : ℝ) (φ : H → EReal) (x : H) :
    strongSubdifferential lam φ x =
      {v : H | φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧
        ∀ y : H, φ x + ((⟪v, y - x⟫ + lam / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ φ y} := (rfl)

/-- Membership characterization of `strongSubdifferential`. -/
@[simp, grind =]
theorem mem_strongSubdifferential_iff :
    v ∈ strongSubdifferential lam φ x ↔
      φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧
        ∀ y : H, φ x + ((⟪v, y - x⟫ + lam / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ φ y :=
  Iff.rfl

/-- At `λ = 0`, `strongSubdifferential 0 φ x` coincides with the convex subdifferential
`subdifferential (innerₗ H) φ x`. -/
@[simp, grind =]
theorem strongSubdifferential_zero (φ : H → EReal) (x : H) :
    strongSubdifferential 0 φ x = subdifferential (innerₗ H) φ x := by
  ext v
  simp only [mem_strongSubdifferential_iff, mem_subdifferential_iff, innerₗ_apply_apply,
    zero_div, zero_mul, add_zero]
  simp_rw [real_inner_comm v]

/-- If `v ∈ strongSubdifferential lam φ x`, then `φ x ≠ ⊥`. -/
theorem ne_bot_of_mem_strongSubdifferential (h : v ∈ strongSubdifferential lam φ x) : φ x ≠ ⊥ :=
  h.1

/-- If `v ∈ strongSubdifferential lam φ x`, then `φ x ≠ ⊤`. -/
theorem ne_top_of_mem_strongSubdifferential (h : v ∈ strongSubdifferential lam φ x) : φ x ≠ ⊤ :=
  h.2.1

/-- If `strongSubdifferential lam φ x` is nonempty at `x`, then `φ y ≠ ⊥` for every `y : H`. -/
theorem apply_ne_bot_of_mem_strongSubdifferential (h : v ∈ strongSubdifferential lam φ x)
    (y : H) : φ y ≠ ⊥ := by
  intro hy
  have hle := h.2.2 y
  rw [hy, le_bot_iff, EReal.add_eq_bot_iff] at hle
  exact hle.elim h.1 (EReal.coe_ne_bot _)

/-- Real-valued `λ`-subgradient inequality when `φ y ≠ ⊤`. -/
theorem toReal_add_le_toReal_of_mem_strongSubdifferential
    (h : v ∈ strongSubdifferential lam φ x) {y : H} (hy : φ y ≠ ⊤) :
    (φ x).toReal + ⟪v, y - x⟫ + lam / 2 * ‖y - x‖ ^ 2 ≤ (φ y).toReal := by
  have hyb := apply_ne_bot_of_mem_strongSubdifferential h y
  have hle := h.2.2 y
  rw [← EReal.coe_toReal h.2.1 h.1, ← EReal.coe_toReal hy hyb, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle
  linarith

/-- The *minimal-norm `λ`-subgradient* `∂_λ^∘ φ(x) : H`, choosing an element of minimal norm in
`strongSubdifferential lam φ x` when one exists (which holds whenever the set is nonempty and `H` is
complete) and returning `0` otherwise. -/
def minimalSubgradient (lam : ℝ) (φ : H → EReal) (x : H) : H := by
  classical exact if h : ∃ w ∈ strongSubdifferential lam φ x,
      ∀ v ∈ strongSubdifferential lam φ x, ‖w‖ ≤ ‖v‖ then h.choose else 0

/-- Defining `dite` formula for `minimalSubgradient`. -/
theorem minimalSubgradient_def (lam : ℝ) (φ : H → EReal) (x : H) :
    minimalSubgradient lam φ x =
      @dite H (∃ w ∈ strongSubdifferential lam φ x,
        ∀ v ∈ strongSubdifferential lam φ x, ‖w‖ ≤ ‖v‖)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := (rfl)

/-- When `strongSubdifferential lam φ x = ∅`, `minimalSubgradient lam φ x = 0`. -/
@[simp, grind =]
theorem minimalSubgradient_of_empty (h : strongSubdifferential lam φ x = ∅) :
    minimalSubgradient lam φ x = 0 := by
  rw [minimalSubgradient_def]
  simp [h]

/-- A curve `u : ℝ → H` is a *strong subdifferential gradient trajectory* of `(φ, λ)` if it is
continuous on `[0, +∞)`, locally absolutely continuous on `(0, +∞)`, has finite energy `φ (u t)`
for all `t > 0`, and for Lebesgue-almost every `t > 0` admits a strong derivative `v` with
`-v ∈ strongSubdifferential lam φ (u t)`. -/
def IsSubdifferentialGradientCurve (lam : ℝ) (φ : H → EReal) (u : ℝ → H) : Prop :=
  ContinuousOn u (Ici 0) ∧
    (∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval u a b) ∧
    (∀ ⦃t : ℝ⦄, 0 < t → φ (u t) ≠ ⊤ ∧ φ (u t) ≠ ⊥) ∧
    (∀ᵐ t : ℝ, 0 < t → ∃ v : H, HasDerivAt u v t ∧ -v ∈ strongSubdifferential lam φ (u t))

/-- Defining conjunction for `IsSubdifferentialGradientCurve`. -/
theorem isSubdifferentialGradientCurve_def (lam : ℝ) (φ : H → EReal) (u : ℝ → H) :
    IsSubdifferentialGradientCurve lam φ u ↔
      ContinuousOn u (Ici 0) ∧
        (∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval u a b) ∧
        (∀ ⦃t : ℝ⦄, 0 < t → φ (u t) ≠ ⊤ ∧ φ (u t) ≠ ⊥) ∧
        (∀ᵐ t : ℝ, 0 < t → ∃ v : H, HasDerivAt u v t ∧ -v ∈ strongSubdifferential lam φ (u t)) :=
  Iff.rfl

/-- Simplification equivalence for `IsSubdifferentialGradientCurve`. -/
@[simp, grind =]
theorem isSubdifferentialGradientCurve_iff :
    IsSubdifferentialGradientCurve lam φ u ↔
      ContinuousOn u (Ici 0) ∧
        (∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval u a b) ∧
        (∀ ⦃t : ℝ⦄, 0 < t → φ (u t) ≠ ⊤ ∧ φ (u t) ≠ ⊥) ∧
        (∀ᵐ t : ℝ, 0 < t → ∃ v : H, HasDerivAt u v t ∧ -v ∈ strongSubdifferential lam φ (u t)) :=
  Iff.rfl

/-- Characterization of `IsSubdifferentialGradientCurve` using `DifferentiableAt ℝ u t` and
`-deriv u t ∈ strongSubdifferential lam φ (u t)`. -/
theorem isSubdifferentialGradientCurve_iff_differentiableAt :
    IsSubdifferentialGradientCurve lam φ u ↔
      ContinuousOn u (Ici 0) ∧
        (∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval u a b) ∧
        (∀ ⦃t : ℝ⦄, 0 < t → φ (u t) ≠ ⊤ ∧ φ (u t) ≠ ⊥) ∧
        (∀ᵐ t : ℝ, 0 < t →
          DifferentiableAt ℝ u t ∧ -deriv u t ∈ strongSubdifferential lam φ (u t)) := by
  rw [isSubdifferentialGradientCurve_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    eventually_congr (Eventually.of_forall fun t ↦ imp_congr_right fun _ ↦ ?_)
  constructor
  · rintro ⟨v, hv, hmem⟩
    exact ⟨hv.differentiableAt, hv.deriv.symm ▸ hmem⟩
  · rintro ⟨hd, hmem⟩
    exact ⟨deriv u t, hd.hasDerivAt, hmem⟩

end Defs

/-! ### Quadratic shift, `λ`-monotonicity, and minimal-norm projection -/

section ShiftAndProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {lam : ℝ} {φ : H → EReal} {x x₁ x₂ v v₁ v₂ w : H}

/-- **Quadratic shift equivalence.** Writing `φ̃_λ(z) = φ(z) - (λ / 2) ‖z‖ ^ 2`, one has
`v ∈ ∂_λ φ(x) ↔ v - λ • x ∈ ∂ φ̃_λ(x)`. -/
theorem mem_strongSubdifferential_iff_mem_subdifferential_sub :
    v ∈ strongSubdifferential lam φ x ↔
      v - lam • x ∈ subdifferential (innerₗ H)
        (fun z ↦ φ z - ((lam / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x := by
  rcases eq_or_ne (φ x) ⊥ with hbot | hbot
  · rw [mem_strongSubdifferential_iff, mem_subdifferential_iff]
    simp [hbot]
  rcases eq_or_ne (φ x) ⊤ with htop | htop
  · rw [mem_strongSubdifferential_iff, mem_subdifferential_iff, htop, EReal.top_sub_coe]
    simp
  obtain ⟨r, hr⟩ : ∃ r : ℝ, φ x = r := ⟨(φ x).toReal, (EReal.coe_toReal htop hbot).symm⟩
  rw [mem_strongSubdifferential_iff, mem_subdifferential_iff, hr, ← EReal.coe_sub]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
    innerₗ_apply_apply]
  refine forall_congr' fun y ↦ ?_
  have hid : r - lam / 2 * ‖x‖ ^ 2 + ⟪y - x, v - lam • x⟫ =
      r + (⟪v, y - x⟫ + lam / 2 * ‖y - x‖ ^ 2) - lam / 2 * ‖y‖ ^ 2 := by
    rw [inner_sub_right, real_inner_smul_right, inner_sub_left y x x, real_inner_self_eq_norm_sq,
      real_inner_comm (y - x) v, norm_sub_sq_real]
    ring
  have h1 : (r : EReal) + ((⟪v, y - x⟫ + lam / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) =
      ((r + (⟪v, y - x⟫ + lam / 2 * ‖y - x‖ ^ 2) : ℝ) : EReal) := (EReal.coe_add _ _).symm
  have h2 : ((r - lam / 2 * ‖x‖ ^ 2 : ℝ) : EReal) + (⟪y - x, v - lam • x⟫ : EReal) =
      (((r - lam / 2 * ‖x‖ ^ 2) + ⟪y - x, v - lam • x⟫ : ℝ) : EReal) := (EReal.coe_add _ _).symm
  rw [h1, h2]
  induction φ y using EReal.rec with
  | bot =>
    rw [EReal.bot_sub, le_bot_iff, le_bot_iff]
    simp only [EReal.coe_ne_bot]
  | top =>
    rw [EReal.top_sub_coe]
    simp only [le_top]
  | coe s =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

/-- The `λ`-subdifferential `strongSubdifferential lam φ x` is closed in `H`. -/
theorem isClosed_strongSubdifferential (lam : ℝ) (φ : H → EReal) (x : H) :
    IsClosed (strongSubdifferential lam φ x) := by
  have heq : strongSubdifferential lam φ x =
      (fun v : H ↦ v - lam • x) ⁻¹'
        subdifferential (innerₗ H) (fun z ↦ φ z - ((lam / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x := by
    ext v; exact mem_strongSubdifferential_iff_mem_subdifferential_sub
  rw [heq]
  have hB : ∀ z : H, Continuous (innerₗ H z) := fun z ↦ by
    change Continuous fun y : H ↦ ⟪z, y⟫
    exact continuous_const.inner continuous_id
  exact (isClosed_subdifferential (innerₗ H) hB _ x).preimage
    (continuous_id.sub continuous_const)

/-- The `λ`-subdifferential `strongSubdifferential lam φ x` is convex in `H`. -/
theorem convex_strongSubdifferential (lam : ℝ) (φ : H → EReal) (x : H) :
    Convex ℝ (strongSubdifferential lam φ x) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rw [mem_strongSubdifferential_iff_mem_subdifferential_sub] at hv₁ hv₂ ⊢
  have hlin : (a • v₁ + b • v₂) - lam • x = a • (v₁ - lam • x) + b • (v₂ - lam • x) := by
    calc (a • v₁ + b • v₂) - lam • x
        = (a • v₁ + b • v₂) - (a + b) • (lam • x) := by rw [hab, one_smul]
      _ = a • (v₁ - lam • x) + b • (v₂ - lam • x) := by module
  rw [hlin]
  exact convex_subdifferential (innerₗ H) _ x hv₁ hv₂ ha hb hab

/-- **`λ`-monotonicity of `strongSubdifferential`.** If `v₁ ∈ ∂_λ φ(x₁)` and `v₂ ∈ ∂_λ φ(x₂)`, then
`λ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪v₁ - v₂, x₁ - x₂⟫`. -/
theorem lam_mul_norm_sub_sq_le_inner_of_mem_strongSubdifferential
    (h₁ : v₁ ∈ strongSubdifferential lam φ x₁) (h₂ : v₂ ∈ strongSubdifferential lam φ x₂) :
    lam * ‖x₁ - x₂‖ ^ 2 ≤ ⟪v₁ - v₂, x₁ - x₂⟫ := by
  have e₁ := toReal_add_le_toReal_of_mem_strongSubdifferential h₁ h₂.2.1
  have e₂ := toReal_add_le_toReal_of_mem_strongSubdifferential h₂ h₁.2.1
  have hin : ⟪v₁, x₂ - x₁⟫ + ⟪v₂, x₁ - x₂⟫ = -⟪v₁ - v₂, x₁ - x₂⟫ := by
    rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right, inner_sub_left]
    ring
  rw [norm_sub_rev x₂ x₁] at e₁
  linarith

section CompleteSpace

variable [CompleteSpace H]

/-- **Existence and uniqueness of the minimal-norm `λ`-subgradient.** On a Hilbert space `H`, if
`strongSubdifferential lam φ x` is nonempty, there is a unique `w ∈ strongSubdifferential lam φ x`
minimizing `‖v‖` over `v ∈ strongSubdifferential lam φ x`. -/
theorem existsUnique_minimal_norm_strongSubdifferential
    (hne : (strongSubdifferential lam φ x).Nonempty) :
    ∃! w : H, w ∈ strongSubdifferential lam φ x ∧
      ∀ v ∈ strongSubdifferential lam φ x, ‖w‖ ≤ ‖v‖ := by
  set C := strongSubdifferential lam φ x
  have hC_closed : IsClosed C := isClosed_strongSubdifferential lam φ x
  have hC_conv : Convex ℝ C := convex_strongSubdifferential lam φ x
  obtain ⟨w₀, hw₀C, hw₀_eq⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hC_closed.isComplete hC_conv 0
  have hw₀_min : ∀ v ∈ C, ‖w₀‖ ≤ ‖v‖ := by
    intro v hv
    have hle : (⨅ z : C, ‖(0 : H) - z‖) ≤ ‖(0 : H) - ((⟨v, hv⟩ : C) : H)‖ :=
      ciInf_le ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨v, hv⟩ : C)
    simpa only [zero_sub, norm_neg] using hw₀_eq.le.trans hle
  have hw₀_char : ∀ v ∈ C, ‖w₀‖ ^ 2 ≤ ⟪w₀, v⟫ := by
    have hproj := (norm_eq_iInf_iff_real_inner_le_zero hC_conv hw₀C (u := 0)).1 hw₀_eq
    intro v hv
    have h0 := hproj v hv
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h0
    linarith
  refine ⟨w₀, ⟨hw₀C, hw₀_min⟩, ?_⟩
  rintro w₁ ⟨hw₁C, hw₁_min⟩
  have hle_norm : ‖w₁‖ ≤ ‖w₀‖ := hw₁_min w₀ hw₀C
  have hsq : ‖w₁ - w₀‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_comm w₀ w₁]
    nlinarith [hw₀_char w₁ hw₁C, norm_nonneg w₁, norm_nonneg w₀]
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (w₁ - w₀)])
    (norm_nonneg _)))

/-- When `strongSubdifferential lam φ x` is nonempty on a Hilbert space,
`minimalSubgradient lam φ x` belongs to `strongSubdifferential lam φ x`. -/
theorem minimalSubgradient_mem (hne : (strongSubdifferential lam φ x).Nonempty) :
    minimalSubgradient lam φ x ∈ strongSubdifferential lam φ x := by
  have hex : ∃ w ∈ strongSubdifferential lam φ x,
      ∀ v ∈ strongSubdifferential lam φ x, ‖w‖ ≤ ‖v‖ := by
    obtain ⟨w, ⟨hw, hmin⟩, -⟩ := existsUnique_minimal_norm_strongSubdifferential hne
    exact ⟨w, hw, hmin⟩
  rw [minimalSubgradient_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.1

/-- On a Hilbert space, `‖minimalSubgradient lam φ x‖ ≤ ‖v‖` for every
`v ∈ strongSubdifferential lam φ x`. -/
theorem norm_minimalSubgradient_le (hv : v ∈ strongSubdifferential lam φ x) :
    ‖minimalSubgradient lam φ x‖ ≤ ‖v‖ := by
  have hex : ∃ w ∈ strongSubdifferential lam φ x,
      ∀ z ∈ strongSubdifferential lam φ x, ‖w‖ ≤ ‖z‖ := by
    obtain ⟨w, ⟨hw, hmin⟩, -⟩ := existsUnique_minimal_norm_strongSubdifferential ⟨v, hv⟩
    exact ⟨w, hw, hmin⟩
  rw [minimalSubgradient_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.2 v hv

/-- **Variational characterization of `minimalSubgradient`.** When
`strongSubdifferential lam φ x` is nonempty on a Hilbert space,
`w = minimalSubgradient lam φ x` if and only if `w ∈ strongSubdifferential lam φ x` and
`‖w‖ ^ 2 ≤ ⟪w, v⟫` for all `v ∈ strongSubdifferential lam φ x`. -/
theorem eq_minimalSubgradient_iff (hne : (strongSubdifferential lam φ x).Nonempty) :
    w = minimalSubgradient lam φ x ↔
      w ∈ strongSubdifferential lam φ x ∧
        ∀ v ∈ strongSubdifferential lam φ x, ‖w‖ ^ 2 ≤ ⟪w, v⟫ := by
  set C := strongSubdifferential lam φ x
  have hC_conv : Convex ℝ C := convex_strongSubdifferential lam φ x
  constructor
  · rintro rfl
    set m := minimalSubgradient lam φ x
    have hmC : m ∈ C := minimalSubgradient_mem hne
    have h_iInf : ‖(0 : H) - m‖ = ⨅ z : C, ‖(0 : H) - z‖ := by
      let : Nonempty C := hne.to_subtype
      refine le_antisymm ?_ ?_
      · refine le_ciInf fun z ↦ ?_
        simpa only [zero_sub, norm_neg] using norm_minimalSubgradient_le z.property
      · exact ciInf_le ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨m, hmC⟩ : C)
    have hproj := (norm_eq_iInf_iff_real_inner_le_zero hC_conv hmC (u := 0)).1 h_iInf
    refine ⟨hmC, fun v hv ↦ ?_⟩
    have h0 := hproj v hv
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h0
    linarith
  · rintro ⟨hwC, hw_inner⟩
    obtain ⟨u, ⟨huC, hu_min⟩, hu_uniq⟩ := existsUnique_minimal_norm_strongSubdifferential hne
    have hw_min : ∀ v ∈ C, ‖w‖ ≤ ‖v‖ := fun v hv ↦ by
      by_cases hw0 : ‖w‖ = 0
      · rw [hw0]; exact norm_nonneg v
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        have hcs : ⟪w, v⟫ ≤ ‖w‖ * ‖v‖ := real_inner_le_norm w v
        exact le_of_mul_le_mul_left (by nlinarith [hw_inner v hv]) hw_pos
    have hwu : w = u := hu_uniq w ⟨hwC, hw_min⟩
    have hmu : minimalSubgradient lam φ x = u :=
      hu_uniq (minimalSubgradient lam φ x)
        ⟨minimalSubgradient_mem hne, fun v hv ↦ norm_minimalSubgradient_le hv⟩
    exact hwu.trans hmu.symm

end CompleteSpace

end ShiftAndProjection

/-! ### Strong Yosida convergence and exact slope–subdifferential identity -/

section YosidaAndSlope

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {lam : ℝ} {φ : H → EReal} {τ : ℝ≥0} {x v : H}

private theorem exists_weak_subseq_of_norm_le [CompleteSpace H] {v : ℕ → H} {R : ℝ}
    (hR : ∀ n, ‖v n‖ ≤ R) :
    ∃ (w : H) (k : ℕ → ℕ), StrictMono k ∧ ‖w‖ ≤ max R 0 ∧
      ∀ y : H, Tendsto (fun n ↦ ⟪v (k n), y⟫) atTop (𝓝 ⟪w, y⟫) := by
  have hK := isSeqCompact_toWeakSpace_of_isCompact
    (isCompact_toWeakSpace_closedBall (𝕜 := ℝ) (E := H)
      surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 (max R 0))
  obtain ⟨_, ⟨w, hw, rfl⟩, k, hk, hlim⟩ := hK (x := fun n ↦ toWeakSpace ℝ H (v n))
    fun n ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.2 ((hR n).trans (le_max_left R 0)))
  refine ⟨w, k, hk, mem_closedBall_zero_iff.1 hw, fun y ↦ ?_⟩
  have heval : Tendsto (fun n ↦ ⟪y, v (k n)⟫) atTop (𝓝 ⟪y, w⟫) :=
    ((LinearMap.IsWeak.continuous_eval (hB := WeakSpace.isWeak)
      (WeakSpace.pairing ℝ H) (innerSL ℝ y)).tendsto (toWeakSpace ℝ H w)).comp hlim
  simpa only [real_inner_comm y] using heval

private lemma mem_strongSubdifferential_of_weak_limit (hbot : ∀ z, φ z ≠ ⊥)
    (hlsc : LowerSemicontinuous φ) {p w : ℕ → H} {x₀ w_lim : H} {M : ℝ}
    (hp : Tendsto p atTop (𝓝 x₀)) (hM : ∀ n, ‖w n‖ ≤ M)
    (hw_mem : ∀ n, w n ∈ strongSubdifferential lam φ (p n))
    (hw_weak : ∀ y : H, Tendsto (fun n ↦ ⟪w n, y⟫) atTop (𝓝 ⟪w_lim, y⟫))
    (hx_top : φ x₀ ≠ ⊤) :
    w_lim ∈ strongSubdifferential lam φ x₀ := by
  refine ⟨hbot x₀, hx_top, fun y ↦ ?_⟩
  rcases eq_or_ne (φ y) ⊤ with hyt | hyt
  · exact hyt ▸ le_top
  rw [← EReal.coe_toReal hx_top (hbot x₀), ← EReal.coe_toReal hyt (hbot y), ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have hlim_in : Tendsto (fun n ↦ ⟪w n, y - p n⟫) atTop (𝓝 ⟪w_lim, y - x₀⟫) := by
    have hsplit (n : ℕ) : ⟪w n, y - p n⟫ = ⟪w n, y - x₀⟫ + ⟪w n, x₀ - p n⟫ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    simp_rw [hsplit]
    have hrem : Tendsto (fun n ↦ ⟪w n, x₀ - p n⟫) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ max M 0 * ‖x₀ - p n‖) (fun n ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm (w n) (x₀ - p n)).trans
          (mul_le_mul_of_nonneg_right ((hM n).trans (le_max_left M 0)) (norm_nonneg _))
      · have hp0 : Tendsto (fun n ↦ ‖x₀ - p n‖) atTop (𝓝 0) := by
          simpa [Function.comp_def, dist_comm, dist_eq_norm] using
            tendsto_iff_dist_tendsto_zero.1 hp
        simpa using hp0.const_mul (max M 0)
    simpa using (hw_weak (y - x₀)).add hrem
  have hlim_quad :
      Tendsto (fun n ↦ lam / 2 * ‖y - p n‖ ^ 2) atTop (𝓝 (lam / 2 * ‖y - x₀‖ ^ 2)) := by
    exact (((continuous_const.sub continuous_id).norm.pow 2).const_mul
      (lam / 2)).continuousAt.tendsto.comp hp
  by_contra! hgt
  set δ := (φ x₀).toReal + (⟪w_lim, y - x₀⟫ + lam / 2 * ‖y - x₀‖ ^ 2) - (φ y).toReal
  have hδ : 0 < δ := sub_pos.2 hgt
  have hφ_ev : ∀ᶠ n in atTop, (((φ x₀).toReal - δ / 3 : ℝ) : EReal) < φ (p n) := by
    refine hp.eventually ((hlsc.isOpen_preimage _).mem_nhds ?_)
    change (((φ x₀).toReal - δ / 3 : ℝ) : EReal) < φ x₀
    conv_rhs => rw [← EReal.coe_toReal hx_top (hbot x₀)]
    rw [EReal.coe_lt_coe_iff]; linarith
  have hin_ev : ∀ᶠ n in atTop,
      ⟪w_lim, y - x₀⟫ + lam / 2 * ‖y - x₀‖ ^ 2 - δ / 3 <
        ⟪w n, y - p n⟫ + lam / 2 * ‖y - p n‖ ^ 2 :=
    (hlim_in.add hlim_quad).eventually (lt_mem_nhds (by linarith))
  obtain ⟨n, hn_φ, hn_in⟩ := (hφ_ev.and hin_ev).exists
  have hp_top : φ (p n) ≠ ⊤ := (hw_mem n).2.1
  rw [← EReal.coe_toReal hp_top (hbot (p n)), EReal.coe_lt_coe_iff] at hn_φ
  have hsub := toReal_add_le_toReal_of_mem_strongSubdifferential (hw_mem n) hyt
  simp only [δ] at hδ hn_φ hn_in
  linarith

/-- **Yosida norm bound.** On a Hilbert space `H`, for proper lower semicontinuous `φ` with convex
real epigraph, `x` with `(subdifferential (innerₗ H) φ x).Nonempty`, and `0 < τ`, the Yosida
approximation `g_τ = (τ : ℝ)⁻¹ • (x - proximalMap φ τ x)` satisfies
`‖g_τ‖ ≤ ‖minimalSubgradient 0 φ x‖`. -/
theorem norm_yosida_le_norm_minimalSubgradient [CompleteSpace H] (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hx : (subdifferential (innerₗ H) φ x).Nonempty) (hτ : 0 < τ) :
    ‖(τ : ℝ)⁻¹ • (x - proximalMap φ τ x)‖ ≤ ‖minimalSubgradient 0 φ x‖ := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hx' : (strongSubdifferential 0 φ x).Nonempty := by rwa [strongSubdifferential_zero]
  set w := minimalSubgradient 0 φ x
  set g := (τ : ℝ)⁻¹ • (x - proximalMap φ τ x)
  have hw : w ∈ strongSubdifferential 0 φ x := minimalSubgradient_mem hx'
  have hg : g ∈ strongSubdifferential 0 φ (proximalMap φ τ x) := by
    rw [strongSubdifferential_zero]
    exact smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x
  have hmono := lam_mul_norm_sub_sq_le_inner_of_mem_strongSubdifferential hw hg
  rw [zero_mul] at hmono
  have hsc : 0 ≤ ⟪w - g, g⟫ := by
    have h1 : ⟪w - g, g⟫ = (τ : ℝ)⁻¹ * ⟪w - g, x - proximalMap φ τ x⟫ := by
      simp only [g, real_inner_smul_right]
    rw [h1]; exact mul_nonneg (inv_nonneg.2 hτ'.le) hmono
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hsc
  by_cases hg0 : ‖g‖ = 0
  · rw [hg0]; exact norm_nonneg w
  · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
    have hcs : ⟪w, g⟫ ≤ ‖w‖ * ‖g‖ := real_inner_le_norm w g
    exact le_of_mul_le_mul_right (by nlinarith) hg_pos

/-- **Pythagorean Yosida error bound.** Under the hypotheses of
`norm_yosida_le_norm_minimalSubgradient`,
`‖minimalSubgradient 0 φ x - g_τ‖ ^ 2 ≤ ‖minimalSubgradient 0 φ x‖ ^ 2 - ‖g_τ‖ ^ 2`. -/
theorem norm_minimalSubgradient_sub_yosida_sq_le [CompleteSpace H] (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hx : (subdifferential (innerₗ H) φ x).Nonempty) (hτ : 0 < τ) :
    ‖minimalSubgradient 0 φ x - (τ : ℝ)⁻¹ • (x - proximalMap φ τ x)‖ ^ 2 ≤
      ‖minimalSubgradient 0 φ x‖ ^ 2 - ‖(τ : ℝ)⁻¹ • (x - proximalMap φ τ x)‖ ^ 2 := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hx' : (strongSubdifferential 0 φ x).Nonempty := by rwa [strongSubdifferential_zero]
  set w := minimalSubgradient 0 φ x
  set g := (τ : ℝ)⁻¹ • (x - proximalMap φ τ x)
  have hw : w ∈ strongSubdifferential 0 φ x := minimalSubgradient_mem hx'
  have hg : g ∈ strongSubdifferential 0 φ (proximalMap φ τ x) := by
    rw [strongSubdifferential_zero]
    exact smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc hτ x
  have hmono := lam_mul_norm_sub_sq_le_inner_of_mem_strongSubdifferential hw hg
  rw [zero_mul] at hmono
  have hsc : 0 ≤ ⟪w - g, g⟫ := by
    have h1 : ⟪w - g, g⟫ = (τ : ℝ)⁻¹ * ⟪w - g, x - proximalMap φ τ x⟫ := by
      simp only [g, real_inner_smul_right]
    rw [h1]; exact mul_nonneg (inv_nonneg.2 hτ'.le) hmono
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hsc
  rw [norm_sub_sq_real]
  linarith

/-- **Strong Yosida convergence to the minimal-norm subgradient.** On a Hilbert space `H`, for
proper lower semicontinuous `φ` with convex real epigraph and `x` with
`(subdifferential (innerₗ H) φ x).Nonempty`,
`(τ : ℝ)⁻¹ • (x - proximalMap φ τ x) → minimalSubgradient 0 φ x` in norm as `τ ↓ 0`. -/
theorem tendsto_smul_sub_proximalMap_minimalSubgradient [CompleteSpace H] (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ)
    (hx : (subdifferential (innerₗ H) φ x).Nonempty) :
    Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ)⁻¹ • (x - proximalMap φ τ x)) (𝓝[>] 0)
      (𝓝 (minimalSubgradient 0 φ x)) := by
  have hx' : (strongSubdifferential 0 φ x).Nonempty := by rwa [strongSubdifferential_zero]
  set w := minimalSubgradient 0 φ x
  set g : ℝ≥0 → H := fun τ ↦ (τ : ℝ)⁻¹ • (x - proximalMap φ τ x)
  rw [Filter.tendsto_iff_seq_tendsto]
  intro τs hτs
  rw [tendsto_nhdsWithin_iff] at hτs
  obtain ⟨hτs_lim, hτs_ev⟩ := hτs
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hτs_ev
  suffices Tendsto (fun n ↦ g (τs (n + N₀))) atTop (𝓝 w) from
    (tendsto_add_atTop_iff_nat N₀).1 this
  set τs' : ℕ → ℝ≥0 := fun n ↦ τs (n + N₀)
  have hτs_pos' (n : ℕ) : 0 < τs' n := mem_Ioi.1 (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
  have hτs_lim' : Tendsto τs' atTop (𝓝 0) := hτs_lim.comp (tendsto_add_atTop_nat N₀)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hsub_ex : ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ n, ε ≤ dist (g (τs' (m n))) w := by
    choose m hm using fun N ↦ hfreq N
    refine ⟨fun n ↦ Nat.recOn n (m 0) fun _ prev ↦ m (prev + 1),
      strictMono_nat_of_lt_succ fun n ↦ (hm _).1, ?_⟩
    intro n; cases n with
    | zero => exact (hm 0).2
    | succ k => exact (hm _).2
  obtain ⟨m, hm_mono, hm_dist⟩ := hsub_ex
  set σ : ℕ → ℝ≥0 := fun n ↦ τs' (m n)
  have hσ_pos (n : ℕ) : 0 < σ n := hτs_pos' (m n)
  have hσ_lim : Tendsto (fun n ↦ (σ n : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp (hτs_lim'.comp hm_mono.tendsto_atTop)
  have hnorm_le (n : ℕ) : ‖g (σ n)‖ ≤ ‖w‖ :=
    norm_yosida_le_norm_minimalSubgradient hφ hconv hlsc hx (hσ_pos n)
  have hnorm_strict (n : ℕ) : ‖g (σ n)‖ ^ 2 ≤ ‖w‖ ^ 2 - ε ^ 2 := by
    have hpyth := norm_minimalSubgradient_sub_yosida_sq_le hφ hconv hlsc hx (hσ_pos n)
    have hd : ε ≤ ‖w - g (σ n)‖ := by
      simpa only [dist_comm, dist_eq_norm] using hm_dist n
    have hd2 : ε ^ 2 ≤ ‖w - g (σ n)‖ ^ 2 := pow_le_pow_left₀ hε.le hd 2
    linarith
  have hw_pos : 0 < ‖w‖ := by
    have h0 := hnorm_strict 0
    have he2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    by_contra! hw0
    have hw_z : ‖w‖ = 0 := le_antisymm hw0 (norm_nonneg w)
    rw [hw_z] at h0
    nlinarith [sq_nonneg ‖g (σ 0)‖]
  set R := √(‖w‖ ^ 2 - ε ^ 2)
  have hR_lt : R < ‖w‖ := by
    have hsub_nn : 0 ≤ ‖w‖ ^ 2 - ε ^ 2 := (sq_nonneg ‖g (σ 0)‖).trans (hnorm_strict 0)
    rw [← sqrt_sq (norm_nonneg w)]
    exact sqrt_lt_sqrt hsub_nn (by nlinarith [sq_pos_of_pos hε])
  have hgR (n : ℕ) : ‖g (σ n)‖ ≤ R := by
    rw [← sqrt_sq (norm_nonneg (g (σ n)))]
    exact sqrt_le_sqrt (hnorm_strict n)
  obtain ⟨g_star, k, hk_mono, hg_star_norm, hg_weak⟩ := exists_weak_subseq_of_norm_le hgR
  have hR_nn : 0 ≤ R := sqrt_nonneg _
  rw [max_eq_left hR_nn] at hg_star_norm
  have hp_lim : Tendsto (fun n ↦ proximalMap φ (σ (k n)) x) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
      simpa using (hσ_lim.comp hk_mono.tendsto_atTop).mul_const ‖w‖)
    have hσ' : (0 : ℝ) < σ (k n) := NNReal.coe_pos.2 (hσ_pos (k n))
    have heq : proximalMap φ (σ (k n)) x - x = -((σ (k n) : ℝ) • g (σ (k n))) := by
      simp only [g, smul_inv_smul₀ hσ'.ne', neg_sub]
    rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg hσ'.le]
    exact mul_le_mul_of_nonneg_left (hnorm_le (k n)) hσ'.le
  have hx_top : φ x ≠ ⊤ := (minimalSubgradient_mem hx').2.1
  have hg_mem : g_star ∈ strongSubdifferential 0 φ x :=
    mem_strongSubdifferential_of_weak_limit hφ.ne_bot hlsc hp_lim
      (fun n ↦ hnorm_le (k n))
      (fun n ↦ by
        rw [strongSubdifferential_zero]
        exact smul_sub_proximalMap_mem_subdifferential hφ hconv hlsc (hσ_pos (k n)) x)
      hg_weak hx_top
  exact not_lt_of_ge (norm_minimalSubgradient_le hg_mem) (hg_star_norm.trans_lt hR_lt)

/-- **Slope upper bound.** For any `v ∈ ∂_λ φ(x)`, `descendingSlope φ x ≤ ENNReal.ofReal ‖v‖`. -/
theorem descendingSlope_le_of_mem_strongSubdifferential
    (hv : v ∈ strongSubdifferential lam φ x) :
    descendingSlope φ x ≤ ENNReal.ofReal ‖v‖ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ descendingSlope_le_of_eventually_le ?_
  set δ := (2 : ℝ) * ε / (|lam| + 1)
  have hδ : 0 < δ := by positivity
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  rcases eq_or_ne (φ y) ⊤ with hyt | hyt
  · simp [hyt]
  have hsub := toReal_add_le_toReal_of_mem_strongSubdifferential hv hyt
  rw [← EReal.coe_toReal hv.2.1 hv.1, ← EReal.coe_toReal hyt
    (apply_ne_bot_of_mem_strongSubdifferential hv y), ← EReal.coe_sub, EReal.real_coe_toENNReal,
    edist_dist, dist_eq_norm, norm_sub_rev x y]
  have hcs : -⟪v, y - x⟫ ≤ ‖v‖ * ‖y - x‖ := by
    rw [← inner_neg_left]; exact (real_inner_le_norm (-v) (y - x)).trans_eq (by rw [norm_neg])
  have hquad : -(lam / 2 * ‖y - x‖ ^ 2) ≤ (ε : ℝ) * ‖y - x‖ := by
    have h1 : |lam| * ‖y - x‖ ≤ 2 * ε := by
      have := mul_le_mul_of_nonneg_right hy.le (by positivity : (0 : ℝ) ≤ |lam| + 1)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      nlinarith [abs_nonneg lam, norm_nonneg (y - x)]
    have h2 : -(lam / 2) ≤ |lam| / 2 := by linarith [neg_le_abs lam]
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (y - x)),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖y - x‖)]
  have hreal : (φ x).toReal - (φ y).toReal ≤ (‖v‖ + ε) * ‖y - x‖ := by linarith
  calc ENNReal.ofReal ((φ x).toReal - (φ y).toReal)
      ≤ ENNReal.ofReal ((‖v‖ + ε) * ‖y - x‖) := ENNReal.ofReal_le_ofReal hreal
    _ = (ENNReal.ofReal ‖v‖ + ε) * ENNReal.ofReal ‖y - x‖ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (norm_nonneg v) ε.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]

/-- **Characterization of `λ`-geodesic convexity via shifted real epigraph.** On a real inner
product space `H`, for `φ : H → EReal` with `∀ z, φ z ≠ ⊥`, `GeodesicallyConvex lam φ` holds iff
the quadratically shifted energy `z ↦ φ z - (λ / 2) ‖z‖ ^ 2` has convex real epigraph. -/
theorem geodesicallyConvex_iff_convex_epigraph_sub (hbot : ∀ z, φ z ≠ ⊥) :
    GeodesicallyConvex lam φ ↔
      Convex ℝ {p : H × ℝ | φ p.1 - ((lam / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
  constructor
  · intro hgc ⟨x, rx⟩ hx ⟨y, ry⟩ hy a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    have hxt : φ x ≠ ⊤ := fun h ↦ by
      rw [h, EReal.top_sub_coe] at hx; exact not_le_of_gt (EReal.coe_lt_top rx) hx
    have hyt : φ y ≠ ⊤ := fun h ↦ by
      rw [h, EReal.top_sub_coe] at hy; exact not_le_of_gt (EReal.coe_lt_top ry) hy
    obtain ⟨γ, hγ, hconv⟩ := geodesicallyConvex_def.1 hgc hxt hyt
    have hlin := hγ.eq_lineMap (V := H) ⟨hb, by linarith⟩
    rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] at hlin
    have hstep := (hγ.convexAlong_iff.1 hconv) b ⟨hb, by linarith⟩
    rw [hlin, show 1 - b = a by linarith, dist_eq_norm, norm_sub_rev] at hstep
    rw [← EReal.coe_toReal hxt (hbot x), ← EReal.coe_sub, EReal.coe_le_coe_iff] at hx
    rw [← EReal.coe_toReal hyt (hbot y), ← EReal.coe_sub, EReal.coe_le_coe_iff] at hy
    rw [← EReal.coe_toReal hxt (hbot x), ← EReal.coe_toReal hyt (hbot y),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub] at hstep
    have hzt : φ (a • x + b • y) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hstep
    rw [← EReal.coe_toReal hzt (hbot _)] at hstep ⊢
    rw [EReal.coe_le_coe_iff] at hstep
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hpar : ‖a • x + b • y‖ ^ 2 =
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖y - x‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real,
        real_inner_comm y x]
      conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
      ring
    rw [hpar]
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  · intro hconv
    rw [geodesicallyConvex_def]
    intro x y hx hy
    refine ⟨AffineMap.lineMap x y, isGeodesicSegment_lineMap x y, ?_⟩
    rw [(isGeodesicSegment_lineMap x y).convexAlong_iff]
    intro t ht
    have ha : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hb : 0 ≤ t := ht.1
    set ψ : H → EReal := fun z ↦ φ z - ((lam / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
    have hψx : ψ x = (((φ x).toReal - lam / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
      change φ x - ((lam / 2 * ‖x‖ ^ 2 : ℝ) : EReal) = _
      conv_lhs => rw [← EReal.coe_toReal hx (hbot x)]
      rw [← EReal.coe_sub]
    have hψy : ψ y = (((φ y).toReal - lam / 2 * ‖y‖ ^ 2 : ℝ) : EReal) := by
      change φ y - ((lam / 2 * ‖y‖ ^ 2 : ℝ) : EReal) = _
      conv_lhs => rw [← EReal.coe_toReal hy (hbot y)]
      rw [← EReal.coe_sub]
    have hxt' : ψ x ≠ ⊤ := hψx ▸ EReal.coe_ne_top _
    have hyt' : ψ y ≠ ⊤ := hψy ▸ EReal.coe_ne_top _
    have hepi := le_coe_of_convex_epigraph hconv hxt' hyt' ha hb (sub_add_cancel 1 t)
    have htx : (ψ x).toReal = (φ x).toReal - lam / 2 * ‖x‖ ^ 2 := by
      rw [hψx, EReal.toReal_coe]
    have hty : (ψ y).toReal = (φ y).toReal - lam / 2 * ‖y‖ ^ 2 := by
      rw [hψy, EReal.toReal_coe]
    rw [AffineMap.lineMap_apply_module, ← EReal.coe_toReal hx (hbot x),
      ← EReal.coe_toReal hy (hbot y), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_sub, dist_eq_norm]
    set z := (1 - t) • x + t • y
    have hpar : ‖z‖ ^ 2 = (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
      simp only [z]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
      conv_rhs =>
        rw [← mul_one ((1 - t) * ‖x‖ ^ 2), ← mul_one (t * ‖y‖ ^ 2), ← sub_add_cancel 1 t]
      ring
    have hz_le : φ z ≤ ((((1 - t) * (ψ x).toReal + t * (ψ y).toReal) +
        lam / 2 * ‖z‖ ^ 2 : ℝ) : EReal) := by
      have h1 := add_le_add_left hepi ((lam / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
      have h2 : ψ z + ((lam / 2 * ‖z‖ ^ 2 : ℝ) : EReal) = φ z := by
        simp only [ψ]
        rcases eq_or_ne (φ z) ⊤ with hzt | hzt
        · rw [hzt, EReal.top_sub_coe, EReal.top_add_coe]
        · rw [← EReal.coe_toReal hzt (hbot z), ← EReal.coe_sub, ← EReal.coe_add]
          congr 1; ring
      rwa [h2, ← EReal.coe_add] at h1
    refine hz_le.trans (EReal.coe_le_coe_iff.2 ?_)
    rw [htx, hty, hpar]
    linarith

omit [InnerProductSpace ℝ H] in
private lemma isProper_sub_quad (hφ : IsProper φ) (lam : ℝ) :
    IsProper (fun z : H ↦ φ z - ((lam / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) := by
  rw [isProper_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · rcases eq_or_ne (φ z) ⊤ with hzt | hzt
    · rw [hzt, EReal.top_sub_coe]; exact top_ne_bot
    · rw [← EReal.coe_toReal hzt (hφ.ne_bot z), ← EReal.coe_sub]; exact EReal.coe_ne_bot _
  · obtain ⟨x₀, hx₀⟩ := hφ.exists_ne_top
    refine ⟨x₀, ?_⟩
    rw [← EReal.coe_toReal hx₀ (hφ.ne_bot x₀), ← EReal.coe_sub]
    exact EReal.coe_ne_top _

private lemma penalized_eq_shifted_penalized (hφ : IsProper φ) (hτ : 0 < τ)
    (hlamτ : 0 < 1 + lam * τ) (x z : H) :
    φ z + (edist x z ^ 2 / (2 * τ) : ℝ≥0∞) =
      (φ z - ((lam / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) +
        (edist ((1 + lam * τ)⁻¹ • x) z ^ 2 /
          (2 * ((Real.toNNReal ((τ : ℝ) / (1 + lam * τ)) : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) +
        ((lam / (2 * (1 + lam * τ)) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set σ : ℝ≥0 := Real.toNNReal ((τ : ℝ) / (1 + lam * τ))
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos hτ' hlamτ)
  have hσ_coe : (σ : ℝ) = (τ : ℝ) / (1 + lam * τ) := Real.coe_toNNReal _ (div_pos hτ' hlamτ).le
  set x' : H := (1 + lam * τ)⁻¹ • x
  rw [coe_edist_sq_div_eq_coe_dist_sq_div hτ, coe_edist_sq_div_eq_coe_dist_sq_div hσ,
    dist_eq_norm, dist_eq_norm]
  have halg : lam / 2 * ‖z‖ ^ 2 + ‖x - z‖ ^ 2 / (2 * (τ : ℝ)) =
      ‖x' - z‖ ^ 2 / (2 * (σ : ℝ)) + lam / (2 * (1 + lam * τ)) * ‖x‖ ^ 2 := by
    have hsum_ne : lam / 2 + (2 * (τ : ℝ))⁻¹ ≠ 0 := by
      have : lam / 2 + (2 * (τ : ℝ))⁻¹ = (1 + lam * τ) / (2 * τ) := by field_simp; ring
      rw [this]; exact div_ne_zero hlamτ.ne' (by positivity)
    have hcs := mul_norm_sq_add_mul_norm_sub_sq (a := lam / 2) (b := (2 * (τ : ℝ))⁻¹) hsum_ne x z
    have h1 : lam / 2 + (2 * (τ : ℝ))⁻¹ = (2 * (σ : ℝ))⁻¹ := by
      rw [hσ_coe]; field_simp; ring
    have h2 : (2 * (τ : ℝ))⁻¹ / (lam / 2 + (2 * (τ : ℝ))⁻¹) = (1 + lam * τ)⁻¹ := by
      field_simp; ring
    have h3 : (lam / 2) * (2 * (τ : ℝ))⁻¹ / (lam / 2 + (2 * (τ : ℝ))⁻¹) =
        lam / (2 * (1 + lam * τ)) := by
      have hnum : (lam / 2) * (2 * (τ : ℝ))⁻¹ = lam / (4 * τ) := by field_simp; ring
      have hden : lam / 2 + (2 * (τ : ℝ))⁻¹ = (1 + lam * τ) / (2 * τ) := by field_simp; ring
      rw [hnum, hden]; field_simp; ring
    rw [h3, h2, h1, norm_sub_rev z x'] at hcs
    linarith [show (2 * (σ : ℝ))⁻¹ * ‖x' - z‖ ^ 2 = ‖x' - z‖ ^ 2 / (2 * (σ : ℝ)) by ring,
      show (2 * (τ : ℝ))⁻¹ * ‖x - z‖ ^ 2 = ‖x - z‖ ^ 2 / (2 * (τ : ℝ)) by ring]
  rcases eq_or_ne (φ z) ⊤ with hzt | hzt
  · rw [hzt, EReal.top_sub_coe, EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe]
  · rw [← EReal.coe_toReal hzt (hφ.ne_bot z), ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]
    linarith

private lemma moreauYosidaResolvent_eq_shifted (hφ : IsProper φ) (hτ : 0 < τ)
    (hlamτ : 0 < 1 + lam * τ) (x : H) :
    moreauYosidaResolvent φ τ x =
      moreauYosidaResolvent (fun z ↦ φ z - ((lam / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal ((τ : ℝ) / (1 + lam * τ)))
        ((1 + lam * τ)⁻¹ • x) := by
  ext p
  rw [mem_moreauYosidaResolvent_iff_isMinOn, mem_moreauYosidaResolvent_iff_isMinOn,
    isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [penalized_eq_shifted_penalized hφ hτ hlamτ x p,
    penalized_eq_shifted_penalized hφ hτ hlamτ x z]
  set c : EReal := ((lam / (2 * (1 + lam * τ)) * ‖x‖ ^ 2 : ℝ) : EReal)
  exact ⟨fun h ↦ by
      have := EReal.sub_le_sub h (le_rfl : c ≤ c)
      simpa only [c, EReal.add_sub_cancel_right] using this,
    fun h ↦ add_le_add_left h c⟩

/-- Subdifferential optimality for a resolvent point of a `λ`-geodesically convex energy:
`p ∈ moreauYosidaResolvent φ τ x` implies `(τ : ℝ)⁻¹ • (x - p) ∈ strongSubdifferential lam φ p`. -/
theorem smul_sub_mem_strongSubdifferential_of_mem_moreauYosidaResolvent
    (hφ : IsProper φ) (hgc : GeodesicallyConvex lam φ) (hτ : 0 < τ) (hlamτ : 0 < 1 + lam * τ)
    {p : H} (hp : p ∈ moreauYosidaResolvent φ τ x) :
    ((τ : ℝ)⁻¹ • (x - p)) ∈ strongSubdifferential lam φ p := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  rw [moreauYosidaResolvent_eq_shifted hφ hτ hlamτ x] at hp
  set σ : ℝ≥0 := Real.toNNReal ((τ : ℝ) / (1 + lam * τ))
  have hσ : 0 < σ := Real.toNNReal_pos.2 (div_pos hτ' hlamτ)
  have hσ_coe : (σ : ℝ) = (τ : ℝ) / (1 + lam * τ) := Real.coe_toNNReal _ (div_pos hτ' hlamτ).le
  have hsub := (mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_sub_quad hφ lam)
    ((geodesicallyConvex_iff_convex_epigraph_sub hφ.ne_bot).1 hgc) hσ).1 hp
  rw [mem_strongSubdifferential_iff_mem_subdifferential_sub]
  convert hsub using 1
  have hσ_val : (σ : ℝ)⁻¹ = (1 + lam * τ) * (τ : ℝ)⁻¹ := by rw [hσ_coe]; field_simp
  rw [hσ_val]
  have hτ_ne : (τ : ℝ) ≠ 0 := hτ'.ne'
  have hlam_ne : 1 + lam * (τ : ℝ) ≠ 0 := hlamτ.ne'
  have hc1 : (1 + lam * (τ : ℝ)) * (τ : ℝ)⁻¹ * (1 + lam * (τ : ℝ))⁻¹ = (τ : ℝ)⁻¹ := by field_simp
  have hc2 : (1 + lam * (τ : ℝ)) * (τ : ℝ)⁻¹ = (τ : ℝ)⁻¹ + lam := by
    rw [add_mul, one_mul, mul_assoc, mul_inv_cancel₀ hτ_ne, mul_one]
  calc (τ : ℝ)⁻¹ • (x - p) - lam • p
      = (τ : ℝ)⁻¹ • x - ((τ : ℝ)⁻¹ + lam) • p := by rw [smul_sub, add_smul]; abel
    _ = ((1 + lam * τ) * (τ : ℝ)⁻¹) • ((1 + lam * τ)⁻¹ • x - p) := by
        rw [smul_sub, smul_smul, hc1, hc2]

/-- **Exact slope–subdifferential finiteness helper.** On a Hilbert space `H`, for proper lower
semicontinuous `λ`-geodesically convex `φ` and `x` with `φ x ≠ ⊤` and finite descending slope,
there exists `w ∈ strongSubdifferential lam φ x` with `ENNReal.ofReal ‖w‖ ≤ descendingSlope φ x`.
-/
private theorem exists_mem_strongSubdifferential_norm_le_slope [CompleteSpace H]
    (hφ : IsProper φ) (hlsc : LowerSemicontinuous φ) (hgc : GeodesicallyConvex lam φ)
    (hx : φ x ≠ ⊤) (hsl : descendingSlope φ x ≠ ⊤) :
    ∃ w ∈ strongSubdifferential lam φ x, ENNReal.ofReal ‖w‖ ≤ descendingSlope φ x := by
  set D := (descendingSlope φ x).toReal
  have hD_nn : 0 ≤ D := ENNReal.toReal_nonneg
  set τ : ℕ → ℝ≥0 := fun k ↦ ⟨((|lam| + 1) * (k + 2))⁻¹, by positivity⟩
  have hτ_pos (k : ℕ) : 0 < τ k := by
    change (0 : ℝ) < ((|lam| + 1) * (k + 2))⁻¹; positivity
  have hlamτ (k : ℕ) : (2⁻¹ : ℝ) ≤ 1 + lam * τ k := by
    have h1 : |lam| * (τ k : ℝ) ≤ 2⁻¹ := by
      change |lam| * ((|lam| + 1) * (k + 2))⁻¹ ≤ 2⁻¹
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      nlinarith [abs_nonneg lam]
    have h2 : -(lam * (τ k : ℝ)) ≤ |lam| * (τ k : ℝ) := by
      nlinarith [neg_le_abs lam, (NNReal.coe_pos.2 (hτ_pos k)).le]
    linarith
  have hlamτ_pos (k : ℕ) : 0 < 1 + lam * τ k := lt_of_lt_of_le (by positivity) (hlamτ k)
  choose p hp_mem _ using fun k ↦
    hgc.existsUnique_mem_moreauYosidaResolvent hlsc hx (hφ.ne_bot x) (hτ_pos k)
      (hlamτ_pos k) x
  set w : ℕ → H := fun k ↦ (τ k : ℝ)⁻¹ • (x - p k)
  have hw_sub (k : ℕ) : w k ∈ strongSubdifferential lam φ (p k) :=
    smul_sub_mem_strongSubdifferential_of_mem_moreauYosidaResolvent hφ hgc (hτ_pos k)
      (hlamτ_pos k) (hp_mem k)
  have hw_bound (k : ℕ) : (1 + lam * τ k) * ‖w k‖ ≤ D := by
    have hτ' : (0 : ℝ) < τ k := NNReal.coe_pos.2 (hτ_pos k)
    have hdvi := (hgc.penalizedConvex (τ := τ k)).apply_add_le_of_mem_moreauYosidaResolvent
      (hτ_pos k) (hp_mem k) hx
    rw [dist_self, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero, dist_eq_norm,
      dist_comm, dist_eq_norm] at hdvi
    have hp_top : φ (p k) ≠ ⊤ := (hw_sub k).2.1
    rw [← EReal.coe_toReal hp_top (hφ.ne_bot (p k)), ← EReal.coe_toReal hx (hφ.ne_bot x),
      ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hdvi
    by_cases hpx : p k = x
    · simp [w, hpx, hD_nn]
    have hdx_pos : 0 < ‖x - p k‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hpx))
    have hsl_le := hgc.le_descendingSlope hx (p k)
    rw [← EReal.coe_toReal hx (hφ.ne_bot x), ← EReal.coe_toReal hp_top (hφ.ne_bot (p k)),
      ← EReal.coe_sub,
      ← EReal.coe_add, EReal.real_coe_toENNReal, edist_dist, dist_eq_norm,
      ← ENNReal.ofReal_div_of_pos hdx_pos] at hsl_le
    have hsl_real :
        ((φ x).toReal - (φ (p k)).toReal + lam / 2 * ‖x - p k‖ ^ 2) / ‖x - p k‖ ≤ D := by
      have := ENNReal.toReal_mono hsl hsl_le
      by_cases hnum : 0 ≤ ((φ x).toReal - (φ (p k)).toReal + lam / 2 * ‖x - p k‖ ^ 2) / ‖x - p k‖
      · rwa [ENNReal.toReal_ofReal hnum] at this
      · linarith
    have hmul := (div_le_iff₀ hdx_pos).1 hsl_real
    have hw_norm : ‖w k‖ = ‖x - p k‖ / (τ k : ℝ) := by
      simp only [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ'.le), inv_mul_eq_div]
    have hsum : (1 + lam * (τ k : ℝ)) * (‖x - p k‖ ^ 2 / (τ k : ℝ)) ≤ D * ‖x - p k‖ := by
      have hid : (1 + lam * (τ k : ℝ)) * (‖x - p k‖ ^ 2 / (τ k : ℝ)) =
          (‖x - p k‖ ^ 2 / (2 * (τ k : ℝ)) + ‖x - p k‖ ^ 2 / (2 * (τ k : ℝ)) +
            lam / 2 * ‖x - p k‖ ^ 2) + lam / 2 * ‖x - p k‖ ^ 2 := by
        have hτ_ne : (τ k : ℝ) ≠ 0 := hτ'.ne'
        field_simp; ring
      linarith
    rw [hw_norm]
    have h1 : (1 + lam * (τ k : ℝ)) * (‖x - p k‖ / (τ k : ℝ)) * ‖x - p k‖ =
        (1 + lam * (τ k : ℝ)) * (‖x - p k‖ ^ 2 / (τ k : ℝ)) := by ring
    exact le_of_mul_le_mul_right (by linarith) hdx_pos
  have hw_unif (k : ℕ) : ‖w k‖ ≤ 2 * D := by
    have := hw_bound k; have := hlamτ k; nlinarith [norm_nonneg (w k)]
  have hτ_lim : Tendsto (fun k : ℕ ↦ (τ k : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have hshift := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, add_assoc, one_add_one_eq_two, one_div] using hshift
    have h2 : Tendsto (fun k : ℕ ↦ (|lam| + 1)⁻¹ * ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      simpa using h1.const_mul (|lam| + 1)⁻¹
    refine h2.congr fun k ↦ ?_
    change (|lam| + 1)⁻¹ * ((k : ℝ) + 2)⁻¹ = ((|lam| + 1) * ((k : ℝ) + 2))⁻¹
    rw [mul_inv_rev, mul_comm]
  obtain ⟨w_lim, m, hm_mono, -, hw_weak⟩ := exists_weak_subseq_of_norm_le hw_unif
  have hp_lim : Tendsto (fun n ↦ p (m n)) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
      simpa using (hτ_lim.comp hm_mono.tendsto_atTop).mul_const (2 * D))
    have hτ' : (0 : ℝ) < τ (m n) := NNReal.coe_pos.2 (hτ_pos (m n))
    have heq : p (m n) - x = -((τ (m n) : ℝ) • w (m n)) := by
      simp only [w, smul_inv_smul₀ hτ'.ne', neg_sub]
    rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg hτ'.le]
    exact mul_le_mul_of_nonneg_left (hw_unif (m n)) hτ'.le
  have hw_lim_mem : w_lim ∈ strongSubdifferential lam φ x :=
    mem_strongSubdifferential_of_weak_limit hφ.ne_bot hlsc hp_lim (fun n ↦ hw_unif (m n))
      (fun n ↦ hw_sub (m n)) hw_weak hx
  have hw_lim_norm : ‖w_lim‖ ≤ D := by
    by_cases hw0 : ‖w_lim‖ = 0
    · rw [hw0]; exact hD_nn
    have hw_pos : 0 < ‖w_lim‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
    have hlim1 : Tendsto (fun n ↦ (1 + lam * (τ (m n) : ℝ)) * ⟪w (m n), w_lim⟫) atTop
        (𝓝 (‖w_lim‖ ^ 2)) := by
      have hc1 : Tendsto (fun n ↦ 1 + lam * (τ (m n) : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add ((hτ_lim.comp hm_mono.tendsto_atTop).const_mul lam)
      simpa [real_inner_self_eq_norm_sq] using hc1.mul (hw_weak w_lim)
    have hle_D : ‖w_lim‖ ^ 2 ≤ D * ‖w_lim‖ := by
      refine le_of_tendsto hlim1 (Eventually.of_forall fun n ↦ ?_)
      have hpos := (hlamτ_pos (m n)).le
      calc (1 + lam * (τ (m n) : ℝ)) * ⟪w (m n), w_lim⟫
          ≤ (1 + lam * (τ (m n) : ℝ)) * (‖w (m n)‖ * ‖w_lim‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hpos
        _ = ((1 + lam * (τ (m n) : ℝ)) * ‖w (m n)‖) * ‖w_lim‖ := by ring
        _ ≤ D * ‖w_lim‖ := mul_le_mul_of_nonneg_right (hw_bound (m n)) (norm_nonneg _)
    exact le_of_mul_le_mul_right (by rwa [sq] at hle_D) hw_pos
  refine ⟨w_lim, hw_lim_mem, ?_⟩
  rw [← ENNReal.ofReal_toReal hsl]
  exact ENNReal.ofReal_le_ofReal hw_lim_norm

/-- **Exact slope–subdifferential finiteness equivalence.** On a Hilbert space `H`, for proper
lower semicontinuous `λ`-geodesically convex `φ` and `x` with `φ x ≠ ⊤`,
`descendingSlope φ x ≠ ⊤ ↔ (strongSubdifferential lam φ x).Nonempty`. -/
theorem descendingSlope_ne_top_iff_strongSubdifferential_nonempty [CompleteSpace H]
    (hφ : IsProper φ) (hlsc : LowerSemicontinuous φ) (hgc : GeodesicallyConvex lam φ)
    (hx : φ x ≠ ⊤) :
    descendingSlope φ x ≠ ⊤ ↔ (strongSubdifferential lam φ x).Nonempty := by
  constructor
  · intro hsl
    obtain ⟨w, hw, -⟩ := exists_mem_strongSubdifferential_norm_le_slope hφ hlsc hgc hx hsl
    exact ⟨w, hw⟩
  · rintro ⟨v, hv⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (descendingSlope_le_of_mem_strongSubdifferential hv)

/-- **Exact slope–subdifferential identity.** On a Hilbert space `H`, for proper lower
semicontinuous `λ`-geodesically convex `φ` and `x` with `(strongSubdifferential lam φ x).Nonempty`,
`descendingSlope φ x = ENNReal.ofReal ‖minimalSubgradient lam φ x‖`. -/
theorem descendingSlope_eq_ofReal_norm_minimalSubgradient [CompleteSpace H]
    (hφ : IsProper φ) (hlsc : LowerSemicontinuous φ) (hgc : GeodesicallyConvex lam φ)
    (hne : (strongSubdifferential lam φ x).Nonempty) :
    descendingSlope φ x = ENNReal.ofReal ‖minimalSubgradient lam φ x‖ := by
  have hx : φ x ≠ ⊤ := (minimalSubgradient_mem hne).2.1
  have hsl : descendingSlope φ x ≠ ⊤ :=
    (descendingSlope_ne_top_iff_strongSubdifferential_nonempty hφ hlsc hgc hx).2 hne
  refine le_antisymm
    (descendingSlope_le_of_mem_strongSubdifferential (minimalSubgradient_mem hne)) ?_
  obtain ⟨w, hw, hw_le⟩ := exists_mem_strongSubdifferential_norm_le_slope hφ hlsc hgc hx hsl
  exact (ENNReal.ofReal_le_ofReal (norm_minimalSubgradient_le hw)).trans hw_le

/-- Infimum formula for the minimal-norm `λ`-subgradient: when `(strongSubdifferential lam φ x)` is
nonempty on a Hilbert space,
`‖minimalSubgradient lam φ x‖ = ⨅ v : strongSubdifferential lam φ x, ‖(v : H)‖`. -/
theorem norm_minimalSubgradient_eq_iInf [CompleteSpace H]
    (hne : (strongSubdifferential lam φ x).Nonempty) :
    ‖minimalSubgradient lam φ x‖ = ⨅ v : strongSubdifferential lam φ x, ‖(v : H)‖ := by
  let : Nonempty (strongSubdifferential lam φ x) := hne.to_subtype
  refine le_antisymm (le_ciInf fun v ↦ norm_minimalSubgradient_le v.property) ?_
  exact ciInf_le ⟨0, forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
    (⟨minimalSubgradient lam φ x, minimalSubgradient_mem hne⟩ : strongSubdifferential lam φ x)

end YosidaAndSlope

/-! ### Non-vacuity and separating witnesses on `ℝ` -/

section Witnesses

/-- Exact characterization of the `1`-subdifferential of the quadratic potential `z ↦ ½ z²` on `ℝ`:
`v ∈ strongSubdifferential 1 (fun z ↦ (1 / 2 * z ^ 2 : ℝ)) x` if and only if `v = x`. -/
theorem mem_strongSubdifferential_half_sq_iff (x v : ℝ) :
    v ∈ strongSubdifferential 1 (fun z : ℝ ↦ ((1 / 2 * z ^ 2 : ℝ) : EReal)) x ↔ v = x := by
  rw [mem_strongSubdifferential_iff]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
    ← EReal.coe_add, EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
    sq_abs]
  constructor
  · intro h
    have hsub := h v
    nlinarith [sq_nonneg (v - x)]
  · rintro rfl y
    nlinarith [sq_nonneg (y - v)]

/-- Positive membership witness for `strongSubdifferential` on `ℝ`: `x` belongs to the
`1`-subdifferential of `z ↦ ½ z²` at `x`. -/
theorem self_mem_strongSubdifferential_half_sq (x : ℝ) :
    x ∈ strongSubdifferential 1 (fun z : ℝ ↦ ((1 / 2 * z ^ 2 : ℝ) : EReal)) x :=
  (mem_strongSubdifferential_half_sq_iff x x).2 rfl

/-- Negative non-membership witness for `strongSubdifferential` on `ℝ`: any `v ≠ x` fails to belong
to the `1`-subdifferential of `z ↦ ½ z²` at `x`. -/
theorem not_mem_strongSubdifferential_half_sq {x v : ℝ} (h : v ≠ x) :
    v ∉ strongSubdifferential 1 (fun z : ℝ ↦ ((1 / 2 * z ^ 2 : ℝ) : EReal)) x :=
  fun hv ↦ h ((mem_strongSubdifferential_half_sq_iff x v).1 hv)

/-- Nontrivial evaluation witness for `minimalSubgradient` on `ℝ`: the minimal-norm
`1`-subgradient of `z ↦ ½ z²` at `x` is `x`. -/
theorem minimalSubgradient_half_sq (x : ℝ) :
    minimalSubgradient 1 (fun z : ℝ ↦ ((1 / 2 * z ^ 2 : ℝ) : EReal)) x = x := by
  refine ((eq_minimalSubgradient_iff ⟨x, self_mem_strongSubdifferential_half_sq x⟩).2
    ⟨self_mem_strongSubdifferential_half_sq x, fun v hv ↦ ?_⟩).symm
  rw [(mem_strongSubdifferential_half_sq_iff x v).1 hv, real_inner_self_eq_norm_sq]

/-- Positive witness for `IsSubdifferentialGradientCurve` on `ℝ`: `t ↦ Real.exp (-t)` is a strong
subdifferential gradient trajectory of `(z ↦ ½ z², 1)`. -/
theorem isSubdifferentialGradientCurve_exp_neg :
    IsSubdifferentialGradientCurve 1 (fun z : ℝ ↦ ((1 / 2 * z ^ 2 : ℝ) : EReal))
      (fun t : ℝ ↦ Real.exp (-t)) := by
  refine ⟨(Real.continuous_exp.comp continuous_neg).continuousOn, fun a b _ _ ↦ ?_,
    fun _ _ ↦ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, Eventually.of_forall fun t _ ↦ ?_⟩
  · exact ((Real.contDiff_exp.comp contDiff_neg).contDiffOn).absolutelyContinuousOnInterval
  · refine ⟨-Real.exp (-t), ?_, ?_⟩
    · simpa using (hasDerivAt_neg t).exp
    · rw [neg_neg]
      exact self_mem_strongSubdifferential_half_sq (Real.exp (-t))

/-- Negative witness for `IsSubdifferentialGradientCurve` on `ℝ`: no nonzero constant curve
`t ↦ c` is a strong subdifferential gradient trajectory of `(z ↦ ½ z², 1)`. -/
theorem not_isSubdifferentialGradientCurve_const {c : ℝ} (hc : c ≠ 0) :
    ¬ IsSubdifferentialGradientCurve 1 (fun z : ℝ ↦ ((1 / 2 * z ^ 2 : ℝ) : EReal))
        (fun _ : ℝ ↦ c) := by
  intro h
  have hpos : volume (Ioi (0 : ℝ)) ≠ 0 := by simp
  have hex : ∃ t ∈ Ioi (0 : ℝ), ∃ v : ℝ, HasDerivAt (fun _ : ℝ ↦ c) v t ∧
      -v ∈ strongSubdifferential 1 (fun z : ℝ ↦ ((1 / 2 * z ^ 2 : ℝ) : EReal)) c := by
    by_contra hno
    push Not at hno
    have hsub : Ioi (0 : ℝ) ⊆ {t : ℝ | ¬ (0 < t → ∃ v : ℝ, HasDerivAt (fun _ : ℝ ↦ c) v t ∧
        -v ∈ strongSubdifferential 1 (fun z : ℝ ↦ ((1 / 2 * z ^ 2 : ℝ) : EReal)) c)} := by
      intro t ht himp
      obtain ⟨v, hv, hmem⟩ := himp ht
      exact hno t ht v hv hmem
    exact hpos (measure_mono_null hsub (ae_iff.1 h.2.2.2))
  obtain ⟨t, -, v, hv, hmem⟩ := hex
  have hv0 : v = 0 := hv.unique (hasDerivAt_const t c)
  rw [hv0, neg_zero, mem_strongSubdifferential_half_sq_iff] at hmem
  exact hc hmem.symm

end Witnesses

end TauCeti

end

end
