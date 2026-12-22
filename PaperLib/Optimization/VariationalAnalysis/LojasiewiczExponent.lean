/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Convex.Subdifferential.InnerProduct

/-!
# Convex Limiting Subdifferentials, Projection Calculus, and the Łojasiewicz Exponent

This module extends `PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff` with five
reusable components of nonsmooth variational analysis and Kurdyka–Łojasiewicz (`KL`) theory:

1. **`C¹` regularity of concave desingularizing functions**: every concave desingularizing
   function `ψ` on `[0, η)` automatically has continuous derivative on `(0, η)` (by antitonicity
   and Darboux's intermediate value property) and is therefore `C¹` on `(0, η)`.
2. **Convex limiting-subdifferential coincidence and Hilbert Riesz bridges**: for any
   extended-real functional with convex epigraph on a real normed space, `limitingSubdiff` agrees
   with the global convex subdifferential `TauCeti.subdifferential (topDualPairing ℝ E).flip`; on
   a real Hilbert space, `InnerProductSpace.toDual` transports this to
   `TauCeti.subdifferential (innerₗ H)` and preserves distances to `0`, paired with a guarded
   characterization of `Metric.infDist 0 (limitingSubdiff φ x)`.
3. **Exact first-coordinate projection calculus**: exact `↔` formulas for `frechetSubdiff` and
   `limitingSubdiff` of `(x₁, x₂) ↦ φ₁ x₁` on `E₁ × E₂`, transported to `WithLp 2 (E₁ × E₂)` and
   combined with smooth `C¹` perturbations `w ↦ φ w.fst + q w`.
4. **Noncritical automatic KL and the subdifferential Łojasiewicz exponent**: every noncritical
   point (`0 ∉ limitingSubdiff φ x₀`, `φ x₀ ∈ ℝ`) automatically satisfies `HasLocalSubdiffKLAt`
   (with a linear profile) and `HasSubdiffLojasiewiczAt φ x₀ θ` for every `θ ∈ (0, 1)`; we define
   `HasSubdiffLojasiewiczAt`, establish its textbook power-law equivalences, exponent monotonicity,
   KL implication, and linear-homeomorphism invariance.
5. **Non-vacuity witnesses**: `x ↦ x ^ 2` at the critical point `0` satisfies
   `HasSubdiffLojasiewiczAt` with exponent `1 / 2`, whereas a functional with oscillating isolated
   local minima fails `HasSubdiffLojasiewiczAt` for every `θ : ℝ`.

## Main declarations

- `VariationalAnalysis.continuousOn_deriv_of_isDesingularizingOn`,
  `VariationalAnalysis.contDiffOn_one_of_isDesingularizingOn`.
- `VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph`,
  `VariationalAnalysis.toDual_mem_limitingSubdiff_iff_mem_subdifferential`,
  `VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le`,
  `VariationalAnalysis.infDist_zero_image_toDual`.
- `VariationalAnalysis.mem_frechetSubdiff_comp_fst_iff`,
  `VariationalAnalysis.mem_limitingSubdiff_comp_fst_iff`,
  `VariationalAnalysis.mem_limitingSubdiff_withLp_fst_iff`,
  `VariationalAnalysis.mem_limitingSubdiff_withLp_fst_add_coe_iff`.
- `VariationalAnalysis.hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff`,
  `VariationalAnalysis.HasSubdiffLojasiewiczAt`,
  `VariationalAnalysis.hasSubdiffLojasiewiczAt_def`,
  `VariationalAnalysis.hasSubdiffLojasiewiczAt_iff`,
  `VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_mul_rpow`,
  `VariationalAnalysis.hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm`,
  `VariationalAnalysis.HasSubdiffLojasiewiczAt.hasLocalSubdiffKLAt`,
  `VariationalAnalysis.HasSubdiffLojasiewiczAt.mono_exponent`,
  `VariationalAnalysis.hasSubdiffLojasiewiczAt_of_zero_notMem_limitingSubdiff`,
  `VariationalAnalysis.hasSubdiffLojasiewiczAt_comp_continuousLinearEquiv`.
- `VariationalAnalysis.exists_nontrivial_hasSubdiffLojasiewiczAt`,
  `VariationalAnalysis.exists_nontrivial_not_hasSubdiffLojasiewiczAt`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

namespace VariationalAnalysis

/-! ### `C¹` Regularity of Concave Desingularizing Functions -/

section DesingularizingRegularity

/-- Every concave desingularizing function `ψ` on `[0, η)` has continuous derivative on `(0, η)`:
antitonicity of `deriv ψ` excludes oscillatory discontinuities and Darboux's theorem excludes
jump discontinuities. -/
theorem continuousOn_deriv_of_isDesingularizingOn {η : ℝ} {ψ : ℝ → ℝ}
    (hψ : TauCeti.IsDesingularizingOn η ψ) :
    ContinuousOn (deriv ψ) (Ioo 0 η) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun ε hε ↦ ?_)
  have hε2 : 0 < ε / 2 := half_pos hε
  have ha_mem : x / 2 ∈ Ioo 0 η := ⟨half_pos hx.1, by linarith [hx.1, hx.2]⟩
  have hb_mem : (x + η) / 2 ∈ Ioo 0 η := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  have hleft : ∃ a' ∈ Ioo 0 x, deriv ψ a' ≤ deriv ψ x + ε / 2 := by
    by_cases hle : deriv ψ (x / 2) ≤ deriv ψ x + ε / 2
    · exact ⟨x / 2, ⟨half_pos hx.1, half_lt_self hx.1⟩, hle⟩
    · push Not at hle
      have hsub : Icc (x / 2) x ⊆ Ioo 0 η := fun t ht ↦
        ⟨lt_of_lt_of_le ha_mem.1 ht.1, lt_of_le_of_lt ht.2 hx.2⟩
      obtain ⟨a', ha'Ioo, ha'eq⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt
        (half_lt_self hx.1).le
        (fun t ht ↦ (hψ.differentiableAt (hsub ht)).hasDerivAt.hasDerivWithinAt)
        hle (by linarith)
      exact ⟨a', ⟨ha_mem.1.trans ha'Ioo.1, ha'Ioo.2⟩, ha'eq.le⟩
  have hright : ∃ b' ∈ Ioo x η, deriv ψ x - ε / 2 ≤ deriv ψ b' := by
    by_cases hle : deriv ψ x - ε / 2 ≤ deriv ψ ((x + η) / 2)
    · exact ⟨(x + η) / 2, ⟨by linarith [hx.2], by linarith [hx.2]⟩, hle⟩
    · push Not at hle
      have hsub : Icc x ((x + η) / 2) ⊆ Ioo 0 η := fun t ht ↦
        ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hb_mem.2⟩
      obtain ⟨b', hb'Ioo, hb'eq⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt
        (show x ≤ (x + η) / 2 by linarith [hx.2])
        (fun t ht ↦ (hψ.differentiableAt (hsub ht)).hasDerivAt.hasDerivWithinAt)
        (by linarith) hle
      exact ⟨b', ⟨hb'Ioo.1, hb'Ioo.2.trans hb_mem.2⟩, hb'eq.ge⟩
  obtain ⟨a', ha', hda'⟩ := hleft
  obtain ⟨b', hb', hdb'⟩ := hright
  refine ⟨min (x - a') (b' - x), lt_min (sub_pos.2 ha'.2) (sub_pos.2 hb'.1), fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hlt1 : |y - x| < x - a' := hy.trans_le (min_le_left _ _)
  have hlt2 : |y - x| < b' - x := hy.trans_le (min_le_right _ _)
  have hy_left : a' < y := by linarith [(abs_lt.1 hlt1).1]
  have hy_right : y < b' := by linarith [(abs_lt.1 hlt2).2]
  have ha'Ioo : a' ∈ Ioo 0 η := ⟨ha'.1, ha'.2.trans hx.2⟩
  have hb'Ioo : b' ∈ Ioo 0 η := ⟨hx.1.trans hb'.1, hb'.2⟩
  have hyIoo : y ∈ Ioo 0 η := ⟨ha'.1.trans hy_left, hy_right.trans hb'.2⟩
  have hupper : deriv ψ y ≤ deriv ψ a' := hψ.antitoneOn_deriv ha'Ioo hyIoo hy_left.le
  have hlower : deriv ψ b' ≤ deriv ψ y := hψ.antitoneOn_deriv hyIoo hb'Ioo hy_right.le
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Every concave desingularizing function `ψ` on `[0, η)` is continuously differentiable (`C¹`)
on `(0, η)`. -/
theorem contDiffOn_one_of_isDesingularizingOn {η : ℝ} {ψ : ℝ → ℝ}
    (hψ : TauCeti.IsDesingularizingOn η ψ) :
    ContDiffOn ℝ 1 ψ (Ioo 0 η) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun r hr ↦ (hψ.differentiableAt hr).differentiableWithinAt,
    by simp, contDiffOn_zero.2 (continuousOn_deriv_of_isDesingularizingOn hψ)⟩

end DesingularizingRegularity

/-! ### Convex Limiting Subdifferential Coincidence and Hilbert Riesz Bridges -/

section ConvexAndHilbert

/-- For any extended-real functional `φ` with convex epigraph on a real normed space `E`,
`limitingSubdiff φ x` coincides with the global convex subdifferential
`TauCeti.subdifferential (topDualPairing ℝ E).flip φ x`. -/
theorem limitingSubdiff_eq_subdifferential_of_convex_epigraph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → EReal} {x : E}
    (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) :
    limitingSubdiff φ x = TauCeti.subdifferential (topDualPairing ℝ E).flip φ x := by
  refine Subset.antisymm ?_
    (subdifferential_subset_frechetSubdiff.trans (frechetSubdiff_subset_limitingSubdiff φ x))
  rintro ξ ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  have hsub : ∀ n, η n ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip φ (u n) := fun n ↦ by
    rw [← frechetSubdiff_eq_subdifferential_of_convex_epigraph hconv]
    exact hmem n
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨hbot, htop, fun y ↦ ?_⟩
  generalize hfy : φ y = z
  induction z with
  | bot =>
    exact False.elim
      (TauCeti.apply_ne_bot_of_mem_subdifferential (topDualPairing ℝ E).flip (hsub 0) y hfy)
  | top => exact le_top
  | coe s =>
    have hreal : ∀ n, (φ (u n)).toReal + η n (y - u n) ≤ s := fun n ↦ by
      have hn := TauCeti.add_le_of_mem_subdifferential (topDualPairing ℝ E).flip (hsub n) y
      rw [hfy, LinearMap.flip_apply, topDualPairing_apply,
        ← EReal.coe_toReal (hmem n).2.1 (hmem n).1, ← EReal.coe_add, EReal.coe_le_coe_iff] at hn
      exact hn
    have hpair : Tendsto (fun n ↦ η n (y - u n)) atTop (𝓝 (ξ (y - x))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (ξ, y - x)).comp
        (hη.prodMk_nhds (tendsto_const_nhds.sub hu))
    have hlim : (φ x).toReal + ξ (y - x) ≤ s :=
      le_of_tendsto (hval.add hpair) (Eventually.of_forall hreal)
    rw [LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_toReal htop hbot,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hlim

/-- For an extended-real functional `φ` with convex epigraph on a real Hilbert space `H`,
`InnerProductSpace.toDual ℝ H v ∈ limitingSubdiff φ x` if and only if
`v ∈ TauCeti.subdifferential (innerₗ H) φ x`. -/
theorem toDual_mem_limitingSubdiff_iff_mem_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → EReal} {x v : H}
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) :
    InnerProductSpace.toDual ℝ H v ∈ limitingSubdiff φ x ↔
      v ∈ TauCeti.subdifferential (innerₗ H) φ x := by
  rw [limitingSubdiff_eq_subdifferential_of_convex_epigraph hconv]
  exact TauCeti.mem_subdifferential_innerₗ_iff.symm

/-- Guarded infimal-distance characterization of the subdifferential lower bound: when
`limitingSubdiff φ x` is nonempty and `0 ≤ c`, `1 ≤ c * ‖ξ‖` holds for all
`ξ ∈ limitingSubdiff φ x` if and only if `1 ≤ c * Metric.infDist 0 (limitingSubdiff φ x)`. -/
theorem infDist_zero_limitingSubdiff_iff_forall_le {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → EReal} {x : E} {c : ℝ}
    (hne : (limitingSubdiff φ x).Nonempty) (hc : 0 ≤ c) :
    (∀ ξ ∈ limitingSubdiff φ x, 1 ≤ c * ‖ξ‖) ↔
      1 ≤ c * Metric.infDist (0 : E →L[ℝ] ℝ) (limitingSubdiff φ x) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rcases hne with ⟨ξ, hξ⟩
    constructor
    · intro h; have := h ξ hξ; norm_num at this
    · intro h; norm_num at h
  · constructor
    · intro h
      have hinv : c⁻¹ ≤ Metric.infDist (0 : E →L[ℝ] ℝ) (limitingSubdiff φ x) := by
        rw [Metric.le_infDist hne]
        intro ξ hξ
        rw [dist_zero_left]
        exact (inv_le_iff_one_le_mul₀' hc_pos).2 (h ξ hξ)
      exact (inv_le_iff_one_le_mul₀' hc_pos).1 hinv
    · intro h ξ hξ
      have hle : Metric.infDist (0 : E →L[ℝ] ℝ) (limitingSubdiff φ x) ≤ ‖ξ‖ := by
        simpa [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : E →L[ℝ] ℝ)) hξ
      exact h.trans (mul_le_mul_of_nonneg_left hle hc_pos.le)

/-- The Fréchet–Riesz isometry `InnerProductSpace.toDual ℝ H` preserves the distance from `0` to
any subset `S : Set H`. -/
theorem infDist_zero_image_toDual {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (S : Set H) :
    Metric.infDist (0 : H →L[ℝ] ℝ) (InnerProductSpace.toDual ℝ H '' S) =
      Metric.infDist (0 : H) S := by
  simpa using Metric.infDist_image (InnerProductSpace.toDual ℝ H).isometry (x := (0 : H)) (t := S)

end ConvexAndHilbert

/-! ### Exact First-Coordinate Projection Rules and `WithLp 2` Product Transport -/

section ProjectionCalculus

/-- Exact first-coordinate projection characterization of `frechetSubdiff` on `E₁ × E₂`. -/
theorem mem_frechetSubdiff_comp_fst_iff {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ₁ : E₁ → EReal} {x₁ : E₁} {x₂ : E₂} {ζ : (E₁ × E₂) →L[ℝ] ℝ} :
    ζ ∈ frechetSubdiff (fun p : E₁ × E₂ ↦ φ₁ p.1) (x₁, x₂) ↔
      ζ.comp (ContinuousLinearMap.inl ℝ E₁ E₂) ∈ frechetSubdiff φ₁ x₁ ∧
        ζ.comp (ContinuousLinearMap.inr ℝ E₁ E₂) = 0 := by
  constructor
  · intro h
    refine ⟨⟨h.1, h.2.1, fun ε hε ↦ ?_⟩, ?_⟩
    · have hcont : ContinuousAt (fun y₁ : E₁ ↦ (y₁, x₂)) x₁ :=
        continuousAt_id.prodMk continuousAt_const
      filter_upwards [hcont.eventually (h.2.2 ε hε)] with y₁ hy₁
      have hsub : (y₁, x₂) - (x₁, x₂) = ContinuousLinearMap.inl ℝ E₁ E₂ (y₁ - x₁) := by
        ext <;> simp
      have hnorm : ‖(y₁, x₂) - (x₁, x₂)‖ = ‖y₁ - x₁‖ := by
        rw [Prod.norm_def]; simp
      rw [hnorm, hsub] at hy₁
      exact hy₁
    · ext w
      change ζ (0, w) = 0
      have hle : ∀ v : E₂, ζ (0, v) ≤ 0 := fun v ↦ by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        have hε : 0 < δ / (‖v‖ + 1) := div_pos hδ (by positivity)
        obtain ⟨r, hr, hball⟩ :=
          (mem_frechetSubdiff_iff_exists_pos.1 h).2.2 (δ / (‖v‖ + 1)) hε
        let t : ℝ := r / (2 * (‖v‖ + 1))
        have ht_pos : 0 < t := div_pos hr (by positivity)
        have htv : ‖(x₁, x₂ + t • v) - (x₁, x₂)‖ < r := by
          have heq : (x₁, x₂ + t • v) - (x₁, x₂) = (0, t • v) := by ext <;> simp
          rw [heq, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
            Real.norm_of_nonneg ht_pos.le]
          calc t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith [ht_pos]
            _ = r / 2 := by dsimp [t]; field_simp
            _ < r := half_lt_self hr
        have hineq := hball (x₁, x₂ + t • v) htv
        have heq : (x₁, x₂ + t • v) - (x₁, x₂) = t • (0, v) := by ext <;> simp
        rw [heq, ζ.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le,
          Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at hineq
        dsimp only at hineq
        have hbot : φ₁ x₁ ≠ ⊥ := h.1
        have htop : φ₁ x₁ ≠ ⊤ := h.2.1
        conv_rhs at hineq => rw [← EReal.coe_toReal htop hbot]
        rw [EReal.coe_le_coe_iff] at hineq
        have hstep : t * ζ (0, v) ≤ t * ((δ / (‖v‖ + 1)) * ‖v‖) := by linarith
        rw [mul_le_mul_iff_right₀ ht_pos] at hstep
        have hbound : (δ / (‖v‖ + 1)) * ‖v‖ ≤ δ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg v]
        linarith
      exact le_antisymm (hle w) (by
        have hneg := hle (-w)
        have hpair : ((0 : E₁), -w) = -((0 : E₁), w) := by ext <;> simp
        rw [hpair, ζ.map_neg] at hneg
        linarith)
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁.1, h₁.2.1, fun ε hε ↦ ?_⟩
    filter_upwards [(continuous_fst.continuousAt (x := (x₁, x₂))).eventually (h₁.2.2 ε hε)] with
      p hp
    have hsplit : p - (x₁, x₂) =
        ContinuousLinearMap.inl ℝ E₁ E₂ (p.1 - x₁) +
          ContinuousLinearMap.inr ℝ E₁ E₂ (p.2 - x₂) := by
      ext <;> simp
    have hζ : ζ (p - (x₁, x₂)) = ζ.comp (ContinuousLinearMap.inl ℝ E₁ E₂) (p.1 - x₁) := by
      rw [hsplit, map_add]
      have hzero : ζ (ContinuousLinearMap.inr ℝ E₁ E₂ (p.2 - x₂)) = 0 :=
        congrArg (· (p.2 - x₂)) h₂
      rw [hzero, add_zero]; rfl
    refine le_trans ?_ hp
    rw [EReal.coe_le_coe_iff, hζ]
    have hle : ‖p.1 - x₁‖ ≤ ‖p - (x₁, x₂)‖ := norm_fst_le (p - (x₁, x₂))
    nlinarith

/-- Exact first-coordinate projection characterization of `limitingSubdiff` on `E₁ × E₂`. -/
theorem mem_limitingSubdiff_comp_fst_iff {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ₁ : E₁ → EReal} {x₁ : E₁} {x₂ : E₂} {ζ : (E₁ × E₂) →L[ℝ] ℝ} :
    ζ ∈ limitingSubdiff (fun p : E₁ × E₂ ↦ φ₁ p.1) (x₁, x₂) ↔
      ζ.comp (ContinuousLinearMap.inl ℝ E₁ E₂) ∈ limitingSubdiff φ₁ x₁ ∧
        ζ.comp (ContinuousLinearMap.inr ℝ E₁ E₂) = 0 := by
  constructor
  · rintro ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
    have hcomp_inl : Continuous (fun ω : (E₁ × E₂) →L[ℝ] ℝ ↦
        ω.comp (ContinuousLinearMap.inl ℝ E₁ E₂)) :=
      ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip
        (ContinuousLinearMap.inl ℝ E₁ E₂)).continuous
    have hcomp_inr : Continuous (fun ω : (E₁ × E₂) →L[ℝ] ℝ ↦
        ω.comp (ContinuousLinearMap.inr ℝ E₁ E₂)) :=
      ((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) ℝ).flip
        (ContinuousLinearMap.inr ℝ E₁ E₂)).continuous
    refine ⟨⟨hbot, htop, fun n ↦ (u n).1, fun n ↦ (η n).comp (ContinuousLinearMap.inl ℝ E₁ E₂),
      fun n ↦ (mem_frechetSubdiff_comp_fst_iff.1 (hmem n)).1,
      (continuous_fst.tendsto (x₁, x₂)).comp hu, hval, (hcomp_inl.tendsto ζ).comp hη⟩, ?_⟩
    have hlim_inr : Tendsto (fun n ↦ (η n).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) atTop
        (𝓝 (ζ.comp (ContinuousLinearMap.inr ℝ E₁ E₂))) :=
      (hcomp_inr.tendsto ζ).comp hη
    have hzero : ∀ n, (η n).comp (ContinuousLinearMap.inr ℝ E₁ E₂) = 0 := fun n ↦
      (mem_frechetSubdiff_comp_fst_iff.1 (hmem n)).2
    exact tendsto_nhds_unique hlim_inr (tendsto_const_nhds.congr fun n ↦ (hzero n).symm)
  · rintro ⟨⟨hbot, htop, u₁, η₁, hmem₁, hu₁, hval₁, hη₁⟩, h₂⟩
    have hcomp_fst : Continuous (fun ω : E₁ →L[ℝ] ℝ ↦
        ω.comp (ContinuousLinearMap.fst ℝ E₁ E₂)) :=
      ((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₁ ℝ).flip
        (ContinuousLinearMap.fst ℝ E₁ E₂)).continuous
    have hζ_eq : (ζ.comp (ContinuousLinearMap.inl ℝ E₁ E₂)).comp
        (ContinuousLinearMap.fst ℝ E₁ E₂) = ζ := by
      apply ContinuousLinearMap.ext
      intro p
      have hsplit : p = ContinuousLinearMap.inl ℝ E₁ E₂ p.1 +
          ContinuousLinearMap.inr ℝ E₁ E₂ p.2 := by ext <;> simp
      conv_rhs => rw [hsplit, map_add]
      have hzero : ζ (ContinuousLinearMap.inr ℝ E₁ E₂ p.2) = 0 := congrArg (· p.2) h₂
      rw [hzero, add_zero]
      rfl
    refine ⟨hbot, htop, fun n ↦ (u₁ n, x₂),
      fun n ↦ (η₁ n).comp (ContinuousLinearMap.fst ℝ E₁ E₂), fun n ↦ ?_,
      hu₁.prodMk_nhds tendsto_const_nhds, hval₁,
      hζ_eq ▸ (hcomp_fst.tendsto (ζ.comp (ContinuousLinearMap.inl ℝ E₁ E₂))).comp hη₁⟩
    rw [mem_frechetSubdiff_comp_fst_iff]
    refine ⟨?_, ?_⟩
    · have : ((η₁ n).comp (ContinuousLinearMap.fst ℝ E₁ E₂)).comp
          (ContinuousLinearMap.inl ℝ E₁ E₂) = η₁ n := by ext v; rfl
      rw [this]; exact hmem₁ n
    · ext v; simp

/-- Exact first-coordinate projection characterization of `limitingSubdiff` on
`WithLp 2 (E₁ × E₂)`. -/
theorem mem_limitingSubdiff_withLp_fst_iff {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ₁ : E₁ → EReal} {z : WithLp 2 (E₁ × E₂)} {ζ : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ} :
    ζ ∈ limitingSubdiff (fun w : WithLp 2 (E₁ × E₂) ↦ φ₁ w.fst) z ↔
      ζ.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm :
          E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) ∈
        limitingSubdiff φ₁ z.fst ∧
      ζ.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm :
          E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) = 0 := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂
  have hfun : (fun w : WithLp 2 (E₁ × E₂) ↦ φ₁ w.fst) = (fun p : E₁ × E₂ ↦ φ₁ p.1) ∘ e := rfl
  have hζ : (ζ.comp (e.symm : E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂))).comp
      (e : WithLp 2 (E₁ × E₂) →L[ℝ] E₁ × E₂) = ζ := by
    ext w; simp [e]
  have hstep : ζ ∈ limitingSubdiff (fun w : WithLp 2 (E₁ × E₂) ↦ φ₁ w.fst) z ↔
      ζ.comp (e.symm : E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)) ∈
        limitingSubdiff (fun p : E₁ × E₂ ↦ φ₁ p.1) (e z) := by
    conv_lhs => rw [← hζ, hfun]
    exact mem_limitingSubdiff_comp_continuousLinearEquiv e
  rw [hstep, show e z = (z.fst, z.snd) from rfl, mem_limitingSubdiff_comp_fst_iff]
  simp only [ContinuousLinearMap.comp_assoc, e]

/-- Exact characterization of `limitingSubdiff` for a first-coordinate extended-real functional
perturbed by a `C¹` function `q : WithLp 2 (E₁ × E₂) → ℝ`. -/
theorem mem_limitingSubdiff_withLp_fst_add_coe_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ : E₁ → EReal} {q : WithLp 2 (E₁ × E₂) → ℝ} {z : WithLp 2 (E₁ × E₂)}
    {ζ : WithLp 2 (E₁ × E₂) →L[ℝ] ℝ} (hq : ContDiffAt ℝ 1 q z) :
    ζ ∈ limitingSubdiff (fun w : WithLp 2 (E₁ × E₂) ↦ φ w.fst + (q w : EReal)) z ↔
      (ζ - fderiv ℝ q z).comp (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm :
          E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) ∈
        limitingSubdiff φ z.fst ∧
      ζ.comp (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm :
          E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) =
      (fderiv ℝ q z).comp (((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm :
          E₁ × E₂ →L[ℝ] WithLp 2 (E₁ × E₂)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) := by
  rw [mem_limitingSubdiff_add_coe_iff_of_contDiffAt hq, mem_limitingSubdiff_withLp_fst_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [ContinuousLinearMap.sub_comp, sub_eq_zero]

end ProjectionCalculus

/-! ### Noncritical Automatic KL and the Subdifferential Łojasiewicz Exponent -/

section LojasiewiczExponent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_pos_norm_lower_bound_of_zero_notMem_limitingSubdiff
    {φ : E → EReal} {x₀ : E}
    (hbot : φ x₀ ≠ ⊥) (htop : φ x₀ ≠ ⊤)
    (h0 : (0 : E →L[ℝ] ℝ) ∉ limitingSubdiff φ x₀) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), ∃ m > (0 : ℝ),
      ∀ y ∈ Metric.ball x₀ r, φ y ≠ ⊥ → φ y ≠ ⊤ →
        (φ y).toReal ∈ Set.Ioo (φ x₀).toReal ((φ x₀).toReal + η) →
        ∀ ξ ∈ limitingSubdiff φ y, m ≤ ‖ξ‖ := by
  by_contra! hfail
  have hex (n : ℕ) : ∃ y ξ, y ∈ Metric.ball x₀ (1 / ((n : ℝ) + 1)) ∧
      (φ y).toReal ∈ Set.Ioo (φ x₀).toReal ((φ x₀).toReal + 1 / ((n : ℝ) + 1)) ∧
      ξ ∈ limitingSubdiff φ y ∧ ‖ξ‖ < 1 / ((n : ℝ) + 1) := by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨y, hy_ball, _, _, hy_val, ξ, hξ, hnorm⟩ := hfail _ hn _ hn _ hn
    exact ⟨y, ξ, hy_ball, hy_val, hξ, hnorm⟩
  choose u ξ hu_ball hval hξ_mem hξ_norm using hex
  have hu : Tendsto u atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun n hn ↦ (hu_ball n).trans_le (le_trans ?_ hK.le)⟩
    gcongr
  have hφ : Tendsto (fun n ↦ (φ (u n)).toReal) atTop (𝓝 (φ x₀).toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 (hval n).1)]
    have hlt : (φ (u n)).toReal - (φ x₀).toReal < 1 / ((n : ℝ) + 1) := by linarith [(hval n).2]
    exact hlt.trans_le (le_trans (by gcongr) hK.le)
  have hξ_lim : Tendsto ξ atTop (𝓝 (0 : E →L[ℝ] ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    exact (hξ_norm n).trans_le (le_trans (by gcongr) hK.le)
  exact h0 (mem_limitingSubdiff_of_tendsto hbot htop hξ_mem hu hφ hξ_lim)

/-- **Automatic KL at noncritical points**: if `φ x₀` is finite and `0 ∉ limitingSubdiff φ x₀`,
then `φ` satisfies `HasLocalSubdiffKLAt φ x₀` with a linear desingularizing profile
`TauCeti.lojasiewiczProfile c 0`. -/
theorem hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff {φ : E → EReal} {x₀ : E}
    (hbot : φ x₀ ≠ ⊥) (htop : φ x₀ ≠ ⊤)
    (h0 : (0 : E →L[ℝ] ℝ) ∉ limitingSubdiff φ x₀) :
    HasLocalSubdiffKLAt φ x₀ := by
  obtain ⟨r, hr, η, hη, m, hm, hbound⟩ :=
    exists_pos_norm_lower_bound_of_zero_notMem_limitingSubdiff hbot htop h0
  refine ⟨hbot, htop, Metric.ball x₀ r, Metric.ball_mem_nhds x₀ hr,
    η, TauCeti.lojasiewiczProfile m⁻¹ 0,
    TauCeti.isDesingularizingOn_lojasiewiczProfile hη (inv_pos.2 hm) ⟨le_rfl, zero_lt_one⟩,
    fun y hy hybot hytop hyval ξ hξ ↦ ?_⟩
  rw [TauCeti.deriv_lojasiewiczProfile zero_lt_one (sub_pos.2 hyval.1), neg_zero,
    Real.rpow_zero, mul_one]
  calc (1 : ℝ) = m⁻¹ * m := (inv_mul_cancel₀ hm.ne').symm
    _ ≤ m⁻¹ * ‖ξ‖ :=
      mul_le_mul_of_nonneg_left (hbound y hy hybot hytop hyval ξ hξ) (inv_pos.2 hm).le

/-- An extended-real functional `φ : E → EReal` has the *subdifferential Łojasiewicz property
with exponent `θ ∈ (0, 1)` at `x₀`* if `φ x₀` is finite and `φ` satisfies the subdifferential KL
inequality near `x₀` with power desingularizing profile `TauCeti.lojasiewiczProfile c θ` for some
`c > 0` and horizon `η > 0`. -/
def HasSubdiffLojasiewiczAt (φ : E → EReal) (x₀ : E) (θ : ℝ) : Prop :=
  θ ∈ Set.Ioo 0 1 ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
    ∃ U ∈ 𝓝 x₀, ∃ η c : ℝ, 0 < c ∧
      SatisfiesSubdiffKLOn φ U (φ x₀).toReal η (TauCeti.lojasiewiczProfile c θ)

/-- Definitional unfolding of `VariationalAnalysis.HasSubdiffLojasiewiczAt`. -/
theorem hasSubdiffLojasiewiczAt_def (φ : E → EReal) (x₀ : E) (θ : ℝ) :
    HasSubdiffLojasiewiczAt φ x₀ θ =
      (θ ∈ Set.Ioo 0 1 ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η c : ℝ, 0 < c ∧
          SatisfiesSubdiffKLOn φ U (φ x₀).toReal η (TauCeti.lojasiewiczProfile c θ)) := rfl

/-- Simplification equivalence for `VariationalAnalysis.HasSubdiffLojasiewiczAt`. -/
@[simp, grind =]
theorem hasSubdiffLojasiewiczAt_iff {φ : E → EReal} {x₀ : E} {θ : ℝ} :
    HasSubdiffLojasiewiczAt φ x₀ θ ↔
      θ ∈ Set.Ioo 0 1 ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η c : ℝ, 0 < c ∧
          SatisfiesSubdiffKLOn φ U (φ x₀).toReal η (TauCeti.lojasiewiczProfile c θ) := Iff.rfl

/-- Textbook negative-exponent characterization of `HasSubdiffLojasiewiczAt`:
`1 ≤ c * (1 - θ) * ((φ y).toReal - (φ x₀).toReal) ^ (-θ) * ‖ξ‖` on a neighborhood of `x₀`. -/
theorem hasSubdiffLojasiewiczAt_iff_exists_mul_rpow {φ : E → EReal} {x₀ : E} {θ : ℝ} :
    HasSubdiffLojasiewiczAt φ x₀ θ ↔
      θ ∈ Set.Ioo 0 1 ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
          ∀ y ∈ U, φ y ≠ ⊥ → φ y ≠ ⊤ →
            (φ y).toReal ∈ Set.Ioo (φ x₀).toReal ((φ x₀).toReal + η) →
            ∀ ξ ∈ limitingSubdiff φ y,
              1 ≤ c * (1 - θ) * ((φ y).toReal - (φ x₀).toReal) ^ (-θ) * ‖ξ‖ := by
  constructor
  · rintro ⟨hθ, hbot, htop, U, hU, η, c, hc, hdes, hkl⟩
    have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
    refine ⟨hθ, hbot, htop, U, hU, η, hdes.eta_pos, c / (1 - θ), div_pos hc h1θ,
      fun y hy hybot hytop hyval ξ hξ ↦ ?_⟩
    have h1 := hkl y hy hybot hytop hyval ξ hξ
    rw [TauCeti.deriv_lojasiewiczProfile hθ.2 (sub_pos.2 hyval.1)] at h1
    rwa [div_mul_cancel₀ c h1θ.ne']
  · rintro ⟨hθ, hbot, htop, U, hU, η, hη, c, hc, hkl⟩
    have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
    refine ⟨hθ, hbot, htop, U, hU, η, c * (1 - θ), mul_pos hc h1θ,
      TauCeti.isDesingularizingOn_lojasiewiczProfile hη (mul_pos hc h1θ) ⟨hθ.1.le, hθ.2⟩,
      fun y hy hybot hytop hyval ξ hξ ↦ ?_⟩
    rw [TauCeti.deriv_lojasiewiczProfile hθ.2 (sub_pos.2 hyval.1)]
    exact hkl y hy hybot hytop hyval ξ hξ

/-- Textbook positive-exponent gradient-bound characterization of `HasSubdiffLojasiewiczAt`:
`c * ((φ y).toReal - (φ x₀).toReal) ^ θ ≤ ‖ξ‖` on a neighborhood of `x₀`. -/
theorem hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm {φ : E → EReal} {x₀ : E} {θ : ℝ} :
    HasSubdiffLojasiewiczAt φ x₀ θ ↔
      θ ∈ Set.Ioo 0 1 ∧ φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧
        ∃ U ∈ 𝓝 x₀, ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
          ∀ y ∈ U, φ y ≠ ⊥ → φ y ≠ ⊤ →
            (φ y).toReal ∈ Set.Ioo (φ x₀).toReal ((φ x₀).toReal + η) →
            ∀ ξ ∈ limitingSubdiff φ y,
              c * ((φ y).toReal - (φ x₀).toReal) ^ θ ≤ ‖ξ‖ := by
  constructor
  · rintro ⟨hθ, hbot, htop, U, hU, η, c, hc, hdes, hkl⟩
    refine ⟨hθ, hbot, htop, U, hU, η, hdes.eta_pos, c⁻¹, inv_pos.2 hc,
      fun y hy hybot hytop hyval ξ hξ ↦ ?_⟩
    set t : ℝ := (φ y).toReal - (φ x₀).toReal
    have ht_pos : 0 < t := sub_pos.2 hyval.1
    have htθ_pos : 0 < t ^ θ := Real.rpow_pos_of_pos ht_pos θ
    have h1 := hkl y hy hybot hytop hyval ξ hξ
    rw [TauCeti.deriv_lojasiewiczProfile hθ.2 ht_pos, Real.rpow_neg ht_pos.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos (inv_pos.2 hc) htθ_pos).le
    have hlhs : c⁻¹ * t ^ θ * (c * (t ^ θ)⁻¹ * ‖ξ‖) = ‖ξ‖ := by
      field_simp [hc.ne', htθ_pos.ne']
    linarith
  · rintro ⟨hθ, hbot, htop, U, hU, η, hη, c, hc, hkl⟩
    refine ⟨hθ, hbot, htop, U, hU, η, c⁻¹, inv_pos.2 hc,
      TauCeti.isDesingularizingOn_lojasiewiczProfile hη (inv_pos.2 hc) ⟨hθ.1.le, hθ.2⟩,
      fun y hy hybot hytop hyval ξ hξ ↦ ?_⟩
    set t : ℝ := (φ y).toReal - (φ x₀).toReal
    have ht_pos : 0 < t := sub_pos.2 hyval.1
    have htθ_pos : 0 < t ^ θ := Real.rpow_pos_of_pos ht_pos θ
    rw [TauCeti.deriv_lojasiewiczProfile hθ.2 ht_pos, Real.rpow_neg ht_pos.le]
    have h1 := hkl y hy hybot hytop hyval ξ hξ
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos (inv_pos.2 hc) (inv_pos.2 htθ_pos)).le
    have hcancel : c⁻¹ * (t ^ θ)⁻¹ * (c * t ^ θ) = 1 := by
      field_simp [hc.ne', htθ_pos.ne']
    linarith

/-- Having the subdifferential Łojasiewicz property at `x₀` with exponent `θ` implies
`HasLocalSubdiffKLAt φ x₀`. -/
theorem HasSubdiffLojasiewiczAt.hasLocalSubdiffKLAt {φ : E → EReal} {x₀ : E} {θ : ℝ}
    (h : HasSubdiffLojasiewiczAt φ x₀ θ) :
    HasLocalSubdiffKLAt φ x₀ := by
  rcases h with ⟨_, hbot, htop, U, hU, η, c, _, hsat⟩
  exact ⟨hbot, htop, U, hU, η, TauCeti.lojasiewiczProfile c θ, hsat⟩

/-- **Exponent monotonicity**: if `φ` has the subdifferential Łojasiewicz property at `x₀` with
exponent `θ₁`, then it also has the property with any larger exponent `θ₂ ∈ [θ₁, 1)`. -/
theorem HasSubdiffLojasiewiczAt.mono_exponent {φ : E → EReal} {x₀ : E} {θ₁ θ₂ : ℝ}
    (h : HasSubdiffLojasiewiczAt φ x₀ θ₁) (hle : θ₁ ≤ θ₂) (hlt : θ₂ < 1) :
    HasSubdiffLojasiewiczAt φ x₀ θ₂ := by
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm] at h ⊢
  rcases h with ⟨hθ₁, hbot, htop, U, hU, η, hη, c, hc, hkl⟩
  refine ⟨⟨hθ₁.1.trans_le hle, hlt⟩, hbot, htop, U, hU, min η 1, lt_min hη zero_lt_one, c, hc,
    fun y hy hybot hytop hyval ξ hξ ↦ ?_⟩
  set t : ℝ := (φ y).toReal - (φ x₀).toReal
  have ht_pos : 0 < t := sub_pos.2 hyval.1
  have ht_le1 : t ≤ 1 := by linarith [hyval.2, min_le_right η 1]
  have hyval' : (φ y).toReal ∈ Set.Ioo (φ x₀).toReal ((φ x₀).toReal + η) :=
    ⟨hyval.1, by linarith [hyval.2, min_le_left η 1]⟩
  calc c * t ^ θ₂ ≤ c * t ^ θ₁ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 hle) hc.le
    _ ≤ ‖ξ‖ := hkl y hy hybot hytop hyval' ξ hξ

/-- Every noncritical point with finite value satisfies `HasSubdiffLojasiewiczAt φ x₀ θ` for every
exponent `θ ∈ (0, 1)`. -/
theorem hasSubdiffLojasiewiczAt_of_zero_notMem_limitingSubdiff {φ : E → EReal} {x₀ : E} {θ : ℝ}
    (hbot : φ x₀ ≠ ⊥) (htop : φ x₀ ≠ ⊤)
    (h0 : (0 : E →L[ℝ] ℝ) ∉ limitingSubdiff φ x₀) (hθ : θ ∈ Set.Ioo 0 1) :
    HasSubdiffLojasiewiczAt φ x₀ θ := by
  obtain ⟨r, hr, η, hη, m, hm, hbound⟩ :=
    exists_pos_norm_lower_bound_of_zero_notMem_limitingSubdiff hbot htop h0
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨hθ, hbot, htop, Metric.ball x₀ r, Metric.ball_mem_nhds x₀ hr,
    min η 1, lt_min hη zero_lt_one, m, hm, fun y hy hybot hytop hyval ξ hξ ↦ ?_⟩
  set t : ℝ := (φ y).toReal - (φ x₀).toReal
  have ht_pos : 0 < t := sub_pos.2 hyval.1
  have ht_le1 : t ≤ 1 := by linarith [hyval.2, min_le_right η 1]
  have hyval' : (φ y).toReal ∈ Set.Ioo (φ x₀).toReal ((φ x₀).toReal + η) :=
    ⟨hyval.1, by linarith [hyval.2, min_le_left η 1]⟩
  calc m * t ^ θ ≤ m * 1 :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_one ht_pos.le ht_le1 hθ.1.le) hm.le
    _ = m := mul_one m
    _ ≤ ‖ξ‖ := hbound y hy hybot hytop hyval' ξ hξ

private lemma hasSubdiffLojasiewiczAt_comp_continuousLinearEquiv_of {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {ψ : B → EReal} (f : A ≃L[ℝ] B) {a : A} {θ : ℝ}
    (h : HasSubdiffLojasiewiczAt ψ (f a) θ) :
    HasSubdiffLojasiewiczAt (ψ ∘ f) a θ := by
  rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm] at h ⊢
  rcases h with ⟨hθ, hbot, htop, U, hU, η, hη, c, hc, hkl⟩
  let C : ℝ := ‖(f.symm : B →L[ℝ] A)‖ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨hθ, hbot, htop, f ⁻¹' U, (f.continuous.continuousAt (x := a)).preimage_mem_nhds hU,
    η, hη, c / C, div_pos hc hC_pos, fun y hy hybot hytop hyval ζ hζ ↦ ?_⟩
  dsimp only [Function.comp_apply] at hybot hytop hyval ⊢
  set ξ : B →L[ℝ] ℝ := ζ.comp (f.symm : B →L[ℝ] A)
  have hξ_comp : ξ.comp (f : A →L[ℝ] B) = ζ := by ext v; simp [ξ]
  have hξ_mem : ξ ∈ limitingSubdiff ψ (f y) :=
    (mem_limitingSubdiff_comp_continuousLinearEquiv f).1 (by rwa [hξ_comp])
  have h1 := hkl (f y) hy hybot hytop hyval ξ hξ_mem
  have hnorm : ‖ξ‖ ≤ C * ‖ζ‖ := by
    calc ‖ξ‖ ≤ ‖ζ‖ * ‖(f.symm : B →L[ℝ] A)‖ := ζ.opNorm_comp_le (f.symm : B →L[ℝ] A)
      _ = ‖(f.symm : B →L[ℝ] A)‖ * ‖ζ‖ := mul_comm _ _
      _ ≤ C * ‖ζ‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg ζ)
  rw [div_mul_eq_mul_div, div_le_iff₀ hC_pos, mul_comm ‖ζ‖ C]
  exact h1.trans hnorm

/-- Linear-homeomorphism invariance of `HasSubdiffLojasiewiczAt`. -/
theorem hasSubdiffLojasiewiczAt_comp_continuousLinearEquiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → EReal} (e : E ≃L[ℝ] F) {x : E} {θ : ℝ} :
    HasSubdiffLojasiewiczAt (φ ∘ e) x θ ↔ HasSubdiffLojasiewiczAt φ (e x) θ := by
  refine ⟨fun h ↦ ?_, hasSubdiffLojasiewiczAt_comp_continuousLinearEquiv_of e⟩
  have hback := hasSubdiffLojasiewiczAt_comp_continuousLinearEquiv_of (ψ := φ ∘ e) e.symm
    (a := e x) (by rwa [ContinuousLinearEquiv.symm_apply_apply])
  have hcomp_eq : (φ ∘ e) ∘ e.symm = φ := by ext y; simp
  rwa [hcomp_eq] at hback

end LojasiewiczExponent

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness for `HasSubdiffLojasiewiczAt`: the quadratic functional
`x ↦ x ^ 2` on `ℝ` has critical point `0` and satisfies `HasSubdiffLojasiewiczAt` at `0` with
Łojasiewicz exponent `1 / 2`. -/
theorem exists_nontrivial_hasSubdiffLojasiewiczAt :
    ∃ (φ : ℝ → EReal) (x₀ : ℝ),
      (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff φ x₀ ∧ HasSubdiffLojasiewiczAt φ x₀ (1 / 2) := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2
  let φ : ℝ → EReal := fun t ↦ (g t : EReal)
  have hg_cd : ∀ y : ℝ, ContDiffAt ℝ 1 g y := fun y ↦ (contDiff_id.pow 2).contDiffAt
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (2 * y) y := fun y ↦ by
    simpa [g] using hasDerivAt_pow 2 y
  refine ⟨φ, 0, ?_, ?_⟩
  · rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (hg_cd 0), Set.mem_singleton_iff,
      (hg_deriv 0).hasFDerivAt.fderiv]
    ext
    simp
  · rw [hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, EReal.coe_ne_bot _, EReal.coe_ne_top _,
      Set.univ, Filter.univ_mem, 1, zero_lt_one, 2, by norm_num,
      fun y _ _ _ _ ξ hξ ↦ ?_⟩
    rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (hg_cd y), Set.mem_singleton_iff] at hξ
    have hξ1 : ξ 1 = 2 * y := by
      rw [hξ, (hg_deriv y).hasFDerivAt.fderiv]
      simp
    have hnorm : 2 * |y| ≤ ‖ξ‖ := by
      have h1 : ‖ξ 1‖ ≤ ‖ξ‖ * ‖(1 : ℝ)‖ := ξ.le_opNorm 1
      rw [hξ1, norm_one, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        at h1
      exact h1
    have hrpow : ((φ y).toReal - (φ 0).toReal) ^ (1 / 2 : ℝ) = |y| := by
      simp only [φ, g, EReal.toReal_coe, zero_pow two_ne_zero, sub_zero,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    rw [hrpow]
    exact hnorm

/-- `[Nontrivial]` negative witness for `HasSubdiffLojasiewiczAt`: there exists `φ : ℝ → EReal`
with nonempty `limitingSubdiff φ 0` that fails `HasSubdiffLojasiewiczAt φ 0 θ` for every `θ : ℝ`.
-/
theorem exists_nontrivial_not_hasSubdiffLojasiewiczAt :
    ∃ φ : ℝ → EReal,
      (limitingSubdiff φ 0).Nonempty ∧ ∀ θ : ℝ, ¬ HasSubdiffLojasiewiczAt φ 0 θ := by
  obtain ⟨φ, hne, hnot, _⟩ := exists_nontrivial_not_isSubdiffKLFun
  exact ⟨φ, hne, fun _ h ↦ hnot h.hasLocalSubdiffKLAt⟩

end Witnesses

end VariationalAnalysis
