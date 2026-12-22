/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MetricRegularity.MetricCIncrease

import PaperLib.Optimization.MetricRegularity.ScaledProduct
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Semicontinuity.Michael

/-!
# Inclusion Error Bounds, Continuous Selections, and Linear Fan Regularity

This module establishes semicontinuity of the one-sided excess functional, global error bounds and
Michael continuous selections for parametric convex set-valued inclusion problems
$F(p, x) \subseteq C$, metric $C$-increase bounds for linear and parametric fans, and non-vacuity
benchmarks on $\mathbb{R}$:

1. **Excess semicontinuity and core closedness**:
   `VariationalAnalysis.lowerSemicontinuousAt_eExcess`,
   `VariationalAnalysis.lowerSemicontinuous_eExcess`,
   `VariationalAnalysis.isClosed_core_of_lowerHemicontinuous`, and
   `VariationalAnalysis.IsHausdorffCUSCAt.upperSemicontinuousAt_eExcess`.
2. **Global error bounds and continuous selection**:
   `VariationalAnalysis.infEDist_core_le_eExcess_div`,
   `VariationalAnalysis.infDist_core_le_eExcess_div`,
   `VariationalAnalysis.nonempty_core_of_isCBounded`,
   `VariationalAnalysis.lowerHemicontinuous_core_of_parametric`, and
   `VariationalAnalysis.parametric_global_error_bound_and_continuous_selection`.
3. **Linear and parametric fans**: `VariationalAnalysis.fanMap`,
   `VariationalAnalysis.paramFanMap`, `VariationalAnalysis.hausdorffEDist_fanMap_le`,
   `VariationalAnalysis.exists_unit_closedBall_subset_biInter_preimage_of_nonempty_interior`,
   `VariationalAnalysis.exactCIncreaseBound_fanMap_ge`, and
   `VariationalAnalysis.problemCIncreaseInf_paramFanMap_ge`.

## Main declarations

- `VariationalAnalysis.lowerSemicontinuousAt_eExcess`,
  `VariationalAnalysis.lowerSemicontinuous_eExcess`,
  `VariationalAnalysis.isClosed_core_of_lowerHemicontinuous`,
  `VariationalAnalysis.IsHausdorffCUSCAt.upperSemicontinuousAt_eExcess`.
- `VariationalAnalysis.infEDist_core_le_eExcess_div`,
  `VariationalAnalysis.infDist_core_le_eExcess_div`,
  `VariationalAnalysis.nonempty_core_of_isCBounded`,
  `VariationalAnalysis.lowerHemicontinuous_core_of_parametric`,
  `VariationalAnalysis.parametric_global_error_bound_and_continuous_selection`.
- `VariationalAnalysis.fanMap`, `VariationalAnalysis.paramFanMap`,
  `VariationalAnalysis.isCConcave_fanMap`, `VariationalAnalysis.convex_fanMap`,
  `VariationalAnalysis.isCompact_fanMap`, `VariationalAnalysis.hausdorffEDist_fanMap_le`,
  `VariationalAnalysis.isCBounded_fanMap`, `VariationalAnalysis.isCConcave_paramFanMap`,
  `VariationalAnalysis.isCConcave_paramFanMap_snd`,
  `VariationalAnalysis.lowerHemicontinuous_paramFanMap_snd`,
  `VariationalAnalysis.isCBounded_paramFanMap`,
  `VariationalAnalysis.isHausdorffCUSC_paramFanMap_fst`,
  `VariationalAnalysis.exists_unit_closedBall_subset_biInter_preimage_of_nonempty_interior`,
  `VariationalAnalysis.exactCIncreaseBound_fanMap_ge`,
  `VariationalAnalysis.problemCIncreaseInf_paramFanMap_ge`.

## References

* Amos Uderzo, *Marginal Analysis of Convex Optimization Problems with Set-Valued Inclusion
  Constraints*, arXiv:2412.04155 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal Pointwise Topology

namespace VariationalAnalysis

/-! ### Excess Semicontinuity and Core Closedness -/

section ExcessSemicontinuity

/-- Lower hemicontinuity of `G` at `x₀` implies lower semicontinuity of `x ↦ eExcess (G x) C` at
`x₀`. -/
theorem lowerSemicontinuousAt_eExcess {X Y : Type*} [TopologicalSpace X] [PseudoEMetricSpace Y]
    {G : X → Set Y} {C : Set Y} {x₀ : X} (hG : LowerHemicontinuousAt G x₀) :
    LowerSemicontinuousAt (fun x ↦ eExcess (G x) C) x₀ := by
  intro β hβ
  obtain ⟨y₀, hy₀G, hy₀⟩ := lt_eExcess_iff.mp hβ
  rcases eq_or_ne (infEDist y₀ C) ⊤ with htop | hne_top
  · have hnhds := lowerHemicontinuousAt_iff.mp hG (Metric.eball y₀ 1) Metric.isOpen_eball
      ⟨y₀, hy₀G, Metric.mem_eball_self zero_lt_one⟩
    refine hnhds.mono fun x ⟨y, hyG, hyball⟩ ↦ ?_
    have hinf_top : infEDist y C = ⊤ := by
      have htri : (⊤ : ℝ≥0∞) ≤ edist y₀ y + infEDist y C := by
        simpa [htop] using infEDist_le_edist_add_infEDist (x := y₀) (y := y) (s := C)
      by_contra hne
      have hed_lt : edist y₀ y < 1 := by simpa [Metric.mem_eball, edist_comm] using hyball
      exact ((ENNReal.add_lt_top.mpr ⟨hed_lt.trans ENNReal.one_lt_top,
        lt_top_iff_ne_top.mpr hne⟩).not_ge htri)
    exact (by rw [hinf_top, ← htop]; exact hy₀ : β < infEDist y C).trans_le
      (infEDist_le_eExcess hyG)
  · set η : ℝ≥0∞ := (infEDist y₀ C - β) / 2
    have hη_pos : 0 < η := ENNReal.div_pos (tsub_pos_iff_lt.mpr hy₀).ne' (by norm_num)
    have hη_ne_top : η ≠ ⊤ :=
      ENNReal.div_ne_top (lt_of_le_of_lt tsub_le_self hne_top.lt_top).ne (by norm_num)
    have hsum_lt : β + η < infEDist y₀ C := lt_tsub_iff_left.mp (by
      simpa [η] using ENNReal.half_lt_self (tsub_pos_iff_lt.mpr hy₀).ne'
        (lt_of_le_of_lt tsub_le_self hne_top.lt_top).ne)
    have hnhds := lowerHemicontinuousAt_iff.mp hG (Metric.eball y₀ η) Metric.isOpen_eball
      ⟨y₀, hy₀G, Metric.mem_eball_self hη_pos⟩
    refine hnhds.mono fun x ⟨y, hyG, hyball⟩ ↦ ?_
    have hed_lt : edist y₀ y < η := by simpa [Metric.mem_eball, edist_comm] using hyball
    have hlt_add : β + η < infEDist y C + η := calc
      β + η < infEDist y₀ C := hsum_lt
      _ ≤ edist y₀ y + infEDist y C := infEDist_le_edist_add_infEDist
      _ ≤ infEDist y C + η := (add_le_add hed_lt.le le_rfl).trans_eq (add_comm _ _)
    exact ((ENNReal.add_lt_add_iff_right hη_ne_top).mp hlt_add).trans_le (infEDist_le_eExcess hyG)

/-- Global lower hemicontinuity of `G` implies lower semicontinuity of `x ↦ eExcess (G x) C`. -/
theorem lowerSemicontinuous_eExcess {X Y : Type*} [TopologicalSpace X] [PseudoEMetricSpace Y]
    {G : X → Set Y} {C : Set Y} (hG : LowerHemicontinuous G) :
    LowerSemicontinuous (fun x ↦ eExcess (G x) C) :=
  fun x₀ ↦ lowerSemicontinuousAt_eExcess (hG x₀)

/-- If `G` is lower hemicontinuous and `C` is closed, then `SetValuedMap.core G C` is closed. -/
theorem isClosed_core_of_lowerHemicontinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {G : X → Set Y} {C : Set Y} (hG : LowerHemicontinuous G) (hC : IsClosed C) :
    IsClosed (SetValuedMap.core G C) := by
  simpa [SetValuedMap.core_def, Iic] using lowerHemicontinuous_iff_isClosed_preimage_Iic.mp hG C hC

/-- Hausdorff $C$-upper semicontinuity of `G` at `p₀` implies upper semicontinuity of
`p ↦ eExcess (G p) C` at `p₀` when `C` is a convex cone containing `0`. -/
theorem IsHausdorffCUSCAt.upperSemicontinuousAt_eExcess {P Y : Type*} [TopologicalSpace P]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {G : P → Set Y} {C : Set Y} {p₀ : P}
    (hG : IsHausdorffCUSCAt G C p₀) (hCconv : Convex ℝ C) (hC0 : (0 : Y) ∈ C)
    (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) :
    UpperSemicontinuousAt (fun p ↦ eExcess (G p) C) p₀ := by
  intro y hy
  obtain ⟨r, hr0, hpr, hry⟩ := ENNReal.lt_iff_exists_real_btwn.mp hy
  let m : ℝ := (eExcess (G p₀) C).toReal
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hm_eq : ENNReal.ofReal m = eExcess (G p₀) C :=
    ENNReal.ofReal_toReal (hpr.trans ENNReal.ofReal_lt_top).ne
  have hm_lt : m < r := by
    by_contra! hle
    exact hpr.not_ge ((ENNReal.ofReal_le_ofReal hle).trans_eq hm_eq)
  let ε : ℝ := (r - m) / 2
  filter_upwards [isHausdorffCUSCAt_iff.mp hG ε (by dsimp [ε]; linarith)] with p hp
  calc
    eExcess (G p) C ≤ eExcess (G p) (G p₀ + C) + eExcess (G p₀ + C) C := eExcess_triangle _ _ _
    _ = eExcess (G p) (G p₀ + C) + eExcess (G p₀) C := by
        rw [eExcess_add_cone_eq (G p₀) hCconv hC0 hCcone]
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal m := add_le_add hp hm_eq.symm.le
    _ = ENNReal.ofReal (ε + m) := (ENNReal.ofReal_add (by dsimp [ε]; linarith) hm0).symm
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by dsimp [ε]; linarith)
    _ < y := hry

end ExcessSemicontinuity

/-! ### Global Error Bound and Michael Continuous Selection -/

section GlobalErrorBound

private lemma strongDual_opNorm_le_of_unit_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : StrongDual ℝ Y} {c : ℝ} (hc : 0 ≤ c) (h : ∀ w : Y, ‖w‖ ≤ 1 → g w ≤ c) : ‖g‖ ≤ c := by
  refine g.opNorm_le_bound hc fun y ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hpos := h (‖y‖⁻¹ • y) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne'])
    have hneg := h (-(‖y‖⁻¹ • y)) (by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
        inv_mul_cancel₀ hy_pos.ne'])
    rw [map_smul, smul_eq_mul] at hpos; rw [map_neg, map_smul, smul_eq_mul] at hneg
    have h1 := mul_le_mul_of_nonneg_left hpos hy_pos.le
    have h2 := mul_le_mul_of_nonneg_left hneg hy_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul] at h1
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul] at h2
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩

private lemma hahnBanach_cone_unit_dual {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set Y} (hC0 : (0 : Y) ∈ C) (hCconv : Convex ℝ C)
    (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C) {a : Y} {d₀ : ℝ}
    (hd₀ : 0 < d₀) (hdisj : Disjoint (Metric.ball a d₀) C) :
    ∃ g : StrongDual ℝ Y, ‖g‖ = 1 ∧ (∀ c ∈ C, g c ≤ 0) ∧ d₀ ≤ g a := by
  obtain ⟨f, γ, hf_ball, hf_C⟩ :=
    geometric_hahn_banach_open (convex_ball a d₀) isOpen_ball hCconv hdisj
  let yStar : StrongDual ℝ Y := -f
  have hy_ball : ∀ z ∈ Metric.ball a d₀, -γ < yStar z := fun z hz ↦ by
    simpa [yStar] using neg_lt_neg (hf_ball z hz)
  have hy_C_gamma : ∀ c ∈ C, yStar c ≤ -γ := fun c hc ↦ by
    simpa [yStar] using neg_le_neg (hf_C c hc)
  have hγ_nonneg : 0 ≤ -γ := by simpa using hy_C_gamma 0 hC0
  have hy_C : ∀ c ∈ C, yStar c ≤ 0 := fun c hc ↦ by
    by_contra! hpos
    have hle := hy_C_gamma (((-γ + 1) / yStar c) • c)
      (hCcone _ (div_nonneg (by linarith) hpos.le) c hc)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hle; linarith
  have hya_pos : 0 < yStar a := hγ_nonneg.trans_lt (hy_ball a (Metric.mem_ball_self hd₀))
  have hynorm_pos : 0 < ‖yStar‖ := norm_pos_iff.mpr (fun h0 ↦ by simp [h0] at hya_pos)
  let g : StrongDual ℝ Y := ‖yStar‖⁻¹ • yStar
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hynorm_pos.le),
      inv_mul_cancel₀ hynorm_pos.ne']
  have hg_C : ∀ c ∈ C, g c ≤ 0 := fun c hc ↦ by
    simpa [g, smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr hynorm_pos.le) (hy_C c hc)
  have hg_ball : ∀ z ∈ Metric.ball a d₀, 0 < g z := fun z hz ↦ by
    simpa [g, smul_eq_mul] using mul_pos (inv_pos.mpr hynorm_pos)
      (hγ_nonneg.trans_lt (hy_ball z hz))
  have hga_pos : 0 < g a := hg_ball a (Metric.mem_ball_self hd₀)
  have hga_ge : d₀ ≤ g a := by
    have hscale : ∀ t : ℝ, 1 < t → 1 ≤ (g a / d₀) * t := fun t ht ↦ by
      rw [← hg_norm]
      refine strongDual_opNorm_le_of_unit_le (by positivity) fun w hw ↦ ?_
      have hpos := hg_ball (a - (d₀ / t) • w) (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (div_pos hd₀ (zero_lt_one.trans ht)).le]
        exact (mul_le_of_le_one_right (div_pos hd₀ (zero_lt_one.trans ht)).le hw).trans_lt
          (div_lt_self hd₀ ht))
      rw [map_sub, map_smul, smul_eq_mul] at hpos
      have hmul : (d₀ / t) * g w < g a := by linarith
      calc
        g w = (t / d₀) * ((d₀ / t) * g w) := by field_simp [hd₀.ne', (zero_lt_one.trans ht).ne']
        _ ≤ (t / d₀) * g a := mul_le_mul_of_nonneg_left hmul.le (by positivity)
        _ = (g a / d₀) * t := by ring
    by_contra! hlt
    let t : ℝ := (1 + d₀ / g a) / 2
    have h1_lt : 1 < d₀ / g a := (one_lt_div hga_pos).mpr hlt
    have hbad := hscale t (by dsimp [t]; linarith)
    have hlt1 : (g a / d₀) * t < 1 := calc
      (g a / d₀) * t < (g a / d₀) * (d₀ / g a) :=
        mul_lt_mul_of_pos_left (by dsimp [t]; linarith) (by positivity)
      _ = 1 := by field_simp
    linarith
  exact ⟨g, hg_norm, hg_C, hga_ge⟩

/-- **Global error bound (extended-real form)**: on a complete metric space `X` and normed space `Y`
with closed convex cone `C` and lower hemicontinuous `G : X → Set Y`, if `1 < α` and
`ENNReal.ofReal α < mapCIncreaseInf G C`, then for every `x : X`,
`Metric.infEDist x (SetValuedMap.core G C) ≤ eExcess (G x) C / ENNReal.ofReal (α - 1)`. -/
theorem infEDist_core_le_eExcess_div {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Set Y} {C : Set Y} (hC0 : (0 : Y) ∈ C) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (hG : LowerHemicontinuous G) {α : ℝ} (hα : 1 < α)
    (hlt : ENNReal.ofReal α < mapCIncreaseInf G C) (x : X) :
    Metric.infEDist x (SetValuedMap.core G C) ≤ eExcess (G x) C / ENNReal.ofReal (α - 1) := by
  by_cases hx_core : G x ⊆ C
  · simp [infEDist_zero_of_mem (SetValuedMap.mem_core_iff.mpr hx_core)]
  by_cases hx_top : eExcess (G x) C = ⊤
  · rw [hx_top, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]; exact le_top
  let M₀ : ℝ≥0∞ := eExcess (G x) C
  have hM₀_lt_top : M₀ < ⊤ := lt_top_iff_ne_top.mpr hx_top
  let S : Set X := {z : X | eExcess (G z) C ≤ M₀}
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    have hz' : M₀ < eExcess (G z) C := by simpa [S] using hz
    exact (lowerSemicontinuous_eExcess hG z M₀ hz').mono fun w hw ↦ by simpa [S] using hw.not_ge
  have : CompleteSpace S := hS_closed.isComplete.completeSpace_coe
  let φ : S → ℝ := fun z ↦ (eExcess (G z.val) C).toReal
  have hφ_lsc : LowerSemicontinuous φ := fun z b hb ↦ by
    rcases lt_or_ge b 0 with hb0 | hb0
    · exact Filter.Eventually.of_forall fun w ↦ hb0.trans_le ENNReal.toReal_nonneg
    · have hlt_exc : ENNReal.ofReal b < eExcess (G z.val) C := by
        rw [← ENNReal.ofReal_toReal (z.property.trans_lt hM₀_lt_top).ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (hb0.trans_lt hb)).mpr hb
      refine (continuous_subtypeVal.continuousAt.eventually
        (lowerSemicontinuous_eExcess hG z.val (ENNReal.ofReal b) hlt_exc)).mono fun w hw ↦ ?_
      dsimp only at hw
      rw [← ENNReal.ofReal_toReal (w.property.trans_lt hM₀_lt_top).ne] at hw
      by_contra! hle
      exact hw.not_ge (ENNReal.ofReal_le_ofReal hle)
  have hφ_bdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨z, rfl⟩; exact ENNReal.toReal_nonneg⟩
  let xS : S := ⟨x, show eExcess (G x) C ≤ M₀ from le_rfl⟩
  have hinf_nonneg : 0 ≤ sInf (Set.range φ) :=
    le_csInf ⟨φ xS, xS, rfl⟩ (by rintro _ ⟨z, rfl⟩; exact ENNReal.toReal_nonneg)
  have hlam : 0 < α - 1 := sub_pos.mpr hα
  have hmin : φ xS ≤ sInf (Set.range φ) + (α - 1) * (φ xS / (α - 1)) := by
    rw [mul_div_cancel₀ _ hlam.ne']; linarith
  obtain ⟨x₁S, _, hx₁_dist, hx₁_strict⟩ :=
    exists_ekeland_phelps_strict hφ_lsc hφ_bdd hlam hmin
  let x₁ : X := x₁S.val
  by_cases hφ1_zero : φ x₁S = 0
  · have hexc1_zero : eExcess (G x₁) C = 0 := by
      rw [← ENNReal.ofReal_toReal (x₁S.property.trans_lt hM₀_lt_top).ne]; simp [φ, hφ1_zero]
    have hx₁_core : x₁ ∈ SetValuedMap.core G C :=
      SetValuedMap.mem_core_iff.mpr ((eExcess_eq_zero_iff_subset hCclosed).mp hexc1_zero)
    have hdist_le : dist x x₁ ≤ M₀.toReal / (α - 1) := by
      simpa [Subtype.dist_eq, xS, x₁, φ, M₀] using hx₁_dist
    calc
      Metric.infEDist x (SetValuedMap.core G C) ≤ edist x x₁ := infEDist_le_edist_of_mem hx₁_core
      _ = ENNReal.ofReal (dist x x₁) := edist_dist x x₁
      _ ≤ ENNReal.ofReal (M₀.toReal / (α - 1)) := ENNReal.ofReal_le_ofReal hdist_le
      _ = M₀ / ENNReal.ofReal (α - 1) := by
          rw [ENNReal.ofReal_div_of_pos hlam, ENNReal.ofReal_toReal hx_top]
  · exfalso
    have hφ1_pos : 0 < φ x₁S := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hφ1_zero)
    have hx₁_not_core : ¬ G x₁ ⊆ C := fun hsub ↦ by
      have hzero : eExcess (G x₁) C = 0 := (eExcess_eq_zero_iff_subset hCclosed).mpr hsub
      simp [φ, x₁, hzero] at hφ1_zero
    obtain ⟨_, δ, hδ, Hstep⟩ := isMetricallyCIncreasingAtWith_iff.mp
      (isMetricallyCIncreasingAtWith_of_lt_exactCIncreaseBound hα
        (hlt.trans_le (mapCIncreaseInf_le_exactCIncreaseBound hx₁_not_core)))
    let r : ℝ := min δ (φ x₁S / (2 * (α - 1)))
    have hr_pos : 0 < r := lt_min hδ (div_pos hφ1_pos (mul_pos two_pos hlam))
    have hr_half : (α - 1) * r ≤ φ x₁S / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hlam.le).trans_eq (by field_simp)
    obtain ⟨u, hu_ball, hsub⟩ := Hstep r hr_pos (min_le_left _ _)
    let R₁ : ℝ := φ x₁S
    have hexc_x₁ : eExcess (G x₁) C = ENNReal.ofReal R₁ :=
      (ENNReal.ofReal_toReal (x₁S.property.trans_lt hM₀_lt_top).ne).symm
    have hexc_u : eExcess (G u) C ≤ ENNReal.ofReal (R₁ - (α - 1) * r) := by
      rw [eExcess_le_iff]; intro a ha
      have ha_lt_top : infEDist a C < ⊤ :=
        (infEDist_le_edist_of_mem hC0).trans_lt (edist_lt_top a 0)
      let d₀ : ℝ := (infEDist a C).toReal
      have hd₀_eq : infEDist a C = ENNReal.ofReal d₀ := (ENNReal.ofReal_toReal ha_lt_top.ne).symm
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ d₀) with hd₀_zero | hd₀_pos
      · rw [hd₀_eq, show d₀ = 0 from hd₀_zero.symm, ENNReal.ofReal_zero]; exact zero_le
      · have hdisj : Disjoint (Metric.ball a d₀) C := by
          rw [Set.disjoint_left]; intro z hz_ball hzC; rw [Metric.mem_ball, dist_comm] at hz_ball
          exact lt_irrefl (infEDist a C) <| (infEDist_le_edist_of_mem hzC).trans_lt <| by
            rw [edist_dist, hd₀_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hd₀_pos).mpr hz_ball
        obtain ⟨g, hg_norm, hg_C, hd₀_le_ga⟩ :=
          hahnBanach_cone_unit_dual hC0 hCconv hCcone hd₀_pos hdisj
        have hy₁_le : ∀ y₁ ∈ G x₁, g y₁ ≤ R₁ := fun y₁ hy₁ ↦ by
          have hle_enn : ENNReal.ofReal (g y₁) ≤ ENNReal.ofReal R₁ := by
            refine le_trans ?_ ((infEDist_le_eExcess hy₁).trans_eq hexc_x₁)
            rw [le_infEDist]; intro c' hc'; rw [edist_dist, dist_eq_norm]
            exact ENNReal.ofReal_le_ofReal (calc
              g y₁ ≤ g y₁ - g c' := by linarith [hg_C c' hc']
              _ = g (y₁ - c') := (map_sub g y₁ c').symm
              _ ≤ ‖g‖ * ‖y₁ - c'‖ := (le_abs_self _).trans (g.le_opNorm _)
              _ = ‖y₁ - c'‖ := by rw [hg_norm, one_mul])
          by_cases hgy : g y₁ ≤ 0
          · exact hgy.trans hφ1_pos.le
          · exact (ENNReal.ofReal_le_ofReal_iff hφ1_pos.le).mp hle_enn
        have hstep_eps : ∀ ε : ℝ, 0 < ε → ε < 1 → d₀ + (α * r) * (1 - ε) ≤ R₁ + r + ε := by
          intro ε hε0 hε1
          obtain ⟨w, hw_norm, hw_gt⟩ : ∃ w : Y, ‖w‖ ≤ 1 ∧ 1 - ε < g w := by
            by_contra! hnot; have hle := strongDual_opNorm_le_of_unit_le (by linarith) hnot
            linarith
          let z : Y := a + (α * r) • w
          have hz_mem : z ∈ closedEnlargement (G u) (α * r) := by
            refine add_closedBall_subset_closedEnlargement (G u) (α * r) ⟨a, ha, (α * r) • w, ?_,
              rfl⟩
            rw [mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (mul_pos (zero_lt_one.trans hα) hr_pos).le]
            exact mul_le_of_le_one_right (mul_pos (zero_lt_one.trans hα) hr_pos).le hw_norm
          obtain ⟨_, ⟨y₁, hy₁, c, hc, rfl⟩, hzs⟩ := infEDist_lt_iff.mp
            ((mem_closedEnlargement_iff.mp (hsub hz_mem)).2.trans_lt
              ((ENNReal.ofReal_lt_ofReal_iff (add_pos hr_pos hε0)).mpr (by linarith)))
          have hdist_lt : ‖z - (y₁ + c)‖ < r + ε := by
            rw [← dist_eq_norm]
            rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (add_pos hr_pos hε0)] at hzs
          have hgz_lower : d₀ + (α * r) * (1 - ε) ≤ g z := by
            simp only [z, map_add, map_smul, smul_eq_mul]
            nlinarith [mul_pos (zero_lt_one.trans hα) hr_pos]
          have hgz_upper : g z ≤ R₁ + r + ε := by
            have hdecomp : g z = g y₁ + g c + g (z - (y₁ + c)) := by
              rw [← map_add, ← map_add]; congr 1; abel
            have hg_rem : g (z - (y₁ + c)) ≤ r + ε :=
              ((le_abs_self _).trans (g.le_opNorm _)).trans
                (by rw [hg_norm, one_mul]; exact hdist_lt.le)
            linarith [hy₁_le y₁ hy₁, hg_C c hc]
          linarith
        rw [hd₀_eq]; refine ENNReal.ofReal_le_ofReal ?_
        by_contra! hgt
        let t : ℝ := d₀ - (R₁ - (α - 1) * r)
        let ε : ℝ := min (1 / 2) (t / (2 * (α * r + 1)))
        have hε_bound : ε * (α * r + 1) ≤ t / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by
            field_simp)
        have hstep := hstep_eps ε (lt_min (by norm_num) (div_pos (sub_pos.mpr hgt) (by positivity)))
          ((min_le_left _ _).trans_lt (by norm_num))
        linarith
    have hu_mem_S : u ∈ S := calc
      eExcess (G u) C ≤ ENNReal.ofReal (R₁ - (α - 1) * r) := hexc_u
      _ ≤ ENNReal.ofReal R₁ := ENNReal.ofReal_le_ofReal (by linarith [mul_pos hlam hr_pos])
      _ = eExcess (G x₁) C := hexc_x₁.symm
      _ ≤ M₀ := x₁S.property
    let uS : S := ⟨u, hu_mem_S⟩
    have hφ_u : φ uS ≤ R₁ - (α - 1) * r := (ENNReal.ofReal_le_ofReal_iff
      (by dsimp [R₁]; linarith)).mp (by
        simpa [φ, uS, ENNReal.ofReal_toReal (hu_mem_S.trans_lt hM₀_lt_top).ne] using hexc_u)
    have hu_ne : uS ≠ x₁S := fun heq ↦ by
      have : φ uS = R₁ := congrArg φ heq
      linarith [mul_pos hlam hr_pos]
    have hdist_u : dist uS x₁S ≤ r := by
      simpa [Subtype.dist_eq, uS, x₁, mem_closedBall] using hu_ball
    have hstrict := hx₁_strict uS hu_ne
    nlinarith

/-- **Global error bound (real-valued form)**: whenever `eExcess (G x) C < ⊤` under the hypotheses
of `infEDist_core_le_eExcess_div`,
`Metric.infDist x (SetValuedMap.core G C) ≤ (eExcess (G x) C).toReal / (α - 1)`. -/
theorem infDist_core_le_eExcess_div {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Set Y} {C : Set Y} (hC0 : (0 : Y) ∈ C) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (hG : LowerHemicontinuous G) {α : ℝ} (hα : 1 < α)
    (hlt : ENNReal.ofReal α < mapCIncreaseInf G C) {x : X} (hx : eExcess (G x) C < ⊤) :
    Metric.infDist x (SetValuedMap.core G C) ≤ (eExcess (G x) C).toReal / (α - 1) := by
  have hle := infEDist_core_le_eExcess_div hC0 hCclosed hCconv hCcone hG hα hlt x
  have hlam : 0 < α - 1 := sub_pos.mpr hα
  rw [← ENNReal.ofReal_toReal hx.ne, ← ENNReal.ofReal_div_of_pos hlam] at hle
  rw [Metric.infDist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hlam.le))

/-- Existence of a $C$-bounded value `G xHat` guarantees nonemptiness of `SetValuedMap.core G C`
under the global error bound hypotheses. -/
theorem nonempty_core_of_isCBounded {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : X → Set Y} {C : Set Y} (hC0 : (0 : Y) ∈ C) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (hG : LowerHemicontinuous G) {α : ℝ} (hα : 1 < α)
    (hlt : ENNReal.ofReal α < mapCIncreaseInf G C) {xHat : X} (hxHat : IsCBounded C (G xHat)) :
    (SetValuedMap.core G C).Nonempty := by
  have hlt_top : eExcess (G xHat) C < ⊤ := eExcess_lt_top_of_isCBounded hC0 hxHat
  have hle := infEDist_core_le_eExcess_div hC0 hCclosed hCconv hCcone hG hα hlt xHat
  have hrhs_lt_top := ENNReal.div_lt_top hlt_top.ne (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα)).ne'
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty.mp h_empty, infEDist_empty] at hle
  exact (hle.trans_lt hrhs_lt_top).false

/-- Lower hemicontinuity of the parametric solution-core correspondence
`p ↦ SetValuedMap.core (F p) C` under slicewise lower hemicontinuity, Hausdorff $C$-USC in `p`,
and `1 < problemCIncreaseInf F C`. -/
theorem lowerHemicontinuous_core_of_parametric {P X Y : Type*} [TopologicalSpace P]
    [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : P → X → Set Y} {C : Set Y} (hC0 : (0 : Y) ∈ C) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (hFlhc : ∀ p, LowerHemicontinuous (F p))
    (hFcusc : ∀ x, IsHausdorffCUSC (fun p ↦ F p x) C)
    (hinc : 1 < problemCIncreaseInf F C) :
    LowerHemicontinuous (fun p ↦ SetValuedMap.core (F p) C) := by
  obtain ⟨α, _, h1_lt, hα_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (show (1 : ℝ≥0∞) < problemCIncreaseInf F C from hinc)
  have hα : 1 < α := by simpa using h1_lt
  rw [lowerHemicontinuous_iff]
  intro p₀
  rw [lowerHemicontinuousAt_iff]
  intro U hU ⟨x₀, hx₀_core, hx₀_U⟩
  obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀_U
  let δ : ℝ := (α - 1) * ε / 2
  filter_upwards [isHausdorffCUSCAt_iff.mp (isHausdorffCUSC_iff.mp (hFcusc x₀) p₀) δ
    (by positivity)] with p hp
  have hsubC : F p₀ x₀ + C ⊆ C := by
    rintro _ ⟨y₀, hy₀, c, hc, rfl⟩
    have htwo := hCcone 2 (by positivity) _ (hCconv ((SetValuedMap.mem_core_iff.mp hx₀_core) hy₀)
      hc (a := (2 : ℝ)⁻¹) (b := (2 : ℝ)⁻¹) (by positivity) (by positivity) (by norm_num))
    rwa [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
      one_smul, one_smul] at htwo
  have hinf_le : Metric.infEDist x₀ (SetValuedMap.core (F p) C) < ENNReal.ofReal ε := calc
    Metric.infEDist x₀ (SetValuedMap.core (F p) C)
      ≤ eExcess (F p x₀) C / ENNReal.ofReal (α - 1) :=
        infEDist_core_le_eExcess_div hC0 hCclosed hCconv hCcone (hFlhc p) hα
          (hα_lt.trans_le (problemCIncreaseInf_le_mapCIncreaseInf F C p)) x₀
    _ ≤ ENNReal.ofReal δ / ENNReal.ofReal (α - 1) := by
        gcongr; exact (eExcess_antitone_right hsubC).trans hp
    _ = ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_div_of_pos (sub_pos.mpr hα)]; congr 1; dsimp [δ]; field_simp
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)
  obtain ⟨x, hx_core, hx_edist⟩ := infEDist_lt_iff.mp hinf_le
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε, dist_comm] at hx_edist
  exact ⟨x, hx_core, hball_sub hx_edist⟩

/-- **Parametric global error bound and Michael continuous selection**: under slicewise
$C$-boundedness, lower hemicontinuity, $C$-concavity, Hausdorff $C$-USC in `p`, and
`1 < problemCIncreaseInf F C`, the feasible map `p ↦ SetValuedMap.core (F p) C` has nonempty,
closed, convex values, satisfies the uniform global error bound, is lower hemicontinuous, and
admits a continuous selection `s : P → X`. -/
theorem parametric_global_error_bound_and_continuous_selection
    {P X Y : Type*} [MetricSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : P → X → Set Y} {C : Set Y} (hC0 : (0 : Y) ∈ C) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (hbdd : ∀ p, ∃ xHat, IsCBounded C (F p xHat))
    (hlhc : ∀ p, LowerHemicontinuous (F p))
    (hconc : ∀ p, IsCConcave (F p) C)
    (hcusc : ∀ x, IsHausdorffCUSC (fun p ↦ F p x) C)
    (hinc : 1 < problemCIncreaseInf F C) :
    (∀ p, (SetValuedMap.core (F p) C).Nonempty) ∧
    (∀ p, IsClosed (SetValuedMap.core (F p) C)) ∧
    (∀ p, Convex ℝ (SetValuedMap.core (F p) C)) ∧
    (∀ α : ℝ, 1 < α → ENNReal.ofReal α < problemCIncreaseInf F C →
      ∀ p x, Metric.infEDist x (SetValuedMap.core (F p) C) ≤
        eExcess (F p x) C / ENNReal.ofReal (α - 1)) ∧
    LowerHemicontinuous (fun p ↦ SetValuedMap.core (F p) C) ∧
    ∃ s : P → X, Continuous s ∧ ∀ p, s p ∈ SetValuedMap.core (F p) C := by
  obtain ⟨α₀, _, h1_lt, hα₀_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (show (1 : ℝ≥0∞) < problemCIncreaseInf F C from hinc)
  have hα₀ : 1 < α₀ := by simpa using h1_lt
  have hne : ∀ p, (SetValuedMap.core (F p) C).Nonempty := fun p ↦
    let ⟨_, hxHat⟩ := hbdd p
    nonempty_core_of_isCBounded hC0 hCclosed hCconv hCcone (hlhc p) hα₀
      (hα₀_lt.trans_le (problemCIncreaseInf_le_mapCIncreaseInf F C p)) hxHat
  have hclosed : ∀ p, IsClosed (SetValuedMap.core (F p) C) :=
    fun p ↦ isClosed_core_of_lowerHemicontinuous (hlhc p) hCclosed
  have hconvex : ∀ p, Convex ℝ (SetValuedMap.core (F p) C) :=
    fun p ↦ (hconc p).convex_core_slice hCconv hCcone
  have herr : ∀ α : ℝ, 1 < α → ENNReal.ofReal α < problemCIncreaseInf F C →
      ∀ p x, Metric.infEDist x (SetValuedMap.core (F p) C) ≤
        eExcess (F p x) C / ENNReal.ofReal (α - 1) :=
    fun α hα hlt p x ↦ infEDist_core_le_eExcess_div hC0 hCclosed hCconv hCcone (hlhc p) hα
      (hlt.trans_le (problemCIncreaseInf_le_mapCIncreaseInf F C p)) x
  have hlhc_core :=
    lowerHemicontinuous_core_of_parametric hC0 hCclosed hCconv hCcone hlhc hcusc hinc
  exact ⟨hne, hclosed, hconvex, herr, hlhc_core,
    hlhc_core.exists_continuous_selection hne hconvex hclosed⟩

end GlobalErrorBound

/-! ### Linear and Parametric Fans -/

section Fans

section FanBasic

variable {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]

/-- Set-valued fan generated by `G : Set (X →L[ℝ] Y)`: `fanMap G x = {Λ x | Λ ∈ G}`. -/
def fanMap (G : Set (X →L[ℝ] Y)) (x : X) : Set Y :=
  (fun Λ : X →L[ℝ] Y ↦ Λ x) '' G

/-- Unfolding formula for `VariationalAnalysis.fanMap`. -/
lemma fanMap_def (G : Set (X →L[ℝ] Y)) (x : X) :
    fanMap G x = (fun Λ : X →L[ℝ] Y ↦ Λ x) '' G := by rfl

/-- Membership characterization for `VariationalAnalysis.fanMap`. -/
@[simp, grind =]
lemma mem_fanMap_iff {G : Set (X →L[ℝ] Y)} {x : X} {y : Y} :
    y ∈ fanMap G x ↔ ∃ Λ ∈ G, Λ x = y := by rfl

/-- Positive homogeneity of `fanMap G`: `fanMap G (t • x) = t • fanMap G x` for `0 ≤ t`. -/
lemma fanMap_smul_nonneg (G : Set (X →L[ℝ] Y)) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    fanMap G (t • x) = t • fanMap G x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · ext y; simp only [zero_smul, mem_fanMap_iff, Set.mem_smul_set]
    exact ⟨fun ⟨Λ, hΛ, h⟩ ↦ ⟨Λ x, ⟨Λ, hΛ, rfl⟩, by simpa using h⟩,
      fun ⟨_, ⟨Λ, hΛ, rfl⟩, h⟩ ↦ ⟨Λ, hΛ, by simpa using h⟩⟩
  · ext y; rw [mem_fanMap_iff, Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne', mem_fanMap_iff]
    refine exists_congr fun Λ ↦ and_congr_right fun _ ↦ ?_
    rw [map_smul, ← eq_inv_smul_iff₀ ht_pos.ne', eq_comm]

/-- Subadditivity of `fanMap G`: `fanMap G (x₁ + x₂) ⊆ fanMap G x₁ + fanMap G x₂`. -/
lemma fanMap_add_subset (G : Set (X →L[ℝ] Y)) (x₁ x₂ : X) :
    fanMap G (x₁ + x₂) ⊆ fanMap G x₁ + fanMap G x₂ := by
  rintro _ ⟨Λ, hΛ, h⟩
  rw [← h, Set.mem_add]
  exact ⟨Λ x₁, mem_fanMap_iff.mpr ⟨Λ, hΛ, rfl⟩, Λ x₂, mem_fanMap_iff.mpr ⟨Λ, hΛ, rfl⟩,
    (map_add Λ x₁ x₂).symm⟩

/-- Nonemptiness of `fanMap G x` when `G` is nonempty. -/
lemma nonempty_fanMap {G : Set (X →L[ℝ] Y)} (hG : G.Nonempty) (x : X) : (fanMap G x).Nonempty := by
  rw [fanMap_def]; exact hG.image _

/-- Every linear fan `fanMap G` is globally $C$-concave for any set `C` containing `0`. -/
theorem isCConcave_fanMap (G : Set (X →L[ℝ] Y)) {C : Set Y} (hC0 : (0 : Y) ∈ C) :
    IsCConcave (fanMap G) C := by
  rw [show fanMap G = fun x ↦ (fun Λ : X →L[ℝ] Y ↦ Λ x) '' G from funext (fanMap_def G)]
  exact IsCConcave.image_family (Ω₀ := G) (g := fun x Λ ↦ Λ x) fun Λ _ ↦ by
    rw [isCConcaveMap_iff (C := C)]; intro x₁ x₂ t _ _
    exact ⟨0, hC0, by simp [map_add, map_smul]⟩

end FanBasic

/-- Convexity of `fanMap G x` when `G` is convex. -/
lemma convex_fanMap {X Y : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y] [IsTopologicalAddGroup Y]
    [ContinuousConstSMul ℝ Y] {G : Set (X →L[ℝ] Y)} (hG : Convex ℝ G) (x : X) :
    Convex ℝ (fanMap G x) := by
  rw [fanMap_def]
  exact hG.linear_image
    { toFun := fun Λ : X →L[ℝ] Y ↦ Λ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Compactness of `fanMap G x` when `G` is compact in operator norm. -/
lemma isCompact_fanMap {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {G : Set (X →L[ℝ] Y)} (hG : IsCompact G)
    (x : X) : IsCompact (fanMap G x) := by
  rw [fanMap_def]
  refine hG.image ?_
  rw [Metric.continuous_iff]; intro Λ ε hε
  rcases eq_or_ne ‖x‖ 0 with hx | hx
  · refine ⟨1, zero_lt_one, fun Λ' _ ↦ ?_⟩
    rw [dist_eq_norm, show Λ' x - Λ x = (Λ' - Λ) x from rfl]
    exact (ContinuousLinearMap.le_opNorm _ x).trans_lt (by simpa [hx] using hε)
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    refine ⟨ε / ‖x‖, div_pos hε hx_pos, fun Λ' hΛ' ↦ ?_⟩
    rw [dist_eq_norm] at hΛ' ⊢
    exact ((Λ' - Λ).le_opNorm x).trans_lt ((mul_lt_mul_of_pos_right hΛ' hx_pos).trans_eq
      (div_mul_cancel₀ ε hx_pos.ne'))

/-- Global Hausdorff Lipschitz bound for `fanMap G`:
`hausdorffEDist (fanMap G x₁) (fanMap G x₂) ≤ (⨆ Λ ∈ G, ENNReal.ofReal ‖Λ‖) * edist x₁ x₂`. -/
theorem hausdorffEDist_fanMap_le {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (G : Set (X →L[ℝ] Y)) (x₁ x₂ : X) :
    hausdorffEDist (fanMap G x₁) (fanMap G x₂) ≤
      (⨆ Λ ∈ G, ENNReal.ofReal ‖Λ‖) * edist x₁ x₂ := by
  have hexc_le : ∀ a b : X,
      eExcess (fanMap G a) (fanMap G b) ≤ (⨆ Λ ∈ G, ENNReal.ofReal ‖Λ‖) * edist a b := fun a b ↦ by
    rw [eExcess_le_iff]; intro y hy
    obtain ⟨Λ, hΛ, rfl⟩ := mem_fanMap_iff.mp hy
    refine (infEDist_le_edist_of_mem (mem_fanMap_iff.mpr ⟨Λ, hΛ, rfl⟩)).trans ?_
    rw [edist_dist, dist_eq_norm, edist_dist, dist_eq_norm, ← map_sub Λ a b]
    calc
      ENNReal.ofReal ‖Λ (a - b)‖ ≤ ENNReal.ofReal (‖Λ‖ * ‖a - b‖) :=
        ENNReal.ofReal_le_ofReal (Λ.le_opNorm _)
      _ = ENNReal.ofReal ‖Λ‖ * ENNReal.ofReal ‖a - b‖ := ENNReal.ofReal_mul (norm_nonneg _)
      _ ≤ (⨆ Λ' ∈ G, ENNReal.ofReal ‖Λ'‖) * ENNReal.ofReal ‖a - b‖ := by
        gcongr; exact le_iSup₂ (f := fun Λ' (_ : Λ' ∈ G) ↦ ENNReal.ofReal ‖Λ'‖) Λ hΛ
  rw [hausdorffEDist_eq_max_eExcess]
  exact max_le (hexc_le x₁ x₂) (by rw [edist_comm]; exact hexc_le x₂ x₁)

/-- When `G` is compact, every value `fanMap G x` is $C$-bounded. -/
lemma isCBounded_fanMap {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {G : Set (X →L[ℝ] Y)} (hG : IsCompact G)
    (C : Set Y) (x : X) : IsCBounded C (fanMap G x) :=
  isCBounded_of_isBounded (isCompact_fanMap hG x).isBounded

section ParamFanBasic

variable {P X Y : Type*} [TopologicalSpace P] [AddCommMonoid P] [Module ℝ P]
  [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]

/-- Parametric linear fan `paramFanMap G p x = {T (p, x) | T ∈ G}` generated by
`G : Set ((P × X) →L[ℝ] Y)`. -/
def paramFanMap (G : Set ((P × X) →L[ℝ] Y)) (p : P) (x : X) : Set Y :=
  (fun T : (P × X) →L[ℝ] Y ↦ T (p, x)) '' G

/-- Unfolding formula for `VariationalAnalysis.paramFanMap`. -/
lemma paramFanMap_def (G : Set ((P × X) →L[ℝ] Y)) (p : P) (x : X) :
    paramFanMap G p x = (fun T : (P × X) →L[ℝ] Y ↦ T (p, x)) '' G := by rfl

/-- Membership characterization for `VariationalAnalysis.paramFanMap`. -/
@[simp, grind =]
lemma mem_paramFanMap_iff {G : Set ((P × X) →L[ℝ] Y)} {p : P} {x : X} {y : Y} :
    y ∈ paramFanMap G p x ↔ ∃ T ∈ G, T (p, x) = y := by rfl

/-- Joint $C$-concavity of `(p, x) ↦ paramFanMap G p x` on `P × X` when `(0 : Y) ∈ C`. -/
theorem isCConcave_paramFanMap (G : Set ((P × X) →L[ℝ] Y)) {C : Set Y} (hC0 : (0 : Y) ∈ C) :
    IsCConcave (fun q : P × X ↦ paramFanMap G q.1 q.2) C := by
  simpa only [paramFanMap_def, ← fanMap_def] using isCConcave_fanMap G hC0

/-- Slicewise $C$-concavity of `x ↦ paramFanMap G p x` for every `p : P` when `(0 : Y) ∈ C`. -/
theorem isCConcave_paramFanMap_snd (G : Set ((P × X) →L[ℝ] Y)) {C : Set Y} (hC0 : (0 : Y) ∈ C)
    (p : P) : IsCConcave (paramFanMap G p) C := by
  rw [show paramFanMap G p = fun x ↦ (fun T : (P × X) →L[ℝ] Y ↦ T (p, x)) '' G from
    funext (paramFanMap_def G p)]
  exact IsCConcave.image_family (Ω₀ := G) (g := fun x T ↦ T (p, x)) fun T _ ↦ by
    rw [isCConcaveMap_iff (C := C)]; intro x₁ x₂ t _ _; refine ⟨0, hC0, ?_⟩
    have hlin : (p, t • x₁ + (1 - t) • x₂) = t • (p, x₁) + (1 - t) • (p, x₂) := by
      ext <;> simp [← add_smul]
    rw [hlin, map_add, map_smul, map_smul, add_zero]

/-- Slicewise lower hemicontinuity of `x ↦ paramFanMap G p x` for every `p : P`. -/
theorem lowerHemicontinuous_paramFanMap_snd (G : Set ((P × X) →L[ℝ] Y)) (p : P) :
    LowerHemicontinuous (paramFanMap G p) := by
  rw [lowerHemicontinuous_iff]; intro x₀; rw [lowerHemicontinuousAt_iff]
  intro U hU ⟨y₀, hy₀_mem, hy₀U⟩
  obtain ⟨T, hT, hy₀_eq⟩ := mem_paramFanMap_iff.mp hy₀_mem
  subst hy₀_eq
  have hcont : Continuous (fun x : X ↦ T (p, x)) :=
    T.continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [(hU.preimage hcont).mem_nhds hy₀U] with x hx
  exact ⟨T (p, x), mem_paramFanMap_iff.mpr ⟨T, hT, rfl⟩, hx⟩

end ParamFanBasic

/-- Compactness of `G` implies $C$-boundedness of `paramFanMap G p x` for all `(p, x)`. -/
lemma isCBounded_paramFanMap {P X Y : Type*} [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set ((P × X) →L[ℝ] Y)} (hG : IsCompact G) (C : Set Y) (p : P) (x : X) :
    IsCBounded C (paramFanMap G p x) := by
  simpa only [paramFanMap_def, ← fanMap_def] using isCBounded_fanMap hG C (p, x)

/-- When `G` is compact and `(0 : Y) ∈ C`, `p ↦ paramFanMap G p x` is Hausdorff $C$-USC on `P`
for every `x : X`. -/
theorem isHausdorffCUSC_paramFanMap_fst {P X Y : Type*} [SeminormedAddCommGroup P]
    [NormedSpace ℝ P] [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set ((P × X) →L[ℝ] Y)} (hG : IsCompact G) {C : Set Y} (hC0 : (0 : Y) ∈ C) (x : X) :
    IsHausdorffCUSC (fun p ↦ paramFanMap G p x) C := by
  obtain ⟨L, hL⟩ := isBounded_iff_subset_closedBall (0 : (P × X) →L[ℝ] Y) |>.mp hG.isBounded
  let M : ℝ := max L 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hM_bound : ∀ T ∈ G, ‖T‖ ≤ M := fun T hT ↦
    (by simpa [mem_closedBall, dist_zero_right] using hL hT : ‖T‖ ≤ L).trans (le_max_left L 1)
  rw [isHausdorffCUSC_iff]; intro p₀; rw [isHausdorffCUSCAt_iff]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds p₀ (div_pos hε hM_pos)] with p hp
  rw [eExcess_le_iff]; intro y hy
  obtain ⟨T, hT, rfl⟩ := mem_paramFanMap_iff.mp hy
  have hmem : T (p₀, x) + 0 ∈ paramFanMap G p₀ x + C :=
    Set.add_mem_add (mem_paramFanMap_iff.mpr ⟨T, hT, rfl⟩) hC0
  refine (infEDist_le_edist_of_mem hmem).trans ?_
  rw [add_zero, edist_dist, dist_eq_norm, show T (p, x) - T (p₀, x) = T (p - p₀, 0) by
    rw [← map_sub]; congr 1; ext <;> simp]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    ‖T (p - p₀, 0)‖ ≤ ‖T‖ * ‖(p - p₀, (0 : X))‖ := T.le_opNorm _
    _ = ‖T‖ * dist p p₀ := by simp [Prod.norm_def, dist_eq_norm]
    _ ≤ M * (ε / M) := mul_le_mul (hM_bound T hT)
        (by simpa [Metric.mem_ball] using hp.le) dist_nonneg hM_pos.le
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Nonemptiness of the interior of `⋂ Λ ∈ G, Λ ⁻¹' C` for a cone `C` in a nontrivial normed
space `X` yields a unit vector `v₀` (`‖v₀‖ = 1`) and `r₀ > 0` with
`closedBall v₀ r₀ ⊆ ⋂ Λ ∈ G, Λ ⁻¹' C`. -/
theorem exists_unit_closedBall_subset_biInter_preimage_of_nonempty_interior
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    {G : Set (X →L[ℝ] Y)} {C : Set Y} (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (hint : (interior (⋂ Λ ∈ G, Λ ⁻¹' C)).Nonempty) :
    ∃ v₀ : X, ‖v₀‖ = 1 ∧ ∃ r₀ > 0, closedBall v₀ r₀ ⊆ ⋂ Λ ∈ G, Λ ⁻¹' C := by
  let K : Set X := ⋂ Λ ∈ G, Λ ⁻¹' C
  have hK_cone : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ K, t • z ∈ K := fun t ht z hz ↦ by
    simp only [K, Set.mem_iInter, Set.mem_preimage] at hz ⊢
    intro Λ hΛ; rw [map_smul]; exact hCcone t ht _ (hz Λ hΛ)
  obtain ⟨z₀, hz₀⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  let ρ : ℝ := ε / 2
  have hρ : 0 < ρ := half_pos hε
  have hclosed_K : closedBall z₀ ρ ⊆ K :=
    (closedBall_subset_ball (half_lt_self hε)).trans (hball.trans interior_subset)
  by_cases hz0 : z₀ = 0
  · subst hz0; obtain ⟨w, hw⟩ := exists_norm_ne_zero X
    let v₀ : X := ‖w‖⁻¹ • w
    have hv₀ : ‖v₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hw]
    refine ⟨v₀, hv₀, 1, zero_lt_one, fun y hy ↦ ?_⟩
    have hy_ball : (ρ / 2) • y ∈ closedBall (0 : X) ρ := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hρ).le]
      have hy_norm : ‖y‖ ≤ 2 := calc
        ‖y‖ = ‖(y - v₀) + v₀‖ := by congr 1; abel
        _ ≤ ‖y - v₀‖ + ‖v₀‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add (by simpa [mem_closedBall, dist_eq_norm] using hy) hv₀.le
        _ = 2 := by norm_num
      exact (mul_le_mul_of_nonneg_left hy_norm (half_pos hρ).le).trans_eq (by ring)
    have hmem := hK_cone (2 / ρ) (by positivity) _ (hclosed_K hy_ball)
    rwa [smul_smul, show (2 / ρ) * (ρ / 2) = 1 by field_simp, one_smul] at hmem
  · have hz_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz0
    let v₀ : X := ‖z₀‖⁻¹ • z₀
    have hv₀ : ‖v₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
    refine ⟨v₀, hv₀, ρ / ‖z₀‖, div_pos hρ hz_pos, fun y hy ↦ ?_⟩
    have hy_ball : ‖z₀‖ • y ∈ closedBall z₀ ρ := by
      rw [mem_closedBall, dist_eq_norm, show ‖z₀‖ • y - z₀ = ‖z₀‖ • (y - v₀) by
        rw [smul_sub, show ‖z₀‖ • v₀ = z₀ by dsimp [v₀]; rw [smul_smul, mul_inv_cancel₀ hz_pos.ne',
          one_smul]], norm_smul, Real.norm_of_nonneg hz_pos.le, ← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hz_pos.le).trans_eq
        (mul_div_cancel₀ ρ hz_pos.ne')
    have hmem := hK_cone ‖z₀‖⁻¹ (inv_nonneg.mpr hz_pos.le) _ (hclosed_K hy_ball)
    rwa [smul_smul, inv_mul_cancel₀ hz_pos.ne', one_smul] at hmem

private lemma exactCIncreaseBound_image_ge
    {Ω X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set Y} (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    (G : Set Ω) (eval : Ω → X → Y) (lin : Ω → X →L[ℝ] Y)
    (hstep : ∀ ω ∈ G, ∀ x v : X, eval ω (x + v) = eval ω x + lin ω v)
    {v₀ : X} (hv₀ : ‖v₀‖ = 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : closedBall v₀ r₀ ⊆ ⋂ ω ∈ G, lin ω ⁻¹' C)
    (hsur : 0 < ⨅ ω ∈ G, exactSurjectionBound (lin ω)) (x₀ : X) :
    1 + (⨅ ω ∈ G, exactSurjectionBound (lin ω)) * ENNReal.ofReal r₀ ≤
      exactCIncreaseBound (fun x ↦ (fun ω ↦ eval ω x) '' G) C x₀ := by
  let ηG : ℝ≥0∞ := ⨅ ω ∈ G, exactSurjectionBound (lin ω)
  have h1_lt_rhs : (1 : ℝ≥0∞) < 1 + ηG * ENNReal.ofReal r₀ :=
    ENNReal.lt_add_right (by norm_num)
      (ENNReal.mul_pos hsur.ne' (ENNReal.ofReal_pos.mpr hr₀).ne').ne'
  refine le_of_forall_lt_imp_le_of_dense fun q hq ↦ ?_
  obtain ⟨α, _, h1q_lt, hα_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (max_lt h1_lt_rhs hq)
  have hα1 : 1 < α := by simpa using (le_max_left (1 : ℝ≥0∞) q).trans_lt h1q_lt
  have hq_le_α : q ≤ ENNReal.ofReal α := ((le_max_right (1 : ℝ≥0∞) q).trans_lt h1q_lt).le
  have hα_sub : ENNReal.ofReal ((α - 1) / r₀) < ηG := by
    have hsum : ENNReal.ofReal 1 + ENNReal.ofReal (α - 1) <
        ENNReal.ofReal 1 + ηG * ENNReal.ofReal r₀ := by
      rw [← ENNReal.ofReal_add zero_le_one (sub_pos.mpr hα1).le, add_sub_cancel, ENNReal.ofReal_one]
      exact hα_lt
    rw [ENNReal.ofReal_div_of_pos hr₀]
    exact (ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hr₀).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr ((ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp
        hsum)
  obtain ⟨η, _, hη_gt, hη_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hα_sub
  have hη_pos_real : 0 < η := ENNReal.ofReal_pos.mp
    ((ENNReal.ofReal_pos.mpr (div_pos (sub_pos.mpr hα1) hr₀)).trans hη_gt)
  have hα_lt_prod : α < 1 + η * r₀ := by
    nlinarith [(div_lt_iff₀ hr₀).mp ((ENNReal.ofReal_lt_ofReal_iff hη_pos_real).mp hη_gt)]
  have hwit : IsMetricallyCIncreasingAtWith (fun x ↦ (fun ω ↦ eval ω x) '' G) C x₀ α := by
    rw [isMetricallyCIncreasingAtWith_iff]
    refine ⟨hα1, 1, zero_lt_one, fun r hr0_real _ ↦ ⟨x₀ + r • v₀, ?_, fun y hy_mem ↦ ?_⟩⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr0_real.le, hv₀, mul_one]
    · have hy_lt : infEDist y ((fun ω ↦ eval ω (x₀ + r • v₀)) '' G) <
          ENNReal.ofReal ((1 + η * r₀) * r) :=
        (mem_closedEnlargement_iff.mp hy_mem).2.trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (mul_pos (by positivity) hr0_real)).mpr
            (mul_lt_mul_of_pos_right hα_lt_prod hr0_real))
      obtain ⟨_, ⟨ω, hω, rfl⟩, hyd⟩ := infEDist_lt_iff.mp hy_lt
      let d : Y := y - eval ω (x₀ + r • v₀)
      have hd_lt : ‖d‖ < (1 + η * r₀) * r := by
        rwa [edist_dist, dist_eq_norm,
          ENNReal.ofReal_lt_ofReal_iff (mul_pos (by positivity) hr0_real)] at hyd
      have hv₀_mem : v₀ ∈ lin ω ⁻¹' C :=
        (Set.mem_iInter₂.mp (hsub (mem_closedBall_self hr₀.le))) ω hω
      rcases le_or_gt ‖d‖ r with hdr | hdr
      · have hmem : eval ω x₀ + r • lin ω v₀ ∈ (fun ω' ↦ eval ω' x₀) '' G + C :=
          Set.add_mem_add (⟨ω, hω, rfl⟩ : eval ω x₀ ∈ (fun ω' ↦ eval ω' x₀) '' G)
            (hCcone r hr0_real.le _ hv₀_mem)
        refine mem_closedEnlargement_iff.mpr ⟨hr0_real.le, (infEDist_le_edist_of_mem hmem).trans ?_⟩
        rw [edist_dist, dist_eq_norm, ← map_smul, ← hstep ω hω x₀ (r • v₀)]
        exact ENNReal.ofReal_le_ofReal hdr
      · have hd_pos : 0 < ‖d‖ := hr0_real.trans hdr
        let d₁ : Y := ((‖d‖ - r) / ‖d‖) • d
        let d₂ : Y := (r / ‖d‖) • d
        have hd_sum : d₁ + d₂ = d := by
          dsimp [d₁, d₂]
          rw [← add_smul, show (‖d‖ - r) / ‖d‖ + r / ‖d‖ = 1 by field_simp [hd_pos.ne']; ring,
            one_smul]
        have hd₂_norm : ‖d₂‖ = r := by
          dsimp [d₂]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr0_real.le hd_pos.le),
            div_mul_cancel₀ _ hd_pos.ne']
        have hd₁_norm : ‖d₁‖ = ‖d‖ - r := by
          dsimp [d₁]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_pos.mpr hdr).le hd_pos.le),
            div_mul_cancel₀ _ hd_pos.ne']
        obtain ⟨h₁, hh₁_ball, hh₁_eq⟩ :=
          subset_image_closedBall_of_lt_exactSurjectionBound (hη_lt.trans_le (iInf₂_le ω hω)) (by
            rw [mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hr₀ hr0_real).le), hd₁_norm,
              inv_mul_le_iff₀ (mul_pos hr₀ hr0_real)]
            linarith : (r₀ * r)⁻¹ • d₁ ∈ closedBall (0 : Y) η)
        let h : X := (r₀ * r) • h₁
        have hh_norm : ‖h‖ ≤ r₀ * r := by
          dsimp [h]; rw [norm_smul, Real.norm_of_nonneg (mul_pos hr₀ hr0_real).le]
          exact mul_le_of_le_one_right (mul_pos hr₀ hr0_real).le
            (by simpa [mem_closedBall, dist_zero_right] using hh₁_ball)
        have hvh_mem : v₀ + r⁻¹ • h ∈ closedBall v₀ r₀ := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hr0_real.le)]
          exact (mul_le_mul_of_nonneg_left hh_norm (inv_nonneg.mpr hr0_real.le)).trans_eq
            (by field_simp [hr0_real.ne'])
        have hcone_mem : lin ω (r • v₀ + h) ∈ C := by
          have := hCcone r hr0_real.le _ ((Set.mem_iInter₂.mp (hsub hvh_mem)) ω hω)
          rwa [← map_smul, smul_add, smul_smul, mul_inv_cancel₀ hr0_real.ne', one_smul] at this
        have htarget : eval ω x₀ + lin ω (r • v₀ + h) ∈ (fun ω' ↦ eval ω' x₀) '' G + C :=
          Set.add_mem_add (⟨ω, hω, rfl⟩ : eval ω x₀ ∈ (fun ω' ↦ eval ω' x₀) '' G) hcone_mem
        refine mem_closedEnlargement_iff.mpr
          ⟨hr0_real.le, (infEDist_le_edist_of_mem htarget).trans ?_⟩
        have hlin_h : lin ω h = d₁ := by
          dsimp [h]
          rw [map_smul, hh₁_eq, smul_smul, mul_inv_cancel₀ (mul_pos hr₀ hr0_real).ne', one_smul]
        have hy_decomp : y - (eval ω x₀ + lin ω (r • v₀ + h)) = d₂ := by
          rw [map_add, hlin_h, ← add_assoc, ← hstep ω hω x₀ (r • v₀)]
          calc y - (eval ω (x₀ + r • v₀) + d₁) = d - d₁ := by dsimp [d]; abel
            _ = d₂ := by rw [← hd_sum]; abel
        rw [edist_dist, dist_eq_norm, hy_decomp, hd₂_norm]
  exact hq_le_α.trans (ofReal_le_exactCIncreaseBound hwit)

/-- **Compactly generated fan increase bound with inner-radius scaling**: for `G ⊆ (X →L[ℝ] Y)`,
cone `C`, unit vector `v₀`, and `r₀ > 0` with `closedBall v₀ r₀ ⊆ ⋂ Λ ∈ G, Λ ⁻¹' C`, if
`0 < ⨅ Λ ∈ G, exactSurjectionBound Λ`, then
`1 + (⨅ Λ ∈ G, exactSurjectionBound Λ) * ENNReal.ofReal r₀ ≤`
`exactCIncreaseBound (fanMap G) C x₀`. -/
theorem exactCIncreaseBound_fanMap_ge {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set (X →L[ℝ] Y)} {C : Set Y} (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    {v₀ : X} (hv₀ : ‖v₀‖ = 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : closedBall v₀ r₀ ⊆ ⋂ Λ ∈ G, Λ ⁻¹' C)
    (hsur : 0 < ⨅ Λ ∈ G, exactSurjectionBound Λ) (x₀ : X) :
    1 + (⨅ Λ ∈ G, exactSurjectionBound Λ) * ENNReal.ofReal r₀ ≤
      exactCIncreaseBound (fanMap G) C x₀ := by
  rw [show fanMap G = fun x ↦ (fun Λ : X →L[ℝ] Y ↦ Λ x) '' G from funext (fanMap_def G)]
  exact exactCIncreaseBound_image_ge hCcone G (fun Λ x ↦ Λ x) (fun Λ ↦ Λ)
    (fun Λ _ x v ↦ Λ.map_add x v) hv₀ hr₀ hsub hsur x₀

/-- **Parametric fan problem infimum bound**: under slicewise surjectivity and interior-cone
qualification for `G_X := (fun T : (P × X) →L[ℝ] Y ↦ T.comp (.inr ℝ P X)) '' G`,
`1 + (⨅ Λ ∈ G_X, exactSurjectionBound Λ) * ENNReal.ofReal r₀ ≤`
`problemCIncreaseInf (paramFanMap G) C`. -/
theorem problemCIncreaseInf_paramFanMap_ge {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set ((P × X) →L[ℝ] Y)} {C : Set Y} (hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C)
    {v₀ : X} (hv₀ : ‖v₀‖ = 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : closedBall v₀ r₀ ⊆
      ⋂ Λ ∈ (fun T : (P × X) →L[ℝ] Y ↦ T.comp (.inr ℝ P X)) '' G, Λ ⁻¹' C)
    (hsur : 0 < ⨅ Λ ∈ (fun T : (P × X) →L[ℝ] Y ↦ T.comp (.inr ℝ P X)) '' G,
      exactSurjectionBound Λ) :
    1 + (⨅ Λ ∈ (fun T : (P × X) →L[ℝ] Y ↦ T.comp (.inr ℝ P X)) '' G,
      exactSurjectionBound Λ) * ENNReal.ofReal r₀ ≤
      problemCIncreaseInf (paramFanMap G) C := by
  let GX : Set (X →L[ℝ] Y) := (fun T : (P × X) →L[ℝ] Y ↦ T.comp (.inr ℝ P X)) '' G
  have hiinf_eq : (⨅ Λ ∈ GX, exactSurjectionBound Λ) =
      ⨅ T ∈ G, exactSurjectionBound (T.comp (.inr ℝ P X)) :=
    le_antisymm (le_iInf₂ fun T hT ↦ iInf₂_le _ (Set.mem_image_of_mem _ hT))
      (le_iInf₂ fun _ ⟨T, hT, hTeq⟩ ↦ hTeq ▸ iInf₂_le T hT)
  rw [le_problemCIncreaseInf_iff]; intro p x₀ _
  have hsub' : closedBall v₀ r₀ ⊆ ⋂ T ∈ G, (T.comp (.inr ℝ P X)) ⁻¹' C := fun y hy ↦ by
    simp only [Set.mem_iInter, Set.mem_preimage]; intro T hT
    exact Set.mem_iInter₂.mp (hsub hy) _ (Set.mem_image_of_mem _ hT)
  have hge := exactCIncreaseBound_image_ge hCcone G (fun T x ↦ T (p, x))
    (fun T ↦ T.comp (.inr ℝ P X)) (fun T _ x v ↦ by simp [← map_add, Prod.mk_add_mk])
    hv₀ hr₀ hsub' (hiinf_eq ▸ hsur) x₀
  rw [show paramFanMap G p = fun x ↦ (fun T : (P × X) →L[ℝ] Y ↦ T (p, x)) '' G from
    funext (paramFanMap_def G p), hiinf_eq]
  exact hge

end Fans

/-! ### Non-Vacuity Benchmarks on $\mathbb{R}$ -/

section Witnesses

/-- Concrete benchmark for `parametric_global_error_bound_and_continuous_selection` on `ℝ`:
for `F p x = [p - x, ∞)` and `C = [0, ∞)`, all five parametric hypotheses hold on `ℝ`, yielding
`core (F p) C = [p, ∞)`, a continuous selection, and the global error bound with `α = 3 / 2`. -/
theorem parametric_error_bound_Ici_sub_real_witness :
    let F : ℝ → ℝ → Set ℝ := fun p x ↦ Ici (p - x)
    let C : Set ℝ := Ici 0
    (∀ p, (SetValuedMap.core (F p) C).Nonempty) ∧
    (∀ p x, Metric.infEDist x (SetValuedMap.core (F p) C) ≤
      eExcess (F p x) C / ENNReal.ofReal (3 / 2 - 1)) ∧
    ∃ s : ℝ → ℝ, Continuous s ∧ ∀ p, s p ∈ SetValuedMap.core (F p) C := by
  intro F C
  have hC0 : (0 : ℝ) ∈ C := le_rfl
  have hCclosed : IsClosed C := isClosed_Ici
  have hCconv : Convex ℝ C := convex_Ici 0
  have hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ C, t • c ∈ C :=
    fun t ht c hc ↦ mul_nonneg ht hc
  have hbdd : ∀ p : ℝ, ∃ xHat : ℝ, IsCBounded C (F p xHat) := fun p ↦ by
    refine ⟨p, ?_⟩
    rw [isCBounded_iff, isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨1, fun y hy ↦ ?_⟩
    simp only [Set.mem_sdiff, F, C, sub_self, mem_Ici] at hy
    exact absurd hy.1 hy.2
  have hlhc : ∀ p : ℝ, LowerHemicontinuous (F p) := fun p ↦ by
    rw [lowerHemicontinuous_iff]; intro x₀; rw [lowerHemicontinuousAt_iff]
    intro U hU ⟨y₀, hy₀_mem, hy₀U⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y₀ hy₀U
    filter_upwards [Metric.ball_mem_nhds x₀ hε] with x hx
    refine ⟨max y₀ (p - x), le_max_right _ _, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Metric.mem_ball, Real.dist_eq] at hx
    rcases le_total y₀ (p - x) with hle | hle
    · rw [max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hy₀_ge : p - x₀ ≤ y₀ := hy₀_mem
      linarith [(abs_lt.mp hx).1]
    · simpa [max_eq_left hle] using hε
  have hconc : ∀ p : ℝ, IsCConcave (F p) C := fun p ↦ by
    rw [isCConcave_iff]; intro x₁ x₂ t _ _ y hy
    refine ⟨t * (p - x₁) + (1 - t) * (p - x₂),
      Set.add_mem_add ⟨p - x₁, le_rfl, rfl⟩ ⟨p - x₂, le_rfl, rfl⟩,
      y - (t * (p - x₁) + (1 - t) * (p - x₂)), ?_, by ring⟩
    change 0 ≤ y - (t * (p - x₁) + (1 - t) * (p - x₂))
    change p - (t * x₁ + (1 - t) • x₂) ≤ y at hy
    rw [smul_eq_mul] at hy; linarith
  have hcusc : ∀ x : ℝ, IsHausdorffCUSC (fun p ↦ F p x) C := fun x ↦ by
    have hshift : IsHausdorffCUSC (fun q : ℝ ↦ Ici q) C := isHausdorffCUSC_Ici_real
    rw [isHausdorffCUSC_iff] at hshift ⊢; intro p₀; rw [isHausdorffCUSCAt_iff]; intro ε hε
    have hev := isHausdorffCUSCAt_iff.mp (hshift (p₀ - x)) ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
    filter_upwards [Metric.ball_mem_nhds p₀ hδ] with p hp
    exact hball (by simpa [Metric.mem_ball, Real.dist_eq, sub_sub_sub_cancel_right] using hp)
  have hinc : 1 < problemCIncreaseInf F C := by
    rw [problemCIncreaseInf_Ici_sub_real]; norm_num
  obtain ⟨hne, _, _, herr, _, s, hs_cont, hs_mem⟩ :=
    parametric_global_error_bound_and_continuous_selection
      hC0 hCclosed hCconv hCcone hbdd hlhc hconc hcusc hinc
  have hα_lt : ENNReal.ofReal (3 / 2 : ℝ) < problemCIncreaseInf F C := by
    rw [problemCIncreaseInf_Ici_sub_real, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact ⟨hne, herr (3 / 2) (by norm_num) hα_lt, s, hs_cont, hs_mem⟩

/-- Concrete evaluation witness for `exactCIncreaseBound_fanMap_ge`: on `ℝ` with `C = [0, ∞)`
and `G = {ContinuousLinearMap.id ℝ ℝ}`, `exactCIncreaseBound (fanMap G) C 0 ≥ 2`. -/
theorem exactCIncreaseBound_fanMap_id_Ici_real (x₀ : ℝ) :
    2 ≤ exactCIncreaseBound (fanMap {ContinuousLinearMap.id ℝ ℝ}) (Ici (0 : ℝ)) x₀ := by
  have hCcone : ∀ t : ℝ, 0 ≤ t → ∀ c ∈ Ici (0 : ℝ), t • c ∈ Ici (0 : ℝ) :=
    fun t ht c hc ↦ mul_nonneg ht hc
  have hsub : closedBall (1 : ℝ) 1 ⊆
      ⋂ Λ ∈ ({ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)), Λ ⁻¹' Ici 0 := by
    intro y hy; simp only [Set.mem_iInter, Set.mem_singleton_iff, Set.mem_preimage]
    rintro Λ rfl; rw [mem_closedBall, Real.dist_eq] at hy
    change 0 ≤ y; linarith [(abs_le.mp hy).1]
  have hsur : 0 < ⨅ Λ ∈ ({ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)),
      exactSurjectionBound Λ := by
    rw [show (⨅ Λ ∈ ({ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)),
      exactSurjectionBound Λ) = 1 by simp [exactSurjectionBound_id_real]]
    exact zero_lt_one
  have hge := exactCIncreaseBound_fanMap_ge hCcone (by simp : ‖(1 : ℝ)‖ = 1) zero_lt_one
    hsub hsur x₀
  rwa [show (⨅ Λ ∈ ({ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)),
    exactSurjectionBound Λ) = 1 by simp [exactSurjectionBound_id_real],
    one_mul, ENNReal.ofReal_one, one_add_one_eq_two] at hge

end Witnesses

end VariationalAnalysis
